"""Prepare arXiv sources and Lean download; --build also compiles release artifacts."""
from pathlib import Path
import argparse
import json
import re
import shutil
import subprocess
import hashlib
import os
import zipfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('root', nargs='?', type=Path,
                    default=Path(__file__).resolve().parents[1],
                    help='Repository root (defaults to the parent of scripts/).')
parser.add_argument('--build', action='store_true',
                    help='Compile the combined PDF and create the arXiv submission ZIP.')
args = parser.parse_args()
src = args.root.resolve()
dst = src / 'build' / 'arxiv' / 'source'
dist = src / 'dist'
dst.mkdir(parents=True, exist_ok=True)
dist.mkdir(parents=True, exist_ok=True)
main = (src / 'main.tex').read_text()
online = (src / 'online.tex').read_text()

def parts(text):
    preamble, body = text.split(r'\begin{document}', 1)
    body, after = body.split(r'\end{document}', 1)
    assert not after.strip()
    return preamble, body

main_pre, main_body = parts(main)
online_pre, online_body = parts(online)

def namespace(text, prefix, external):
    text = re.sub(r'\\label\{([^}]+)\}', lambda m: r'\label{' + prefix + m[1] + '}', text)
    return re.sub(r'\\(ref|eqref|pageref|autoref)\{([^}]+)\}',
                  lambda m: '\\' + m[1] + '{' + (m[2] if m[2].startswith(external) else prefix + m[2]) + '}', text)

main_body = namespace(main_body, 'M-', 'O-')
online_body = namespace(online_body, 'O-', 'M-')
main_pre = main_pre.replace('\\usepackage{xr-hyper}\n', '').replace('\\externaldocument[O-]{online}\n', '')

# Dedicated online theorem environments preserve its shared numbering without
# changing any main-paper counters or creating duplicate PDF destinations.
extra = r'''
% The online appendix is part of this PDF; all references are internal.
\newtheorem{onlinetheorem}{Theorem}[section]
\newtheorem{onlineproposition}[onlinetheorem]{Proposition}
\newtheorem{onlinelemma}[onlinetheorem]{Lemma}
\newtheorem{onlinecorollary}[onlinetheorem]{Corollary}
\theoremstyle{remark}
\newtheorem{onlineremark}[onlinetheorem]{Remark}
\theoremstyle{plain}
\renewcommand{\theHonlinetheorem}{online.\arabic{section}.\arabic{onlinetheorem}}
'''
transition = r'''
\clearpage
\setcounter{section}{0}
\setcounter{subsection}{0}
\setcounter{equation}{0}
\setcounter{figure}{0}
\setcounter{table}{0}
\setcounter{onlinetheorem}{0}
\renewcommand{\thesection}{O\Alph{section}}
\renewcommand{\theHsection}{online.\Alph{section}}
\numberwithin{equation}{section}
\renewcommand{\theHequation}{online.\Alph{section}.\arabic{equation}}
\renewcommand{\thefigure}{O\arabic{figure}}
\renewcommand{\theHfigure}{online.\arabic{figure}}
\renewcommand{\thetable}{O\arabic{table}}
\renewcommand{\theHtable}{online.\arabic{table}}
\pdfbookmark[0]{Online Appendix}{online-appendix-title}
\begin{center}
{\Large Online Appendix to ``Informational Effects in Conflict Escalation''\par}
\medskip
Constantine Sorokin \qquad Eyal Winter
\end{center}
\bigskip
'''
online_body = online_body.replace(r'\maketitle', '', 1)
for env in ['theorem', 'proposition', 'lemma', 'corollary', 'remark']:
    online_body = online_body.replace('\\begin{' + env + '}', '\\begin{online' + env + '}')
    online_body = online_body.replace('\\end{' + env + '}', '\\end{online' + env + '}')
# Every appendix citation is already in the main bibliography. Use one reference
# list, preserving its position before the print appendix.
online_body = online_body.replace('\\bibliographystyle{elsarticle-harv}\n\\bibliography{references}', '')
# In the single-file submission the proofs and scripts travel under anc/.
archive = r'\texttt{research.zip}'
relative_root = r'\texttt{source/}'
if (main_body.count(archive), online_body.count(archive), online_body.count(relative_root)) != (1, 1, 1):
    raise SystemExit('Check the companion-file notices in the two manuscripts.')
main_body = main_body.replace(archive, r'\texttt{anc/}')
online_body = online_body.replace(archive, 'the ancillary files').replace(relative_root, r'\texttt{anc/}')

(dst / 'arxiv.tex').write_text(main_pre + extra + '\n\\begin{document}\n\\input{main-body}\n' + transition + '\n\\input{online-body}\n\\end{document}\n')
(dst / 'main-body.tex').write_text(main_body)
(dst / 'online-body.tex').write_text(online_body)
shutil.copy2(src / 'references.bib', dst / 'references.bib')
shutil.copytree(src / 'figures', dst / 'figures', dirs_exist_ok=True)
kpsewhich = shutil.which('kpsewhich')
if not kpsewhich:
    raise SystemExit('kpsewhich was not found on PATH; install TeX with elsarticle-harv.bst.')
bst_path = subprocess.check_output([kpsewhich, 'elsarticle-harv.bst'], text=True).strip()
if not bst_path or not Path(bst_path).is_file():
    raise SystemExit('elsarticle-harv.bst was not found in the TeX installation.')
bst = Path(bst_path)
shutil.copy2(bst, dst / bst.name)

combined = main_body + online_body
labels = re.findall(r'\\label\{([^}]+)\}', combined)
refs = re.findall(r'\\(?:ref|eqref|pageref|autoref)\{([^}]+)\}', combined)
assert len(labels) == len(set(labels)), 'Duplicate labels'
assert not (set(refs) - set(labels)), sorted(set(refs) - set(labels))
assert 'externaldocument' not in (main_pre + combined)


# One bibliography is valid only while every appendix citation is covered there.
def citation_keys(text):
    groups = re.findall(r'\\cite\w*\*?(?:\[[^\]]*\]){0,2}\{([^}]+)\}', text)
    return {key.strip() for group in groups for key in group.split(',')}

missing_citations = citation_keys(online_body) - citation_keys(main_body)
if missing_citations:
    raise SystemExit('Appendix-only citations need a combined bibliography: '
                     + ', '.join(sorted(missing_citations)))

lean_root = src / 'Lean'
lean_paths = [Path('Escalation.lean')]
lean_paths += sorted(p.relative_to(lean_root) for p in (lean_root / 'Escalation').rglob('*.lean'))
lean_paths += [Path(p) for p in (
    'lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'LICENSE', 'NOTICE.md',
    'VALIDATION_REPORT.md', 'RELEASE_VALIDATION.txt')]
for relative in lean_paths:
    if not (lean_root / relative).is_file():
        raise SystemExit(f'Missing Lean release input: {relative}')

root_module = (lean_root / 'Escalation.lean').read_text()
proof_interface = (lean_root / 'Escalation' / 'ProofInterface.lean').read_text()
checked = re.findall(r'^#print axioms (certified_\w+)\b', root_module, re.M)
exported = re.findall(r'^theorem (certified_\w+)\b', proof_interface, re.M)
if not checked or sorted(checked) != sorted(exported) or '#print axioms assumptions_nonempty' not in root_module:
    raise SystemExit('The root axiom checks must cover every exported result and the witness.')

lean_readme = f"""Lean source for Informational Effects in Conflict Escalation
Constantine Sorokin and Eyal Winter
Paper: https://arxiv.org/abs/2609.12210
Repository: https://github.com/ConstantineSorokin/conflict-escalation

With elan/Lake installed, run from the Lean/ directory:
    lake exe cache get
    lake build
    lake env lean Escalation.lean

Lean and Mathlib are pinned to v4.33.1. Preserve lean-toolchain, lakefile.toml
and lake-manifest.json; lake update is not a reproduction step. A fresh
installation requires network access for toolchain and dependency downloads.
All project Lean source files are included; dependency and build caches are not.

The root module prints axiom checks for {len(checked)} certified endpoints and the
non-vacuity witness. Consult Lean/VALIDATION_REPORT.md and
Lean/RELEASE_VALIDATION.txt for scope, validation history and exclusions.
Compilation and axiom checks are distinct from manuscript-to-Lean semantic review.

The Lean sources retain Apache-2.0 licensing and third-party attribution in
Lean/LICENSE, Lean/NOTICE.md and the original source headers. This is not a
blanket licence for the manuscript or other research materials.
"""
ancillary_readme = """Companion material for Informational Effects in Conflict Escalation
Constantine Sorokin and Eyal Winter

Numerical reproduction
----------------------
From this directory, in a Python environment:
    python3 -m pip install -r requirements.txt
    python3 scripts/reproduce_tables.py
    python3 scripts/reproduce_figure1.py

To regenerate figures into a new output directory:
    python3 scripts/reproduce_figure1.py --save-peace figures/onesided-peace-path.png --save-matching figures/onesided-rank-matching.png

The tested environment is Python 3.14.4, NumPy 2.4.6, SciPy 1.17.1 and
Matplotlib 3.10.9. Small raster-layout differences across systems do not affect
the calculations. Use the shipped numerical settings; numerical scripts do not
certify proofs.

Formal verification
-------------------
""" + lean_readme + """
Source names
------------
The editable authoring documents main.tex and online.tex are assembled into
main-body.tex and online-body.tex under arxiv.tex. Label keys receive M-/O-
prefixes, printed result numbers are preserved, and the online appendix is
included in the same PDF with internal links and continuous pagination.
"""
anc = dst / 'anc'
anc.mkdir(exist_ok=True)
(anc / 'README.txt').write_text(ancillary_readme, encoding='utf-8')
ancillary_paths = [anc / 'README.txt']
for relative in [Path('requirements.txt'), Path('scripts/reproduce_tables.py'),
                 Path('scripts/reproduce_figure1.py')]:
    target = anc / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src / relative, target)
    ancillary_paths.append(target)
for relative in lean_paths:
    target = anc / 'Lean' / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(lean_root / relative, target)
    ancillary_paths.append(target)

# Explicit member lists exclude TeX logs, stale artifacts and local caches.
# Fixed ZIP metadata makes source archives reproducible for unchanged inputs.
def write_zip(path, members):
    with zipfile.ZipFile(path, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(members):
            entry = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data)

lean_zip = dist / 'conflict-escalation-lean.zip'
write_zip(lean_zip, [('conflict-escalation-lean/README.txt', lean_readme.encode())] + [
    ('conflict-escalation-lean/Lean/' + p.as_posix(), (lean_root / p).read_bytes())
    for p in lean_paths])
artifacts = [lean_zip]

if args.build:
    latexmk = shutil.which('latexmk')
    if not latexmk:
        raise SystemExit('latexmk was not found on PATH; install it to use --build.')
    log_path = dst.parent / 'latexmk.log'
    env = os.environ.copy()
    # Keep TeX's writable cache/configuration inside the generated build tree.
    for variable, folder in [('TEXMFVAR', 'texmf-var'), ('TEXMFCONFIG', 'texmf-config')]:
        local = src / 'build' / folder
        local.mkdir(parents=True, exist_ok=True)
        env[variable] = str(local)
    with log_path.open('w', encoding='utf-8') as log:
        result = subprocess.run(
            [latexmk, '-pdf', '-interaction=nonstopmode', '-halt-on-error',
             '-file-line-error', 'arxiv.tex'], cwd=dst, env=env,
            stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f'TeX build failed; inspect {log_path}')
    tex_log = (dst / 'arxiv.log').read_text(errors='replace')
    if re.search(r'There were undefined (?:references|citations)|'
                 r'(?:Reference|Citation)[^\n]*undefined', tex_log):
        raise SystemExit(f'Unresolved references/citations; inspect {dst / "arxiv.log"}')
    bbl = dst / 'arxiv.bbl'
    if not bbl.is_file():
        raise SystemExit('TeX build did not produce arxiv.bbl; submission ZIP was not created.')
    release_pdf = dist / 'conflict-escalation.pdf'
    shutil.copy2(dst / 'arxiv.pdf', release_pdf)
    source_paths = [dst / p for p in ('arxiv.tex', 'main-body.tex', 'online-body.tex',
                                    'references.bib', 'elsarticle-harv.bst', 'arxiv.bbl')]
    source_paths += [dst / 'figures' / p.relative_to(src / 'figures')
                     for p in sorted((src / 'figures').rglob('*')) if p.is_file()
                     and p.suffix.lower() in {'.png', '.pdf', '.jpg', '.jpeg', '.eps', '.svg'}]
    submission = dist / 'arxiv-submission.zip'
    write_zip(submission, [(p.relative_to(dst).as_posix(), p.read_bytes())
                           for p in source_paths + ancillary_paths])
    artifacts += [submission, release_pdf]

(dist / 'SHA256SUMS').write_text(''.join(
    hashlib.sha256(p.read_bytes()).hexdigest() + '  ' + p.name + '\n'
    for p in artifacts), encoding='utf-8')
print(json.dumps({'source_dir': str(dst), 'labels': len(labels),
                  'reference_uses': len(refs), 'lean_files': sum(p.suffix == '.lean' for p in lean_paths),
                  'built_pdf': args.build, 'artifacts': [str(p) for p in artifacts]}, indent=2))
