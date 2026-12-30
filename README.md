# Informational Effects in Conflict Escalation

Research materials for the paper by Constantine Sorokin and Eyal Winter.

- Paper: [arXiv:2609.12210](https://arxiv.org/abs/2609.12210)
- Repository: [ConstantineSorokin/conflict-escalation](https://github.com/ConstantineSorokin/conflict-escalation)

The editable manuscript, numerical reproduction scripts and Lean formalization
are kept together. The arXiv submission and downloadable archives are generated
from these sources; they are not separate editable versions of the paper.

## Contents

| Path | Purpose |
| --- | --- |
| `main.tex`, `online.tex`, `references.bib` | Canonical manuscript, online appendix and bibliography |
| `figures/` | The two generated figures used by the manuscript |
| `scripts/reproduce_tables.py` | Numerical tables and other reported numerical values |
| `scripts/reproduce_figure1.py` | Garbling-path benchmarks and figures |
| `scripts/prepare_arxiv.py` | Combined arXiv source and release packaging |
| `requirements.txt` | Tested numerical Python dependencies |
| `Lean/` | All 56 Lean source files, dependency pins, licences and validation records |

Edit the canonical sources above. Do not edit files under `build/` or `dist/`:
the packaging script regenerates them. Figures are tracked so that compiling the
paper does not first require running Python; regenerate them when their underlying
calculations or presentation change.

## Numerical reproduction

The recorded environment is Python 3.14.4, NumPy 2.4.6, SciPy 1.17.1 and
Matplotlib 3.10.9. From the repository root, install the pinned requirements in
your preferred virtual environment and run:

```sh
python3 -m pip install -r requirements.txt
python3 scripts/reproduce_tables.py
python3 scripts/reproduce_figure1.py
```

Both commands print the reported values. To regenerate the figures into a
temporary output directory without changing the tracked copies:

```sh
python3 scripts/reproduce_figure1.py --save-peace build/figures/onesided-peace-path.png --save-matching build/figures/onesided-rank-matching.png
```

Inspect regenerated figures before replacing the tracked files. Small raster
layout differences across systems do not change the numerical calculations.
Use the shipped numerical settings. Numerical reproduction is distinct from
the analytical proofs and the Lean certificate.

## Lean verification

Install elan/Lake, then work inside `Lean/`:

```sh
cd Lean
lake exe cache get
lake build
lake env lean Escalation.lean
```

The project pins Lean and Mathlib to **v4.33.1**. Keep `lean-toolchain`,
`lakefile.toml` and `lake-manifest.json` together. The manifest pins the resolved
dependency revisions; `lake update` is not a reproduction step. A fresh machine
needs network access to obtain the toolchain and dependencies. Downloaded
dependencies and compiled caches are intentionally excluded from this repository.

The last command prints the axiom dependencies even if the build is cached.
The package covers Theorems 1–3 and Proposition 1, including the unequal
wild-type probabilities in Theorems 2 and 3 and the matching and limit
results in (OA.10)–(OA.11). Theorem 2 bounds a lower limit across arbitrary
relative rates. Theorem 3 studies limits for fixed positive ratios.
Proposition OE.2 compares the joint lower limit with the mixed no-information
benchmark using the harmonic mean of the two expected benefits. Corollary 1
is the equal-means case. Both inequalities are strict at arbitrary relative
rates, with no shape condition.

The root module checks 31 certified results and the non-vacuity witness.
The verification run reported only `propext`, `Classical.choice` and
`Quot.sound`. See `Lean/RELEASE_VALIDATION.txt` and `Lean/VALIDATION_REPORT.md`
for the checked scope, historical validation and exclusions. A successful build
does not itself establish correspondence between a changed manuscript and the
formal statements; that correspondence requires a separate semantic review.

## Manuscript and arXiv build

Use a LaTeX installation with pdfLaTeX, BibTeX, latexmk and the `elsarticle-harv`
bibliography style. The existing release used TeX Live 2026. The packaging script
finds `kpsewhich` and `latexmk` through `PATH`; it contains no machine-specific
TeX installation path.

Prepare combined sources and a standalone Lean archive:

```sh
python3 scripts/prepare_arxiv.py
```

Build the combined PDF and complete arXiv submission archive:

```sh
python3 scripts/prepare_arxiv.py --build
```

The repository root defaults to the parent of `scripts/`. A different checkout
can be supplied as a positional argument. Outputs are:

```text
build/arxiv/source/                  generated TeX, figures and ancillary files
build/arxiv/latexmk.log              output from the optional TeX build
dist/conflict-escalation-lean.zip    Lean sources, licences and instructions
dist/arxiv-submission.zip            created with --build; includes arxiv.bbl
dist/conflict-escalation.pdf          created with --build
dist/SHA256SUMS                      checksums for artifacts generated by this run
```

Without `--build`, no PDF or submission ZIP is produced or refreshed. An existing
artifact from an earlier run may remain in `dist/`; use `--build` before making
a release. The packaging script checks label uniqueness, reference coverage and
appendix citation coverage. It preserves the manuscript's mathematics and prose
while namespacing labels, combining the appendices, using a single reference list
and adding ancillary-file availability notices.

For separate authoring PDFs, compile both `main.tex` and `online.tex`, run BibTeX
for each, and repeat LaTeX passes until both sets of external references settle.
Their `xr-hyper` links are intended for the two local PDFs. The generated combined
arXiv document uses internal links and continuous pagination instead.

## Release procedure

1. Update the canonical manuscript, bibliography, figures or source code.
2. Reproduce affected numerical values. Run the Lean build and axiom checks when
   Lean files change; review manuscript-to-Lean correspondence when statements
   or assumptions change.
3. Run `python3 scripts/prepare_arxiv.py --build` in a clean checkout.
4. Inspect the PDF, references and link destinations. Compare paper-facing
   theorem statements with the intended version before claiming validation.
5. Attach the generated PDF, submission ZIP, Lean ZIP and checksums to a versioned
   release. Keep generated output out of source commits.

Repository preparation does not itself create a remote repository or publish a
release. No continuous-integration workflow is included in this initial source
layout.

## Citation and licensing

Please cite the associated paper; `CITATION.cff` records its title, authors and
arXiv link.

The Lean package is released under Apache-2.0 as recorded in `Lean/LICENSE`,
`Lean/NOTICE.md` and the original file headers, including attribution for adapted
third-party modules. Preserve those files when redistributing Lean sources.
The bibliography style copied into generated submission packages retains its
own LaTeX Project Public License notice. The Lean licence is not a blanket licence
for the manuscript, figures or numerical scripts; no new licence for those
materials is asserted here.
