# Repository instructions

- Treat `main.tex`, `online.tex`, `references.bib`, `scripts/` and `Lean/` as the
  editable sources. `build/` and `dist/` contain generated output.
- Preserve concurrent author edits. Do not change mathematical assumptions,
  theorem scope or formal specifications merely to make a proof or build pass.
- Keep the distinction between a compilation check, an axiom check and a semantic
  audit of manuscript-to-Lean correspondence. Report which checks actually ran.
- Preserve the Lean v4.33.1 toolchain and dependency pins unless a toolchain
  upgrade is explicitly requested. Do not run `lake update` as routine setup.
- Keep model definitions, `PaperInterface.lean` specifications and
  `ProofInterface.lean` exports distinct. Certified claims must not acquire
  hidden assumptions, custom axioms, `sorry`, `admit` or `native_decide` shortcuts.
- Coordinate a single writer per Lean file and a single project-wide build.
  Reuse the vendored `MathEcon` modules before duplicating standard results.
- Retain licence files, attribution notices and existing source headers.
- Verify substantive literature claims against the cited version. Distinguish
  an accessible draft from a published source and report unavailable evidence.
- Reproduce affected numerical values and inspect changed figures. Numerical
  agreement does not replace an analytical proof.
- Generate the arXiv package with `scripts/prepare_arxiv.py`; do not maintain a
  second editable manuscript under the generated package directory.
- Use only public research materials in this repository. Do not add downloaded
  literature PDFs, review correspondence, private working notes, credentials,
  tool transcripts or local dependency caches.
- Do not publish, push or create releases without authorization for that action.
