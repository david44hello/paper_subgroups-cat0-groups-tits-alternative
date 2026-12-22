# Subgroups of CAT(0) groups and the Tits alternative

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/JMRKW.NVWBM](https://mathpreprints.org/JMRKW.NVWBM)
**Zenodo (v1):** [https://doi.org/10.5281/zenodo.25542041](https://doi.org/10.5281/zenodo.25542041) (all versions: [https://doi.org/10.5281/zenodo.25542040](https://doi.org/10.5281/zenodo.25542040))
**GitHub (v1):** [https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/tree/v1](https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/tree/v1)
**Companion (Paper 1):** [The weak Tits alternative for CAT(0) groups](https://mathpreprints.org/TNMLC.MDGSW) ([doi:10.5281/zenodo.25537969](https://doi.org/10.5281/zenodo.25537969))

## Abstract

It is an open problem whether every subgroup of a CAT(0) group is virtually abelian or contains a nonabelian free subgroup. We prove this for groups Gamma acting geometrically on a proper CAT(0) space X in two general situations, with no assumption of geodesic completeness. First, the alternative holds for every subgroup of Gamma whenever X has flat rank at most two, extending the geometric-action case of the theorem of Osajda and Przytycki on two-dimensional complexes to proper CAT(0) spaces of arbitrary dimension without polyhedral or piecewise smooth structure. Second, the alternative holds for every subgroup of Gamma in arbitrary flat rank whenever every irreducible non-Euclidean factor of a minimal Gamma-invariant splitting of X either has flat rank one or admits no rank-one isometry from a finite-index subgroup of Gamma. The proofs analyze the hitting measure of a symmetric random walk on the subgroup in the Tits boundary of X.

## Contents

- `paper/subgroups_cat0_groups_tits_alternative_v1.pdf`: compiled PDF (`23` pages, v1).
- `paper/subgroups_cat0_groups_tits_alternative.tex`: standalone LaTeX source (self-contained bibliography, no external figures).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps) committed immediately upon publication.
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode subgroups_cat0_groups_tits_alternative.tex
pdflatex -interaction=nonstopmode subgroups_cat0_groups_tits_alternative.tex
pdflatex -interaction=nonstopmode subgroups_cat0_groups_tits_alternative.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:03:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981220** (`2026-12-22 20:15:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result in this paper and assumes full responsibility for its correctness.

## Rights

All rights reserved. Copyright (C) 2026 Dave Goel.
