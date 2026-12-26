# Subgroups of CAT(0) groups and the Tits alternative

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JMRKW.NVWBM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25649034  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25542040

## Abstract

It is an open problem whether every subgroup of a CAT(0) group is virtually abelian or contains a nonabelian free subgroup. We prove this for groups Gamma acting geometrically on a proper CAT(0) space X in two general situations, with no assumption of geodesic completeness. First, the alternative holds for every subgroup of Gamma whenever X has flat rank at most two, extending the geometric-action case of the theorem of Osajda and Przytycki on two-dimensional complexes to proper CAT(0) spaces of arbitrary dimension without polyhedral or piecewise smooth structure. Second, the alternative holds for every subgroup of Gamma in arbitrary flat rank whenever every irreducible non-Euclidean factor of a minimal Gamma-invariant splitting of X either has flat rank one or admits no rank-one isometry from a finite-index subgroup of Gamma. The proofs analyze the hitting measure of a symmetric random walk on the subgroup in the Tits boundary of X.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/tree/main/lean (earlier snapshot at tag [`v1.01`](https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/tree/v1.01/lean); this `main` description and [`lean/README.md`](lean/README.md) supersede the broader wording at `v1.01`).

**Partial formalization.** Of the three statements compared in `lean/RegistryChallenge.lean`, usable conditional Lean 4 coverage currently holds for **Theorem 1.2 (restated as Theorem 3.1(2))** and **Theorem 3.1(1)**. **Theorem 1.1 (restated as Theorem 2.1, `SubgroupsCAT0Tits.theorem_2_1`) does not currently have usable formal coverage:** one field of its input record (`RankTwoPublishedInputs.kl20_currents`, clause `(4)`) quantifies universally over all dimensions and proper metric spaces in a way that has no instance (at dimension `k = 0` on a one-point space mapped to `0 ∈ ℝ²`, every integral current on `ℝ²` vanishes on the unbounded test function `b(x) = 1 + ‖x‖`, while the raw pushforward evaluates to `1`). This defect affects only the Lean input specification of `theorem_2_1`; it is not a counterexample to the paper's theorem and does not affect `theorem_3_1_part1` or `theorem_3_1_part2`, which use separate input records.

The two usable higher-rank theorems (`theorem_3_1_part1` and `theorem_3_1_part2`) are conditional on cited results and short steps of this paper's proof concerning boundaries, buildings, and random walks passed as explicit theorem parameters. These [assumptions](lean/README.md#what-is-assumed) are not proved in Lean. Theorem 1.2 (Theorem 3.1(2)) also relies in part on preprints (`[WTA26]`/`[CLS26a,b]`). All three compared declarations passed `lake comparator` with `nanoda` 0.4.32 using only Lean's three standard axioms and contain no `sorry` or custom axioms, with `theorem_2_1` vacuous until its input types are repaired.

Theorem numbers as in version 2 of the paper (the Lean declarations were written against version 1 numbering, which matches version 2 for Theorems 1.1/2.1, 1.2/3.1(2), and 3.1(1)).

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_subgroups-cat0-groups-tits-alternative/

## Contents

- `paper/subgroups_cat0_groups_tits_alternative_v2.pdf`: the paper (v2, 23 pages).
- `paper/subgroups_cat0_groups_tits_alternative_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:03:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981220** (`2026-12-22 20:15:22 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:25:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981662** (`2026-12-26 08:00:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
