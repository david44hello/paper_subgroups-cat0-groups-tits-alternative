<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The Lean proofs of both main theorems assume cited results and short steps of this paper's own proof concerning metric currents, boundaries and buildings. The assumptions are listed below. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof using only Lean's three standard axioms | passed |
| nanoda | an independent proof checker (`nanoda 0.4.32` and bundled `nanoda 0.4.19`) re-checked every compared proof | passed |
| Comparator | the theorems that are proved are exactly the ones we state in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_subgroups-cat0-groups-tits-alternative/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Lean 4 formalization: Subgroups of CAT(0) groups and the Tits alternative

Lean 4 source: https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/tree/main/lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative).

This folder formalizes both main theorems of version 1 of Dave Goel, *Subgroups of CAT(0) groups and the Tits alternative* (December 22, 2026; [DOI: 10.5281/zenodo.25542041](https://doi.org/10.5281/zenodo.25542041)). Each compared theorem in `RegistryChallenge.lean` is proved with zero `sorry`s, no custom Lean `axiom` declarations, and only Lean's three standard axioms, given explicit cited external inputs and short interface steps passed as theorem parameters (not formalized in Lean, listed in full below), and checked with `lake comparator` and `nanoda 0.4.32`.

## What Is Proved

- **Theorem 1.1 / Theorem 2.1 (`SubgroupsCAT0Tits.theorem_2_1`, compared).** Let `Γ` act properly discontinuously and cocompactly by isometries on a nonempty proper CAT(0) space `X` of flat rank at most `2`. Then every subgroup `H ≤ Γ` is virtually abelian or contains a nonabelian free subgroup `F₂`. Proved given `RankTwoPublishedInputs` (cited classical literature `[AB98]`/`[Cap09]`, `[Kes59]`, `[BH99]`, `[Kle99]`, `[CM15]`, Kingman/`[KM99]`/`[Kai03]`, `[KL20]`/`[AK00]`, Hurewicz–Wallman/Brouwer, together with the short boundary and metric-current interface steps itemized below).
- **Theorem 3.1(1) (`SubgroupsCAT0Tits.theorem_3_1_part1`, compared).** Let `Γ` act geometrically on a nonempty proper CAT(0) space `X` with minimal nonempty closed convex `Γ`-invariant splitting `X' = ℝ^m × X_1 × ⋯ × X_k` and finite-index factor-preserving subgroup `Γ₀ ≤ Γ`. If a finitely generated subgroup `H ≤ Γ₀` admits a symmetric generating probability measure `μ` with finite first moment and positive linear drift on some factor `X_i` that either has flat rank `≤ 1` or has Tits boundary `(∂X_i, ∠_T)` a thick spherical building without round sphere join factor, then `H` contains `F₂`. Proved given `HigherRankPart1Inputs` (cited classical literature `[Kle99]`, Kingman/`[KM99]`/`[Kai03]`, `[AB08]`, `[KL97]`, `[CM15]`, `[BH99]`, `[BL05]`, together with the short building and Poisson-boundary interface steps itemized below).
- **Theorem 1.2 / Theorem 3.1(2) (`SubgroupsCAT0Tits.theorem_3_1_part2`, compared).** If every factor `X_i` (`1 ≤ i ≤ k`) of the minimal splitting either has flat rank `≤ 1` or satisfies that the projection of `Γ₀` onto `X_i` contains no rank-one isometry, then every subgroup `H ≤ Γ` is virtually abelian or contains `F₂`. Deduced from `theorem_3_1_part1`, `lemma_zero_drift_eucl`, and `HigherRankPart2Inputs` (`[AB98]`/`[Cap09]`, `[Kes59]`, and `wta26_rank_rigidity` citing `[WTA26]`/`[CLS26a,b]`).

## What Is Assumed

No custom Lean `axiom` declarations appear anywhere in this package; every cited external theorem and short interface step is passed as an explicit typed theorem parameter in `SubgroupsCAT0Tits/Defs.lean` and is not formalized in Lean:

1. **`RankTwoPublishedInputs` (for `theorem_2_1`):**
   - `hAB`: `[AB98, Cor. B]` / `[Cap09, Cor. 1.3]` (amenable subgroups of geometric CAT(0) groups are virtually abelian).
   - `kleiner_rank_one` and `kleiner_rank_two_dim`: `[Kle99, Thm. C]` (Tits boundary and asymptotic cone dimension bounds in flat rank `≤ 1` and `≤ 2`, with `kleiner_rank_one` packaging the one-sentence consequence that distinct points in a `0`-dimensional Tits boundary have Tits angle `π`).
   - `rw_inputs`: Kingman (1968), `[KM99, Thm. 2.1]`, and `[Kai03]` (almost-sure drift, ray-tracking, double ergodicity of the Poisson boundary `(B, ν_B)`, and the equivariant measurable Poisson-boundary factor map `π_B : B → ∂X` pushing `ν_B` forward to the hitting distribution `ν` together with shift compatibility `ξ_pos(walkShift ω) ↦ ξ_pos ω`; Lean derives double ergodicity of `(∂X, ν)` from this data).
   - `parallel_inputs` and `cm15_geodesic_in_parallel`: `[BH99, Thm. II.2.14]` and `[CM15, Lem. 2.8]` (parallel-set splitting and rays in parallel sets).
   - `kesten_pos_drift`: `[Kes59]` and `[BH99]` (positive linear drift of uniform symmetric generating random walks on finitely generated nonamenable subgroups).
   - `bh99_geometric_semisimple`, `bh99_cat1_tits`, `bh99_flat_strip_2`, `bh99_reshetnyak_double`: `[BH99, Prop. II.1.4, Thm. II.2.13, Cor. II.2.8, Thm. II.6.8, Thm. II.9.13, Prop. II.9.20, Thm. II.11.3]`. (The flat sector property `[BH99, Prop. II.9.9]` for `1`-Lipschitz radial maps with geodesic boundary line is proved directly in Lean from `IsCAT0 X`.)
   - `topology_dim_theory`: Hurewicz–Wallman (*Dimension Theory*, Thm. VI.4) and Brouwer (packaging the one-sentence consequence that no embedded `S¹` lies in a compact first-countable Hausdorff contractible space of covering dimension `≤ 1`, together with the finite closed sum theorem for covering dimension).
   - `kl20_currents`: seven explicit clauses from `[KL20]` and Ambrosio–Kirchheim (`[AK00]`) metric integral current theory (which is not in Mathlib), openly noting the short interface steps folded into clauses (1), (2), (4), and (7):
     - (1) `[KL20, Thms. 9.4 & 9.5]` existence of an area-minimizing local 2-cycle `S`, asymptotic filling vanishing, and support-limit inclusion supplied directly for the difference of reflected parametrized half-plane cones `Q_of p`;
     - (2) `[KL20, §2.5]` Lipschitz radial half-plane current mass bound, and local integral 2-cycle boundary cancellation for two radial distance-preserving Lipschitz half-plane maps agreeing on `∂ℍ` (Lean applies it to the doubled cone after checking `Ψ(∂ℍ) ⊆ F` and radiality);
     - (3) `[KL20, §2.6]` coarea/ball-slicing for local integral 2-cycles;
     - (4) `[AK00, Thm. 4.6]` constancy theorem in `ℝ²` (`planarMult` mass bound, zero-outside-support, homology additivity), Lipschitz pushforward integrality/support, and absolute multiplicity `|planarMult ρ (Φ_# Q_s)| = 1` for the ball-restricted reflected radial half-plane cone `Q_s` (supported in `spt(Q) ∩ closedBall o s` and agreeing with `Q` on `ball o s`) under the stated geometric boundary conditions (Lean derives the Proposition 2.19 Step 1 mass contradiction from this and the constancy clauses);
     - (5) `[KL20, Lem. 3.4]` uniform filling lower bound (`ENNReal`-valued `fillingDensity`);
     - (6) `[KL20, Prop. 4.5]` uniform asymptotic filling threshold;
     - (7) `[KL20, §2.7]` localized Lipschitz homotopy formula on `B_R(p)` with boundary-homotopy error term `E` vanishing on stationary boundary portions (Lean verifies the geometric boundary conditions and derives the Proposition 2.19 Step 3 filling estimate).
2. **`HigherRankPart1Inputs` (for `theorem_3_1_part1` and `theorem_3_1_part2`):**
   - `kleiner_rank_one`, `rw_inputs`, `parallel_inputs` (same inputs as above).
   - `building_inputs` (`SphericalBuildingEquatorInputs`): `SphericalBuildingWeylTheoryFull` (`[AB08]`, `[KL97]`, `[CM15]`, including the short antipode-distance and vertex-stabilizer consequences), `lunule_lemma` (chamber-level form of `[CM15, Lem. 2.9]` and `[CM15, Lem. 3.3]`, folding in the two-sentence initial-segment step of Lemma 3.6(2)), `half_apartment_thickness_join` (`[CM15, Lem. 2.12]`, thickness of walls into three half-apartments whose pairwise unions are apartments), `cat1_unique_geodesic` (`[BH99, Prop. II.1.4 & Thm. II.9.13]`), and `balser_lytchak_center` (`[BL05, Prop. 1.4]`).
3. **`HigherRankPart2Inputs` (for `theorem_3_1_part2` only):**
   - `hAB` (`[AB98]`/`[Cap09]`), `kesten_pos_drift` (`[Kes59]`/`[BH99]`), and `wta26_rank_rigidity` (`[WTA26, Lem. 4.1, Thm. 1.4 & Lem. 4.3]`, building on `[CLS26a, CLS26b]`, used only in `theorem_3_1_part2`).

## Reading Guide and Files

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the module-by-module reading guide, [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the item-by-item mapping from version 1 of the paper to Lean declarations, [SubgroupsCAT0Tits/NonVacuity.lean](SubgroupsCAT0Tits/NonVacuity.lean) for compiled non-vacuity witnesses, and [PrintAxioms.lean](PrintAxioms.lean) for the axiom probe.

## How to Verify

Install Lean 4 (`elan`, toolchain pinned in `lean-toolchain`), then run:

```bash
./scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

Expected output: `PASS SubgroupsCAT0Tits build and axiom check` (showing only Lean's three standard axioms for `theorem_2_1`, `theorem_3_1_part1`, and `theorem_3_1_part2`), followed by `comparator` exiting with status `0`.

## License

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
