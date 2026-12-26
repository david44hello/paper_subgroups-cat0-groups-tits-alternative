<!-- LIVE-LINKS-START -->
**Partial formalization. Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Scope update (superseding the broader wording at tag `v1.01` and older comments inside the frozen `.lean` files):** usable conditional Lean 4 proofs currently cover **Theorem 1.2 / Theorem 3.1(2)** (`theorem_3_1_part2`) and **Theorem 3.1(1)** (`theorem_3_1_part1`), assuming cited results and short steps of this paper's own proof concerning boundaries, buildings, and random walks passed as explicit theorem parameters (listed below; no custom Lean axioms). **Theorem 1.1 / Theorem 2.1 (`theorem_2_1`) does not currently have usable formal coverage** because clause `(4)` of its input record `RankTwoPublishedInputs.kl20_currents` has no instance (see below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof using only Lean's three standard axioms | passed |
| nanoda | an independent proof checker (`nanoda 0.4.32` and bundled `nanoda 0.4.19`) re-checked every compared proof | passed |
| Comparator | the declarations proved match the statements in `RegistryChallenge.lean` (2 usable conditional; 1 with an unsatisfiable input premise) | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_subgroups-cat0-groups-tits-alternative/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Lean 4 formalization: Subgroups of CAT(0) groups and the Tits alternative

Lean 4 source: https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/tree/main/lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative).

This folder provides a **partial** Lean 4 formalization of Dave Goel, *Subgroups of CAT(0) groups and the Tits alternative* (version 1: December 22, 2026, [DOI: 10.5281/zenodo.25542041](https://doi.org/10.5281/zenodo.25542041); version 2: December 26, 2026, [DOI: 10.5281/zenodo.25649034](https://doi.org/10.5281/zenodo.25649034)). This `README.md` on `main` supersedes the earlier broader descriptions at tag `v1.01` and older "zero own steps" comments in the unchanged frozen `.lean` files (`SubgroupsCAT0Tits/Defs.lean` lines 1191–1193, 1336–1337 and `SubgroupsCAT0Tits/Paper/Statements.lean` line 74).

All three compared declarations in `RegistryChallenge.lean` compile with zero `sorry`s, no custom Lean `axiom` declarations, and only Lean's three standard axioms, and pass `lake comparator` and `nanoda 0.4.32`. However, only **two** of the three declarations (`theorem_3_1_part1` and `theorem_3_1_part2`) currently have usable premises; **`theorem_2_1` does not have usable formal coverage** until its metric-current input record is repaired.

## What Is Proved (Usable Conditional Coverage: 2 of 3 Compared Declarations)

- **Theorem 3.1(1) (`SubgroupsCAT0Tits.theorem_3_1_part1`, compared — conditional, usable).** Let `Γ` act geometrically on a nonempty proper CAT(0) space `X` with minimal nonempty closed convex `Γ`-invariant splitting `X' = ℝ^m × X_1 × ⋯ × X_k` and finite-index factor-preserving subgroup `Γ₀ ≤ Γ`. If a finitely generated subgroup `H ≤ Γ₀` admits a symmetric generating probability measure `μ` with finite first moment and positive linear drift on some factor `X_i` that either has flat rank `≤ 1` or has Tits boundary `(∂X_i, ∠_T)` a thick spherical building without round sphere join factor, then `H` contains `F₂`. Conditional on `HigherRankPart1Inputs` (cited classical literature `[Kle99]`, Kingman/`[KM99]`/`[Kai03]`, `[AB08]`, `[KL97]`, `[CM15]`, `[BH99]`, `[BL05]`, together with the short building, boundary, and random-walk interface steps itemized below). Does not use `kl20_currents`.
- **Theorem 1.2 / Theorem 3.1(2) (`SubgroupsCAT0Tits.theorem_3_1_part2`, compared — conditional, usable).** If every factor `X_i` (`1 ≤ i ≤ k`) of the minimal splitting either has flat rank `≤ 1` or satisfies that the projection of `Γ₀` onto `X_i` contains no rank-one isometry, then every subgroup `H ≤ Γ` is virtually abelian or contains `F₂`. Deduced from `theorem_3_1_part1`, `lemma_zero_drift_eucl`, and `HigherRankPart2Inputs` (`[AB98]`/`[Cap09]`, `[Kes59]`, and `wta26_rank_rigidity` citing the companion preprints `[WTA26]`/`[CLS26a,b]`). Does not use `kl20_currents`.

## What Lacks Usable Coverage (1 of 3 Compared Declarations)

- **Theorem 1.1 / Theorem 2.1 (`SubgroupsCAT0Tits.theorem_2_1`, compared — NO usable formal coverage at present).** Although `theorem_2_1` is compared in `RegistryChallenge.lean` and its proof term passes Lean 4 and `nanoda 0.4.32`, its input record `RankTwoPublishedInputs.kl20_currents` has an **unsatisfiable field** (clause `(4)`, `SubgroupsCAT0Tits/Defs.lean` lines 1448–1456, mirrored in `RegistryChallenge.lean` lines 509, 554–555, 713–716, 781–787):
  - Clause `(4)` universally quantifies over **every** dimension `k`, proper metric space `Y`, and Lipschitz map into `ℝ²`, asserting that raw `currentPushforward` sends every compactly supported integral current to an integral current.
  - Taking `k = 0`, the one-point metric space, its unit point current, and the constant map to `0 ∈ ℝ²`, the unbounded test function `b(x) = 1 + ‖x‖` on `ℝ²` forces every integral current on `ℝ²` to vanish on `b` (`Defs.lean` lines 1013–1018, 1033), whereas `currentPushforward` evaluates the pullback (the admissible constant `1`) and returns `1` (`Defs.lean` lines 1101–1103).
  - Hence `RankTwoPublishedInputs` has no instance, so the Lean implication `theorem_2_1` does not currently provide usable formal coverage of Theorem 1.1 / Theorem 2.1 (even though the proof only invokes clause `(4)` at dimensions 2 and 3 in Proposition 2.19). This finding concerns formal coverage only; it is not a counterexample to the printed theorem, and it does not affect `theorem_3_1_part1` or `theorem_3_1_part2`, which use separate input records.

## What Is Assumed

No custom Lean `axiom` declarations appear anywhere in this package; every cited external theorem and short interface step is passed as an explicit typed theorem parameter in `SubgroupsCAT0Tits/Defs.lean` and is not formalized in Lean. Earlier "zero own steps" comments in the frozen `.lean` files (`SubgroupsCAT0Tits/Defs.lean` lines 1191–1193, 1336–1337 and `SubgroupsCAT0Tits/Paper/Statements.lean` line 74) are **superseded** by the full list below:

1. **`HigherRankPart1Inputs` (for the usable conditional theorems `theorem_3_1_part1` and `theorem_3_1_part2`):**
   - `kleiner_rank_one`: `[Kle99, Thm. C]` (Tits boundary dimension bound in flat rank `≤ 1`, packaging the short consequence at `Defs.lean` lines 682–687 that distinct points in a `0`-dimensional Tits boundary have Tits angle `π`).
   - `rw_inputs`: Kingman (1968), `[KM99, Thm. 2.1]`, and `[Kai03]` (almost-sure drift, ray-tracking, double ergodicity of the Poisson boundary `(B, ν_B)`, the equivariant measurable Poisson-boundary factor map `π_B : B → ∂X` pushing `ν_B` forward to the hitting distribution `ν`, and shift compatibility `ξ_pos(walkShift ω) ↦ ξ_pos ω`; Lean derives double ergodicity of `(∂X, ν)` from this data; positive drift itself is a hypothesis of `theorem_3_1_part1`).
   - `parallel_inputs`: `[BH99, Thm. II.2.14]` (parallel-set splitting).
   - `building_inputs` (`SphericalBuildingEquatorInputs`): `SphericalBuildingWeylTheoryFull` (`[AB08]`, `[KL97]`, `[CM15]`, including the short antipode-distance, vertex-stabilizer, and opposite-residue length specializations at `Defs.lean` lines 471–474 and 502–509), `lunule_lemma` (chamber-level form of `[CM15, Lem. 2.9]` and `[CM15, Lem. 3.3]`, folding in the two-sentence initial-segment step of Lemma 3.6(2) at `Defs.lean` lines 764–773), `half_apartment_thickness_join` (`[CM15, Lem. 2.12]`, thickness of walls into three half-apartments whose pairwise unions are apartments, including the opposite-residue thickness application at `Defs.lean` lines 778–792), `cat1_unique_geodesic` (`[BH99, Prop. II.1.4 & Thm. II.9.13]`), and `balser_lytchak_center` (`[BL05, Prop. 1.4]`).
2. **`HigherRankPart2Inputs` (for the usable conditional theorem `theorem_3_1_part2` only):**
   - `hAB` (`[AB98]`/`[Cap09]`), `kesten_pos_drift` (`[Kes59]`/`[BH99]`, including the packaged drift consequence at `Defs.lean` lines 880–891), and `wta26_rank_rigidity` (`[WTA26, Lem. 4.1, Thm. 1.4 & Lem. 4.3]`, building on `[CLS26a, CLS26b]`, used only in `theorem_3_1_part2`).
3. **`RankTwoPublishedInputs` (for `theorem_2_1` — UNSATISFIABLE in clause `(4)` of `kl20_currents`, so `theorem_2_1` has no usable coverage at present):**
   - `hAB`: `[AB98, Cor. B]` / `[Cap09, Cor. 1.3]` (amenable subgroups of geometric CAT(0) groups are virtually abelian).
   - `kleiner_rank_one` and `kleiner_rank_two_dim`: `[Kle99, Thm. C]` (Tits boundary and asymptotic cone dimension bounds in flat rank `≤ 1` and `≤ 2`, including the angle-`π` specialization at `Defs.lean` lines 682–687).
   - `rw_inputs`, `parallel_inputs`, `cm15_geodesic_in_parallel`, `kesten_pos_drift` (including the packaged drift consequence at `Defs.lean` lines 1208–1215), `bh99_geometric_semisimple`, `bh99_cat1_tits`, `bh99_flat_strip_2`, `bh99_reshetnyak_double` (as above and `[CM15, Lem. 2.8]`, `[BH99]`). (The flat sector property `[BH99, Prop. II.9.9]` for `1`-Lipschitz radial maps with geodesic boundary line is proved directly in Lean from `IsCAT0 X`.)
   - `topology_dim_theory`: Hurewicz–Wallman (*Dimension Theory*, Thm. VI.4) and Brouwer (packaging the short consequence at `Defs.lean` lines 1326–1332 that no embedded `S¹` lies in a compact first-countable Hausdorff contractible space of covering dimension `≤ 1`, together with the finite closed sum theorem for covering dimension).
   - `kl20_currents`: seven explicit clauses from `[KL20]` and Ambrosio–Kirchheim (`[AK00]`) metric integral current theory (not in Mathlib), openly noting the short interface steps folded into clauses (1), (2), (3), (4), and (7) — and the **unsatisfiability of clause (4)** noted above:
     - (1) `[KL20, Thms. 9.4 & 9.5]` existence of an area-minimizing local 2-cycle `S`, asymptotic filling vanishing, and support-limit inclusion supplied directly for the difference of reflected parametrized half-plane cones `Q_of p` (`Defs.lean` lines 1355–1382);
     - (2) `[KL20, §2.5]` Lipschitz radial half-plane current mass bound, and local integral 2-cycle boundary cancellation for two radial distance-preserving Lipschitz half-plane maps agreeing on `∂ℍ` (`Defs.lean` lines 1393–1402);
     - (3) `[KL20, §2.6]` coarea/ball-slicing for local integral 2-cycles (`Defs.lean` starting at line 1403), including the restricted filling identity (`Defs.lean` lines 1410–1425);
     - (4) `[AK00, Thm. 4.6]` constancy theorem in `ℝ²` (`planarMult` mass bound, zero-outside-support, homology additivity), universal Lipschitz pushforward integrality/support (**unsatisfiable at `k = 0`**, `Defs.lean` lines 1448–1456 — makes `RankTwoPublishedInputs` uninhabited), and absolute multiplicity `|planarMult ρ (Φ_# Q_s)| = 1` for the ball-restricted reflected radial half-plane cone `Q_s`;
     - (5) `[KL20, Lem. 3.4]` uniform filling lower bound (`ENNReal`-valued `fillingDensity`);
     - (6) `[KL20, Prop. 4.5]` uniform asymptotic filling threshold;
     - (7) `[KL20, §2.7]` localized Lipschitz homotopy formula on `B_R(p)` with boundary-homotopy error term `E` vanishing on stationary boundary portions.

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
