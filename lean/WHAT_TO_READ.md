# What to Read

This guide points readers to the exact files needed to inspect the Lean 4 formalization of *Subgroups of CAT(0) groups and the Tits alternative* (Dave Goel, December 22, 2026; [DOI: 10.5281/zenodo.25542041](https://doi.org/10.5281/zenodo.25542041)).

The comments above the compared theorem statements in `SubgroupsCAT0Tits/Paper/Statements.lean` name all hypotheses (`RegistryChallenge.lean` strips comments to remain within the 1,000-line registry limit). All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment. Always read the formal type signatures in `RegistryChallenge.lean` and `SubgroupsCAT0Tits/Defs.lean` as the authoritative specification.

1. **Compared statements and definitions (`comparator.json` target):** read [RegistryChallenge.lean](RegistryChallenge.lean) (verbatim copy of [SubgroupsCAT0Tits/Defs.lean](SubgroupsCAT0Tits/Defs.lean) and [SubgroupsCAT0Tits/Paper/Statements.lean](SubgroupsCAT0Tits/Paper/Statements.lean) plus the three compared theorem declarations `SubgroupsCAT0Tits.theorem_2_1`, `SubgroupsCAT0Tits.theorem_3_1_part1`, and `SubgroupsCAT0Tits.theorem_3_1_part2` listed in [comparator.json](comparator.json)).
2. **Claim-by-claim table:** read [CLAIM_MAP.tsv](CLAIM_MAP.tsv) to check how every numbered Theorem, Proposition, Lemma, and Corollary of version 1 of the preprint maps to Lean declarations and which cited external theorems appear as explicit typed hypotheses.
3. **Proof modules (zero `sorry`, standard axioms only):**
   - **Foundations:** [Amenability.lean](SubgroupsCAT0Tits/Proofs/Amenability.lean), [CAT0Basics.lean](SubgroupsCAT0Tits/Proofs/CAT0Basics.lean), [VisualBoundary.lean](SubgroupsCAT0Tits/Proofs/VisualBoundary.lean), [Busemann.lean](SubgroupsCAT0Tits/Proofs/Busemann.lean), [WalkBasics.lean](SubgroupsCAT0Tits/Proofs/WalkBasics.lean).
   - **Section 3 (Higher-rank subgroups — Theorem 1.2 / Theorem 3.1):**
     - [MissingDist.lean](SubgroupsCAT0Tits/Proofs/MissingDist.lean) — `(R1)` generic antipodality, `(R2)` `H`-duality, `(R3)` double ergodicity of the hitting distribution (derived from the supplied equivariant Poisson-boundary factor map in `rw_inputs`), `lem:pi_conv`, `lem:constancy`, and `prop:missing_dist`.
     - [WeylBuilding.lean](SubgroupsCAT0Tits/Proofs/WeylBuilding.lean), [BuildingTopology.lean](SubgroupsCAT0Tits/Proofs/BuildingTopology.lean), [Equators.lean](SubgroupsCAT0Tits/Proofs/Equators.lean) — `lem:equator_building` (1)–(3) and `lem:gram_schmidt_type`.
     - [StabilizeReturn.lean](SubgroupsCAT0Tits/Proofs/StabilizeReturn.lean) and [HigherRankHelpers.lean](SubgroupsCAT0Tits/Proofs/HigherRankHelpers.lean) — `lem:stabilize`, `lem:zero_drift_eucl`, and first-return drift preservation.
     - [HigherRank.lean](SubgroupsCAT0Tits/Proofs/HigherRank.lean) — `theorem_3_1_part1` and `theorem_3_1_part2`.
   - **Section 2 (Flat rank ≤ 2 — Theorem 1.1 / Theorem 2.1):**
     - [RankTwoPrelims.lean](SubgroupsCAT0Tits/Proofs/RankTwoPrelims.lean) — `lem:rt_full`, `lem:rt_fixed`, `lem:rt_tripod`, `lem:rt_half_pi`, `lem:rt_star`, `prop:rt_arcs`, `lem:rt_two`, `lem:rt_constant`, `prop:rt_minimal`.
     - [PeriodicHalfPlane.lean](SubgroupsCAT0Tits/Proofs/PeriodicHalfPlane.lean) — uniform parallel 2-flat bound `Λ`, `lem:rt_separation`, `prop:rt_period`, `cor:rt_finite`, `lem:rt_no_accum`.
     - [RankTwoHalfPlane.lean](SubgroupsCAT0Tits/Proofs/RankTwoHalfPlane.lean) — `lem:rt_exists`, `lem:rt_operators`, direct CAT(0) proof of the flat sector property, `double_asymptotic_cone_dim_le_two`, `ENNReal` filling-density lemmas, Lipschitz current pushforward mass bound, CAT(0) geodesic homotopy construction, and `prop:rt_half_plane`.
     - [RankTwo.lean](SubgroupsCAT0Tits/Proofs/RankTwo.lean) — `lem:rt_ends_in_S`, `prop:rt_sphere_in_S`, `lem:rt_local_geod`, and `theorem_2_1`.
4. **Non-vacuity witnesses and axiom probe:** read [NonVacuity.lean](SubgroupsCAT0Tits/NonVacuity.lean) and [PrintAxioms.lean](PrintAxioms.lean).
