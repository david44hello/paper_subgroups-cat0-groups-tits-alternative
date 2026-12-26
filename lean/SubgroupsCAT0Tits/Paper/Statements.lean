-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs

/-!
# Paper Statements (Theorem 1.1 / Theorem 2.1 and Theorem 1.2 / Theorem 3.1)

Exact Lean formalizations of both main theorems — Theorem 1.1 / Theorem 2.1 (flat rank ≤ 2)
and Theorem 1.2 / Theorem 3.1 (parts 1 and 2, higher rank) — of
"Subgroups of CAT(0) groups and the Tits alternative" (v1).
-/

@[expose] public section

namespace SubgroupsCAT0Tits.Paper

/-- **Theorem 3.1(1) (`thm:higher_rank` part 1):**
Let `Γ` act geometrically (properly discontinuously and cocompactly by isometries) on a nonempty
proper CAT(0) space `X`, with minimal nonempty closed convex `Γ`-invariant splitting
`X' = ℝ^m × X_1 × ⋯ × X_k` and finite-index factor-preserving subgroup `Γ₀ ≤ Γ`.
If a finitely generated subgroup `H ≤ Γ₀` admits a symmetric generating probability measure `μ`
(possibly countably supported) with finite first moment and strictly positive linear drift on
some factor `X_i` that either has flat rank at most `1` or has Tits boundary `(∂X_i, ∠_T)`
a thick spherical building without round sphere join factor, then `H` contains a nonabelian
free subgroup `F₂`.

Uses ONLY published classical inputs (`HigherRankPart1Inputs`: `[CM09, Thm. 1.9]`,
`[Kle99, Thm. C]`, Kingman, `[KM99, Thm. 2.1]`, `[Kai03]`, `[AB08]`, `[KL97]`, `[CM15]`,
`[BH99]`, `[BL05]`) — zero unrefereed preprints. -/
def Theorem_3_1_Part1_Stmt : Prop :=
  HigherRankPart1Inputs →
  ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (_hact : IsGeometricAction Γ X) (S : MinimalSplittingData Γ X)
    (H : Subgroup S.Γ₀) (_hfg : Group.FG H) (i : Fin S.k),
    letI := S.instMetric i
    letI := S.instProper i
    letI := S.factorAction H i
    ∀ (μ : CountableProb H),
      μ.IsSymmetric →
      μ.IsGenerating →
      μ.HasFiniteFirstMoment (S.o_i i) →
      HasPositiveLinearDrift μ (S.o_i i) →
      (HasFlatRankLE (S.X_i i) 1 ∨
        IsThickSphericalBuilding (GeodesicRay (S.o_i i)) titsAngle) →
      ContainsFreeSubgroup2 H

/-- **Theorem 1.2 / Theorem 3.1(2) (`thm:intro_higher` / `thm:higher_rank` part 2):**
Let `Γ` act properly discontinuously and cocompactly by isometries on a nonempty proper CAT(0)
space `X`, with minimal splitting `X' = ℝ^m × X_1 × ⋯ × X_k` and finite-index factor-preserving
subgroup `Γ₀ ≤ Γ` projecting to cocompact subgroups `Γ_i ≤ Is(X_i)`. Suppose that each factor
`X_i` (`1 ≤ i ≤ k`) either has flat rank at most `1` or satisfies that `Γ_i` contains no
rank-one isometry of `X_i`. Then every subgroup `H ≤ Γ` is virtually abelian or contains a
nonabelian free subgroup `F₂`.

Uses `HigherRankPart1Inputs` plus `HigherRankPart2Inputs` (`[AB98, Cor. B]`/`[Cap09, Cor. 1.3]`,
`[Kes59]`/`[BH99]`, and `[WTA26, Lem. 4.1, Thm. 1.4 & Lem. 4.3]` citing `[CLS26a, CLS26b]`). -/
def Theorem_3_1_Part2_Stmt : Prop :=
  HigherRankPart1Inputs →
  ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) (S : MinimalSplittingData Γ X),
    HigherRankPart2Inputs Γ X hact S →
    (∀ i : Fin S.k,
      letI := S.instMetric i
      letI := S.act_i i
      HasFlatRankLE (S.X_i i) 1 ∨ ¬ ∃ g : S.Γ₀, IsRankOneIsometry (S.X_i i) g) →
    ∀ H : Subgroup Γ, IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H

/-- **Theorem 1.1 / Theorem 2.1 (`thm:intro_rank_two` / `thm:rank_two`):**
Let `Γ` act properly discontinuously and cocompactly by isometries on a nonempty proper CAT(0)
space `X` of flat rank at most `2`. Then every subgroup `H ≤ Γ` is virtually abelian or contains
a nonabelian free subgroup `F₂`.

Uses ONLY published classical inputs (`RankTwoPublishedInputs`: `[AB98]`/`[Cap09]`, `[Kes59]`,
`[BH99]`, `[Kle99]`, `[CM15]`, `[KM99]`/`[Kai03]`, `[KL20]`, Hurewicz–Wallman) — zero
unrefereed preprints (`[CLS26a,b]` / `[WTA26]` / `[Sta22]` do NOT appear). -/
def Theorem_2_1_Stmt : Prop :=
  RankTwoPublishedInputs →
  ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X],
    IsGeometricAction Γ X →
    HasFlatRankLE X 2 →
    ∀ H : Subgroup Γ, IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H

end SubgroupsCAT0Tits.Paper
