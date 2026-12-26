-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core CAT(0) Geometry Toolkit

Proves the Bruhat–Tits CN midpoint inequality, the deterministic broken-geodesic
squared-distance lower bound (adapted from the companion Apache-2.0 `WeakTitsCAT0` library),
convexity of the distance function along geodesics, and closed convexity of displacement
sublevel sets `D(F, R)`.
-/

@[expose] public section

namespace SubgroupsCAT0Tits

/-- Bruhat–Tits CN midpoint inequality derived from `IsCAT0`:
for any `x, y : X`, there exists `m : X` with
`d(m, z)² ≤ (d(x, z)² + d(y, z)²) / 2 - d(x, y)² / 4` for all `z : X`. -/
theorem exists_midpoint_cn {X : Type*} [MetricSpace X] (hcat : IsCAT0 X) (x y : X) :
    ∃ m : X, ∀ z : X,
      dist m z ^ 2 ≤ (dist x z ^ 2 + dist y z ^ 2) / 2 - dist x y ^ 2 / 4 := by
  obtain ⟨γ, hγ⟩ := hcat.1 x y
  refine ⟨γ (1 / 2), fun z => ?_⟩
  obtain ⟨η, hη⟩ := hcat.1 x z
  have h := hcat.2 x y z γ η hγ hη (1 / 2) (by norm_num) 1 (by norm_num)
  rw [hη.2.1] at h
  linarith

/-- Convexity of the distance function between two geodesic segments starting at the same point. -/
theorem dist_geodesic_le_of_same_origin {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {x y z : X} {γ η : ℝ → X} (hγ : IsGeodesicSegment x y γ) (hη : IsGeodesicSegment x z η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ t) (η t) ≤ t * dist y z := by
  have h := hcat.2 x y z γ η hγ hη t ht t ht
  have hsq : dist (γ t) (η t) ^ 2 ≤ (t * dist y z) ^ 2 := by
    nlinarith
  have ht0 : 0 ≤ t := ht.1
  have hnn : 0 ≤ t * dist y z := mul_nonneg ht0 dist_nonneg
  nlinarith [dist_nonneg (x := γ t) (y := η t)]

/-- Reversing a `[0, 1]`-parametrized geodesic segment yields a geodesic segment from `y` to `x`. -/
theorem isGeodesicSegment_rev {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) :
    IsGeodesicSegment y x (fun t => γ (1 - t)) := by
  refine ⟨by simp [hγ.2.1], by simp [hγ.1], fun s hs t ht => ?_⟩
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hγ.2.2 (1 - s) hs' (1 - t) ht', dist_comm]
  have habs : |(1 - s) - (1 - t)| = |s - t| := by
    have : (1 - s) - (1 - t) = -(s - t) := by ring
    rw [this, abs_neg]
  rw [habs]

/-- Convexity of the CAT(0) distance function between two geodesic segments `γ₁` (from `x₁` to `y₁`)
and `γ₂` (from `x₂` to `y₂`): `d(γ₁(t), γ₂(t)) ≤ (1 - t) d(x₁, x₂) + t d(y₁, y₂)` for `t ∈ [0, 1]`. -/
theorem dist_geodesic_convex {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {x₁ y₁ x₂ y₂ : X} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsGeodesicSegment x₁ y₁ γ₁) (h₂ : IsGeodesicSegment x₂ y₂ γ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ₁ t) (γ₂ t) ≤ (1 - t) * dist x₁ x₂ + t * dist y₁ y₂ := by
  obtain ⟨δ, hδ⟩ := hcat.1 x₁ y₂
  have hδ_rev : IsGeodesicSegment y₂ x₁ (fun s => δ (1 - s)) := isGeodesicSegment_rev hδ
  have h₂_rev : IsGeodesicSegment y₂ x₂ (fun s => γ₂ (1 - s)) := isGeodesicSegment_rev h₂
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hA : dist (γ₁ t) (δ t) ≤ t * dist y₁ y₂ :=
    dist_geodesic_le_of_same_origin hcat h₁ hδ ht
  have hB : dist (δ (1 - (1 - t))) (γ₂ (1 - (1 - t))) ≤ (1 - t) * dist x₁ x₂ :=
    dist_geodesic_le_of_same_origin hcat hδ_rev h₂_rev ht'
  simp only [sub_sub_cancel] at hB
  calc dist (γ₁ t) (γ₂ t)
      ≤ dist (γ₁ t) (δ t) + dist (δ t) (γ₂ t) := dist_triangle _ _ _
    _ ≤ t * dist y₁ y₂ + (1 - t) * dist x₁ x₂ := add_le_add hA hB
    _ = (1 - t) * dist x₁ x₂ + t * dist y₁ y₂ := add_comm _ _

/-- Convexity of the displacement function `x ↦ d(x, g • x)` of an isometry on a CAT(0) space:
sublevel sets `{x | ∀ s ∈ F, d(x, s • x) ≤ R}` are closed and geodesically convex ([BH99, Prop. II.6.2]). -/
theorem isClosedConvex_displacement_sublevel {Γ X : Type*} [Group Γ] [MetricSpace X]
    [MulAction Γ X] (hcat : IsCAT0 X) (hiso : ∀ g : Γ, Isometry (fun x : X => g • x))
    (F : Set Γ) (R : ℝ) :
    IsClosedConvex {x : X | ∀ s ∈ F, dist x (s • x) ≤ R} := by
  refine ⟨?_, ?_⟩
  · have h_eq : {x : X | ∀ s ∈ F, dist x (s • x) ≤ R} =
        ⋂ s ∈ F, {x : X | dist x (s • x) ≤ R} := by
      ext x; simp
    rw [h_eq]
    refine isClosed_biInter fun s _ => ?_
    exact isClosed_le (continuous_id.dist (hiso s).continuous) continuous_const
  · intro x hx y hy γ hγ t ht s hs
    have hγs : IsGeodesicSegment (s • x) (s • y) (fun u => s • γ u) := by
      refine ⟨by dsimp only; rw [hγ.1], by dsimp only; rw [hγ.2.1], fun u hu v hv => ?_⟩
      dsimp only
      rw [(hiso s).dist_eq, (hiso s).dist_eq, hγ.2.2 u hu v hv]
    have hconv := dist_geodesic_convex hcat hγ hγs ht
    have hxs : dist x (s • x) ≤ R := hx s hs
    have hys : dist y (s • y) ≤ R := hy s hs
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith

/-- Telescoping squared-distance lower bound for a finite chain `P 0, ..., P K` in a CAT(0) space
whose consecutive steps are near `L` and whose two-step jumps are near `2 * L`. -/
theorem broken_geodesic_sq_lower {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {K : ℕ} (P : ℕ → X) {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 ≤ δ) (hδL : δ ≤ L)
    (h1 : ∀ j, j < K → |dist (P j) (P (j + 1)) - L| ≤ δ)
    (h2 : ∀ j, j + 1 < K → |dist (P j) (P (j + 2)) - 2 * L| ≤ δ) :
    let eps0 := 16 * (K : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ
    ∀ k, k ≤ K →
      (k : ℝ) ^ 2 * (L ^ 2 - eps0) ≤ dist (P 0) (P k) ^ 2 := by
  intro eps0
  have hLδ_nn : 0 ≤ L * δ := mul_nonneg hL.le hδ0
  have hsq_nn : 0 ≤ Real.sqrt (L * δ) := Real.sqrt_nonneg _
  have heps_nn : 0 ≤ eps0 := by positivity
  have htri : ∀ j, j ≤ K → dist (P 0) (P j) ≤ (j : ℝ) * (L + δ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ K := Nat.le_of_succ_le hj
      have hstep : dist (P j) (P (j + 1)) ≤ L + δ := by
        have := (abs_le.mp (h1 j hj)).2; linarith
      calc dist (P 0) (P (j + 1))
          ≤ dist (P 0) (P j) + dist (P j) (P (j + 1)) := dist_triangle _ _ _
        _ ≤ (j : ℝ) * (L + δ) + (L + δ) := add_le_add (ih hj') hstep
        _ = ((j + 1 : ℕ) : ℝ) * (L + δ) := by push_cast; ring
  have hdiff : ∀ j, j < K →
      ((2 * (j : ℝ) + 1) * L ^ 2 - ((j : ℝ) + 1) * eps0) ≤
        dist (P 0) (P (j + 1)) ^ 2 - dist (P 0) (P j) ^ 2 := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, dist_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      have hlo : L - δ ≤ dist (P 0) (P 1) := by
        have := (abs_le.mp (h1 0 hj)).1; linarith
      have hlo_nn : 0 ≤ L - δ := sub_nonneg.mpr hδL
      have hsq : (L - δ) ^ 2 ≤ dist (P 0) (P 1) ^ 2 := by nlinarith
      have h16 : 0 ≤ 16 * (K : ℝ) * L * Real.sqrt (L * δ) := by positivity
      have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      dsimp only [eps0]
      nlinarith
    | succ j ih =>
      have hjlt : j < K := Nat.lt_of_succ_lt hj
      have hprev := ih hjlt
      obtain ⟨m, hm⟩ := exists_midpoint_cn hcat (P j) (P (j + 2))
      have hm_Pj := hm (P (j + 1))
      have hm_P0 := hm (P 0)
      have h_step1 : dist (P j) (P (j + 1)) ≤ L + δ := by
        have := (abs_le.mp (h1 j hjlt)).2; linarith
      have h_step2 : dist (P (j + 1)) (P (j + 2)) ≤ L + δ := by
        have := (abs_le.mp (h1 (j + 1) hj)).2; linarith
      have h_jump_lo : 2 * L - δ ≤ dist (P j) (P (j + 2)) := by
        have := (abs_le.mp (h2 j hj)).1; linarith
      have h_jump_nn : 0 ≤ 2 * L - δ := by linarith
      have hmp_sq : dist m (P (j + 1)) ^ 2 ≤ 4 * (L * δ) := by
        have ha : dist (P j) (P (j + 1)) ^ 2 ≤ (L + δ) ^ 2 := by
          nlinarith [dist_nonneg (x := P j) (y := P (j + 1))]
        have hb : dist (P (j + 2)) (P (j + 1)) ^ 2 ≤ (L + δ) ^ 2 := by
          rw [dist_comm]; nlinarith [dist_nonneg (x := P (j + 1)) (y := P (j + 2))]
        have hc : (2 * L - δ) ^ 2 ≤ dist (P j) (P (j + 2)) ^ 2 := by nlinarith
        nlinarith
      have hmp : dist m (P (j + 1)) ≤ 2 * Real.sqrt (L * δ) := by
        have hsq : dist m (P (j + 1)) ^ 2 ≤ (2 * Real.sqrt (L * δ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hLδ_nn]; linarith
        nlinarith [dist_nonneg (x := m) (y := P (j + 1)), hsq_nn]
      have htri_m : dist (P 0) (P (j + 1)) - dist m (P (j + 1)) ≤ dist (P 0) m := by
        have := dist_triangle (P 0) m (P (j + 1)); linarith
      have ha_ub : dist (P 0) (P (j + 1)) ≤ (K : ℝ) * (2 * L) := by
        have h1' := htri (j + 1) (Nat.le_of_lt hj)
        have hjk : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_lt hj)
        nlinarith
      have hsq_m : dist (P 0) (P (j + 1)) ^ 2 - 8 * (K : ℝ) * L * Real.sqrt (L * δ) ≤
          dist m (P 0) ^ 2 := by
        rw [dist_comm m (P 0)]
        have ha_nn : 0 ≤ dist (P 0) (P (j + 1)) := dist_nonneg
        have hb_nn : 0 ≤ dist m (P (j + 1)) := dist_nonneg
        have h2ab : 2 * dist (P 0) (P (j + 1)) * dist m (P (j + 1)) ≤
            8 * (K : ℝ) * L * Real.sqrt (L * δ) := by
          have h1' : dist (P 0) (P (j + 1)) * dist m (P (j + 1)) ≤
              ((K : ℝ) * (2 * L)) * (2 * Real.sqrt (L * δ)) :=
            mul_le_mul ha_ub hmp hb_nn (by positivity)
          linarith
        by_cases hsign : dist (P 0) (P (j + 1)) ≤ dist m (P (j + 1))
        · have hsq_le : dist (P 0) (P (j + 1)) ^ 2 ≤
              dist (P 0) (P (j + 1)) * dist m (P (j + 1)) := by nlinarith
          nlinarith [sq_nonneg (dist (P 0) m)]
        · push Not at hsign
          have hdiff_nn : 0 ≤ dist (P 0) (P (j + 1)) - dist m (P (j + 1)) := by linarith
          have hsq' : (dist (P 0) (P (j + 1)) - dist m (P (j + 1))) ^ 2 ≤ dist (P 0) m ^ 2 := by
            have h1 := mul_le_mul htri_m htri_m hdiff_nn dist_nonneg
            simpa only [sq] using h1
          have hexp : (dist (P 0) (P (j + 1)) - dist m (P (j + 1))) ^ 2 =
              dist (P 0) (P (j + 1)) ^ 2 - 2 * dist (P 0) (P (j + 1)) * dist m (P (j + 1)) +
              dist m (P (j + 1)) ^ 2 := by ring
          have hsq_nn2 : 0 ≤ dist m (P (j + 1)) ^ 2 := sq_nonneg _
          linarith
      have hcn_step : 2 * dist (P 0) (P (j + 1)) ^ 2 - 16 * (K : ℝ) * L * Real.sqrt (L * δ) +
          (2 * L - δ) ^ 2 / 2 ≤ dist (P 0) (P j) ^ 2 + dist (P 0) (P (j + 2)) ^ 2 := by
        have hc : (2 * L - δ) ^ 2 ≤ dist (P j) (P (j + 2)) ^ 2 := by
          have := mul_le_mul h_jump_lo h_jump_lo h_jump_nn dist_nonneg
          simpa only [sq] using this
        rw [dist_comm (P j) (P 0), dist_comm (P (j + 2)) (P 0)] at hm_P0
        linarith
      have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      have hstep_lb : 2 * L ^ 2 - eps0 ≤
          (dist (P 0) (P (j + 2)) ^ 2 - dist (P 0) (P (j + 1)) ^ 2) -
          (dist (P 0) (P (j + 1)) ^ 2 - dist (P 0) (P j) ^ 2) := by
        dsimp only [eps0]
        have hsq_exp : (2 * L - δ) ^ 2 = 4 * L ^ 2 - 4 * L * δ + δ ^ 2 := by ring
        linarith
      push_cast
      linarith
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hd := hdiff k hk
    have hsum : ((k + 1 : ℕ) : ℝ) ^ 2 * (L ^ 2 - eps0) =
        (k : ℝ) ^ 2 * (L ^ 2 - eps0) + ((2 * (k : ℝ) + 1) * L ^ 2 - (2 * (k : ℝ) + 1) * eps0) := by
      push_cast; ring
    have hk_ge : (0 : ℝ) ≤ (k : ℝ) * eps0 := mul_nonneg (Nat.cast_nonneg k) heps_nn
    linarith

/-- Corollary of `broken_geodesic_sq_lower` for a single isometry `u`: if `d(p, u p) = L > 0`
and `d(p, u² p) ≥ 2 L - δ` with `δ` sufficiently small relative to `L` and `K`, then `u^k ≠ 1`
for every `1 ≤ k ≤ K`. -/
theorem pow_ne_one_of_near_geodesic {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    (hcat : IsCAT0 X) (hiso : ∀ g : Γ, Isometry (fun x : X => g • x))
    {K : ℕ} {u : Γ} {p : X} {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 ≤ δ) (hδL : δ ≤ L)
    (h1 : dist p (u • p) = L)
    (h2 : 2 * L - δ ≤ dist p ((u ^ 2) • p))
    (heps : 16 * (K : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ < L ^ 2) :
    ∀ k : ℕ, 1 ≤ k → k ≤ K → u ^ k ≠ 1 := by
  intro k hk1 hkK hpow
  let P : ℕ → X := fun j => (u ^ j) • p
  have h1' : ∀ j, j < K → |dist (P j) (P (j + 1)) - L| ≤ δ := by
    intro j _
    have hd : dist (P j) (P (j + 1)) = L := by
      dsimp only [P]
      rw [pow_succ, mul_smul, (hiso (u ^ j)).dist_eq, h1]
    rw [hd, sub_self, abs_zero]
    exact hδ0
  have h2' : ∀ j, j + 1 < K → |dist (P j) (P (j + 2)) - 2 * L| ≤ δ := by
    intro j _
    have hd : dist (P j) (P (j + 2)) = dist p ((u ^ 2) • p) := by
      dsimp only [P]
      rw [pow_add, mul_smul, (hiso (u ^ j)).dist_eq]
    rw [hd]
    have hub : dist p ((u ^ 2) • p) ≤ 2 * L := by
      calc dist p ((u ^ 2) • p)
          ≤ dist p (u • p) + dist (u • p) ((u ^ 2) • p) := dist_triangle _ _ _
        _ = L + L := by
            rw [h1, sq, mul_smul, (hiso u).dist_eq, h1]
        _ = 2 * L := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlb := broken_geodesic_sq_lower hcat P hL hδ0 hδL h1' h2' k hkK
  have hPk : P k = P 0 := by
    dsimp only [P]
    rw [hpow, pow_zero]
  rw [hPk, dist_self, zero_pow (by norm_num)] at hlb
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    positivity
  have hpos : 0 < (k : ℝ) ^ 2 * (L ^ 2 - (16 * (K : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ)) :=
    mul_pos hkpos (sub_pos.mpr heps)
  linarith

/-- Bruhat–Tits circumcenter theorem (`[BH99, Prop. II.2.7]`): every nonempty bounded closed
convex subset `W` of a complete CAT(0) space `X` has a unique circumcenter `c ∈ W` minimizing
`x ↦ ⨆ y : W, dist x y.1` over `W`. -/
theorem exists_unique_circumcenter {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcat : IsCAT0 X) (W : Set X) (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hW_bdd : Bornology.IsBounded W) :
    ∃! c : X, c ∈ W ∧
      ∀ x ∈ W, (⨆ y : W, dist c y.1) ≤ (⨆ y : W, dist x y.1) := by
  have : Nonempty W := hW_ne.to_subtype
  obtain ⟨w₀, hw₀⟩ := hW_ne
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall w₀).mp hW_bdd
  have hdist_le : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ 2 * max M 0 := by
    intro x hx y hy
    have hx' : dist x w₀ ≤ max M 0 := le_trans (Metric.mem_closedBall.mp (hM hx)) (le_max_left _ _)
    have hy' : dist y w₀ ≤ max M 0 := le_trans (Metric.mem_closedBall.mp (hM hy)) (le_max_left _ _)
    rw [dist_comm] at hy'
    linarith [dist_triangle x w₀ y]
  let rad : X → ℝ := fun x => ⨆ y : W, dist x y.1
  have hrad_bdd : ∀ x ∈ W, BddAbove (Set.range fun y : W => dist x y.1) := fun x hx =>
    ⟨2 * max M 0, by rintro _ ⟨y, rfl⟩; exact hdist_le x hx y.1 y.2⟩
  have hrad_nn : ∀ x ∈ W, 0 ≤ rad x := fun x hx =>
    le_trans dist_nonneg (le_ciSup (hrad_bdd x hx) ⟨w₀, hw₀⟩)
  have hdist_le_rad : ∀ x ∈ W, ∀ y : W, dist x y.1 ≤ rad x := fun x hx y =>
    le_ciSup (hrad_bdd x hx) y
  let R : ℝ := ⨅ x : W, rad x.1
  have hR_bdd : BddBelow (Set.range fun x : W => rad x.1) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hrad_nn x.1 x.2⟩
  have hR_le : ∀ x ∈ W, R ≤ rad x := fun x hx => ciInf_le hR_bdd ⟨x, hx⟩
  have hR_nn : 0 ≤ R := le_ciInf fun x => hrad_nn x.1 x.2
  -- Key CN inequality for two points `a, b ∈ W`: `dist a b ^ 2 ≤ 2 (rad a ^ 2 + rad b ^ 2) - 4 R ^ 2`
  have hcn_rad : ∀ a ∈ W, ∀ b ∈ W, dist a b ^ 2 ≤ 2 * (rad a ^ 2 + rad b ^ 2) - 4 * R ^ 2 := by
    intro a ha b hb
    obtain ⟨γ, hγ⟩ := hcat.1 a b
    let m : X := γ (1 / 2)
    have hmW : m ∈ W := hW_conv.2 a ha b hb γ hγ (1 / 2) (by norm_num)
    have hm_le : ∀ y : W, dist m y.1 ^ 2 ≤ (rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4 := by
      intro y
      obtain ⟨η, hη⟩ := hcat.1 a y.1
      have h := hcat.2 a b y.1 γ η hγ hη (1 / 2) (by norm_num) 1 (by norm_num)
      rw [hη.2.1] at h
      have ha' : dist a y.1 ^ 2 ≤ rad a ^ 2 := by
        nlinarith [hdist_le_rad a ha y, dist_nonneg (x := a) (y := y.1)]
      have hb' : dist b y.1 ^ 2 ≤ rad b ^ 2 := by
        nlinarith [hdist_le_rad b hb y, dist_nonneg (x := b) (y := y.1)]
      linarith
    have hRHS_nn : 0 ≤ (rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4 :=
      le_trans (sq_nonneg (dist m w₀)) (hm_le ⟨w₀, hw₀⟩)
    have hrad_m : rad m ≤ Real.sqrt ((rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4) := by
      refine ciSup_le fun y => ?_
      have h1 : dist m y.1 ^ 2 ≤ Real.sqrt ((rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4) ^ 2 := by
        rw [Real.sq_sqrt hRHS_nn]; exact hm_le y
      nlinarith [dist_nonneg (x := m) (y := y.1), Real.sqrt_nonneg ((rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4)]
    have hRm : R ^ 2 ≤ (rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4 := by
      have h1 : R ≤ Real.sqrt ((rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4) :=
        le_trans (hR_le m hmW) hrad_m
      have h2 : R ^ 2 ≤ Real.sqrt ((rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4) ^ 2 := by
        nlinarith [Real.sqrt_nonneg ((rad a ^ 2 + rad b ^ 2) / 2 - dist a b ^ 2 / 4)]
      rwa [Real.sq_sqrt hRHS_nn] at h2
    linarith
  -- Choose a minimizing sequence `x n ∈ W` with `rad (x n) < R + 1 / (n + 1)`
  have hex : ∀ n : ℕ, ∃ x : W, rad x.1 < R + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : R < R + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact exists_lt_of_ciInf_lt hlt
  choose x hx using hex
  -- Show `(x n).1` is Cauchy
  have hcauchy : CauchySeq (fun n => (x n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 * R + 4) / ε ^ 2)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm1 : 1 / ((m : ℝ) + 1) < ε ^ 2 / (8 * R + 4) := by
      have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < 8 * R + 4 := by linarith
      have hm_gt : (8 * R + 4) / ε ^ 2 < (m : ℝ) + 1 := by
        have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [div_lt_div_iff₀ hpos1 hpos2]
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hm_gt
      linarith
    have hn1 : 1 / ((n : ℝ) + 1) < ε ^ 2 / (8 * R + 4) := by
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < 8 * R + 4 := by linarith
      have hn_gt : (8 * R + 4) / ε ^ 2 < (n : ℝ) + 1 := by
        have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [div_lt_div_iff₀ hpos1 hpos2]
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_gt
      linarith
    have hm_le1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hn_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrm_sq : rad (x m).1 ^ 2 - R ^ 2 < (2 * R + 1) * (1 / ((m : ℝ) + 1)) := by
      have h1 := hx m
      have h2 := hrad_nn (x m).1 (x m).2
      have h3 : (1 / ((m : ℝ) + 1)) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
        nlinarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]
      nlinarith
    have hrn_sq : rad (x n).1 ^ 2 - R ^ 2 < (2 * R + 1) * (1 / ((n : ℝ) + 1)) := by
      have h1 := hx n
      have h2 := hrad_nn (x n).1 (x n).2
      have h3 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
        nlinarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
      nlinarith
    have hcn := hcn_rad (x m).1 (x m).2 (x n).1 (x n).2
    have hdist_sq : dist (x m).1 (x n).1 ^ 2 < ε ^ 2 := by
      have hpos2 : (0 : ℝ) < 8 * R + 4 := by linarith
      have hsum : (2 * R + 1) * (1 / ((m : ℝ) + 1)) + (2 * R + 1) * (1 / ((n : ℝ) + 1)) <
          (4 * R + 2) * (ε ^ 2 / (8 * R + 4)) := by
        nlinarith
      have heq : 2 * ((4 * R + 2) * (ε ^ 2 / (8 * R + 4))) = ε ^ 2 := by
        field_simp [hpos2.ne']; ring
      linarith
    nlinarith [dist_nonneg (x := (x m).1) (y := (x n).1)]
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcW : c ∈ W := hW_conv.1.mem_of_tendsto hc_lim (Filter.Eventually.of_forall fun n => (x n).2)
  have hrad_c : rad c ≤ R := by
    refine ciSup_le fun y => ?_
    have hlim_y : Filter.Tendsto (fun n => dist (x n).1 y.1) Filter.atTop (nhds (dist c y.1)) :=
      hc_lim.dist tendsto_const_nhds
    have hlim_rhs : Filter.Tendsto (fun n : ℕ => R + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds R) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto hlim_y hlim_rhs (Filter.Eventually.of_forall fun n =>
      le_trans (hdist_le_rad (x n).1 (x n).2 y) (hx n).le)
  refine ⟨c, ⟨hcW, fun z hz => le_trans hrad_c (hR_le z hz)⟩, fun c' ⟨hc'W, hc'min⟩ => ?_⟩
  have hrad_c' : rad c' ≤ R := le_trans (hc'min c hcW) hrad_c
  have hcn := hcn_rad c' hc'W c hcW
  have hsq0 : dist c' c ^ 2 ≤ 0 := by nlinarith [hrad_nn c' hc'W, hrad_nn c hcW]
  have hd0 : dist c' c = 0 := by nlinarith [sq_nonneg (dist c' c), dist_nonneg (x := c') (y := c)]
  exact dist_eq_zero.mp hd0

/-- Every group acting by isometries preserving a nonempty bounded closed convex subset `W`
of a complete CAT(0) space fixes a point `c ∈ W` (its unique circumcenter). -/
theorem exists_fixed_point_of_isBounded_isClosedConvex {H X : Type*} [Group H] [MetricSpace X]
    [CompleteSpace X] [MulAction H X] (hcat : IsCAT0 X)
    (hiso : ∀ h : H, Isometry (fun x : X => h • x))
    (W : Set X) (hW_conv : IsClosedConvex W) (hW_ne : W.Nonempty)
    (hW_bdd : Bornology.IsBounded W)
    (hHW : ∀ (h : H) (x : X), x ∈ W → h • x ∈ W) :
    ∃ c ∈ W, ∀ h : H, h • c = c := by
  obtain ⟨c, ⟨hcW, hcmin⟩, hcuniq⟩ := exists_unique_circumcenter hcat W hW_conv hW_ne hW_bdd
  refine ⟨c, hcW, fun h => hcuniq (h • c) ⟨hHW h c hcW, fun x hx => ?_⟩⟩
  have hrad_eq : (⨆ y : W, dist (h • c) y.1) = (⨆ y : W, dist c y.1) := by
    let e : W ≃ W :=
      { toFun := fun y => ⟨h • y.1, hHW h y.1 y.2⟩
        invFun := fun y => ⟨h⁻¹ • y.1, hHW h⁻¹ y.1 y.2⟩
        left_inv := fun y => Subtype.ext (inv_smul_smul h y.1)
        right_inv := fun y => Subtype.ext (smul_inv_smul h y.1) }
    rw [← Equiv.iSup_comp e]
    congr 1
    ext y
    exact (hiso h).dist_eq c y.1
  rw [hrad_eq]
  exact hcmin x hx

/-- Arzelà–Ascoli diagonal extraction for a sequence of `1`-Lipschitz curves in a proper
metric space `X` whose values at `0` remain bounded: extracts a strictly increasing subsequence
along which the curves converge pointwise on `ℝ` and locally uniformly on every `[-R, R]`. -/
theorem extract_1lip_limit {X : Type*} [MetricSpace X] [ProperSpace X]
    (o : X) (F : ℕ → ℝ → X)
    (h_lip : ∀ (n : ℕ) (s₁ s₂ : ℝ), dist (F n s₁) (F n s₂) ≤ |s₁ - s₂|)
    (D : ℝ) (h_bdd : ∀ n : ℕ, dist (F n 0) o ≤ D) :
    ∃ (ψ : ℕ → ℕ) (σ : ℝ → X),
      StrictMono ψ ∧
      (∀ s : ℝ, Filter.Tendsto (fun n : ℕ => F (ψ n) s) Filter.atTop (nhds (σ s))) ∧
      (∀ (R ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (-R) R,
        dist (F (ψ n) s) (σ s) < ε) := by
  classical
  let B_pi : Set (ℚ → X) := Set.univ.pi (fun q : ℚ => Metric.closedBall o (|(q : ℝ)| + D))
  have hB_comp : IsCompact B_pi :=
    isCompact_univ_pi (fun q => isCompact_closedBall o (|(q : ℝ)| + D))
  let x_seq : ℕ → (ℚ → X) := fun n q => F n (q : ℝ)
  have hx_mem : ∀ n : ℕ, x_seq n ∈ B_pi := by
    intro n q _
    rw [Metric.mem_closedBall]
    calc dist (F n (q : ℝ)) o
        ≤ dist (F n (q : ℝ)) (F n 0) + dist (F n 0) o := dist_triangle _ _ _
      _ ≤ |(q : ℝ) - 0| + D := add_le_add (h_lip n (q : ℝ) 0) (h_bdd n)
      _ = |(q : ℝ)| + D := by rw [sub_zero]
  obtain ⟨σ_Q, _, ψ, hψ_mono, hψ_tendsto⟩ := hB_comp.tendsto_subseq hx_mem
  have hQ_lim : ∀ q : ℚ,
      Filter.Tendsto (fun n : ℕ => F (ψ n) (q : ℝ)) Filter.atTop (nhds (σ_Q q)) :=
    tendsto_pi_nhds.mp hψ_tendsto
  have hF_cauchy : ∀ s : ℝ, CauchySeq (fun n : ℕ => F (ψ n) s) := by
    intro s
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (by linarith : s - ε / 3 < s + ε / 3)
    have hqs : |s - (q : ℝ)| < ε / 3 := by
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hQ_lim q).cauchySeq (ε / 3) hε3
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 : dist (F (ψ m) s) (F (ψ m) (q : ℝ)) ≤ |s - (q : ℝ)| := h_lip (ψ m) s (q : ℝ)
    have h2 : dist (F (ψ m) (q : ℝ)) (F (ψ n) (q : ℝ)) < ε / 3 := hN m hm n hn
    have h3 : dist (F (ψ n) (q : ℝ)) (F (ψ n) s) ≤ |s - (q : ℝ)| := by
      rw [abs_sub_comm]
      exact h_lip (ψ n) (q : ℝ) s
    have ht1 := dist_triangle (F (ψ m) s) (F (ψ m) (q : ℝ)) (F (ψ n) s)
    have ht2 := dist_triangle (F (ψ m) (q : ℝ)) (F (ψ n) (q : ℝ)) (F (ψ n) s)
    linarith
  have hF_lim_ex : ∀ s : ℝ,
      ∃ y : X, Filter.Tendsto (fun n : ℕ => F (ψ n) s) Filter.atTop (nhds y) :=
    fun s => cauchySeq_tendsto_of_complete (hF_cauchy s)
  let σ : ℝ → X := fun s => Classical.choose (hF_lim_ex s)
  have hσ_lim : ∀ s : ℝ, Filter.Tendsto (fun n : ℕ => F (ψ n) s) Filter.atTop (nhds (σ s)) :=
    fun s => Classical.choose_spec (hF_lim_ex s)
  have hσ_lip : ∀ s₁ s₂ : ℝ, dist (σ s₁) (σ s₂) ≤ |s₁ - s₂| := by
    intro s₁ s₂
    have hd : Filter.Tendsto (fun n : ℕ => dist (F (ψ n) s₁) (F (ψ n) s₂)) Filter.atTop
        (nhds (dist (σ s₁) (σ s₂))) := (hσ_lim s₁).dist (hσ_lim s₂)
    exact isClosed_Iic.mem_of_tendsto hd
      (Filter.Eventually.of_forall fun n => h_lip (ψ n) s₁ s₂)
  refine ⟨ψ, σ, hψ_mono, hσ_lim, fun R ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨pts, hpts_cov⟩ := (isCompact_Icc : IsCompact (Set.Icc (-R) R)).elim_finite_subcover
    (fun x : ℝ => Metric.ball x (ε / 3)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε3⟩)
  have hN_pt : ∀ x : ℝ, ∃ N : ℕ, ∀ n ≥ N, dist (F (ψ n) x) (σ x) < ε / 3 :=
    fun x => Metric.tendsto_atTop.mp (hσ_lim x) (ε / 3) hε3
  choose N_fn hN_fn using hN_pt
  refine ⟨pts.sup N_fn, fun n hn s hs => ?_⟩
  rcases Set.mem_iUnion₂.mp (hpts_cov hs) with ⟨x, hx_mem, hsx⟩
  rw [Metric.mem_ball, Real.dist_eq] at hsx
  have hnx : N_fn x ≤ n := le_trans (Finset.le_sup (f := N_fn) hx_mem) hn
  have h1 : dist (F (ψ n) s) (F (ψ n) x) ≤ |s - x| := h_lip (ψ n) s x
  have h2 : dist (F (ψ n) x) (σ x) < ε / 3 := hN_fn x n hnx
  have h3 : dist (σ x) (σ s) ≤ |s - x| := by
    rw [abs_sub_comm]
    exact hσ_lip x s
  have ht1 := dist_triangle (F (ψ n) s) (F (ψ n) x) (σ s)
  have ht2 := dist_triangle (F (ψ n) x) (σ x) (σ s)
  linarith

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
  · rw [max_eq_right ha, max_eq_left hb]
    have h1 : 0 ≤ a - b := by linarith
    rw [abs_of_nonneg h1]
    constructor <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]
    have h1 : a - b ≤ 0 := by linarith
    rw [abs_of_nonpos h1]
    constructor <;> linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

private def mkNNReal (x : ℝ) (hx : 0 ≤ x) : NNReal := ⟨x, hx⟩

private lemma isom_ray_dist {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    {o : X} (r₀ : GeodesicRay o) {g : Γ} (hg : Isometry (fun x : X => g • x))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (g • r₀ (mkNNReal a ha)) (g • r₀ (mkNNReal b hb)) = |a - b| := by
  calc dist (g • r₀ (mkNNReal a ha)) (g • r₀ (mkNNReal b hb))
      = dist (r₀ (mkNNReal a ha)) (r₀ (mkNNReal b hb)) := hg.dist_eq _ _
    _ = |((mkNNReal a ha : NNReal) : ℝ) - ((mkNNReal b hb : NNReal) : ℝ)| := r₀.dist_eq _ _
    _ = |a - b| := rfl

/-- Direct Lean proof of Parallel-Set Stabilization (`[STA26, Lem. 3.9]` parts (1)–(3)):
given a geometric action `Γ ↷ X` on a nonempty proper CAT(0) space and a finitely generated
subgroup `H ≤ Γ` fixing a geodesic ray `r₀ : GeodesicRay o`, there exist `γ : Γ`,
a sequence `g : ℕ → Γ`, `t : ℕ → ℝ` with `t n → ∞`, and a geodesic line `σ : ℝ → X`
such that `g n * h * (g n)⁻¹ = γ * h * γ⁻¹` for all `h ∈ H` and `n`, and
`s ↦ g n • r₀ (t n + s)` converges locally uniformly on `ℝ` to `σ` (with `γ H γ⁻¹`
fixing both ends of `σ`). -/
theorem parallel_set_stabilization {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] {o : X} (hact : IsGeometricAction Γ X)
    (H : Subgroup Γ) (hfg : Group.FG H) (r₀ : GeodesicRay o)
    (hfix : ∀ h : H, BoundaryFixes h.1 r₀) :
    ∃ (γ : Γ) (g : ℕ → Γ) (t : ℕ → ℝ) (σ : ℝ → X),
      (∀ n : ℕ, 0 ≤ t n) ∧
      Filter.Tendsto t Filter.atTop Filter.atTop ∧
      (∀ (n : ℕ) (h : H), g n * h.1 * (g n)⁻¹ = γ * h.1 * γ⁻¹) ∧
      IsGeodesicLine σ ∧
      (∀ (R ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (-R) R,
        0 ≤ t n + s ∧
        ∀ (hnn : 0 ≤ t n + s), dist (g n • r₀ ⟨t n + s, hnn⟩) (σ s) < ε) := by
  classical
  rcases hact with ⟨_hcat, hiso, hprop, ⟨K, hK_comp, hK_cov⟩⟩
  obtain ⟨D, _hD_pos, hK_sub⟩ := hK_comp.isBounded.subset_closedBall_lt 0 o
  choose g_cov k_cov hk_cov using fun n : ℕ => hK_cov (r₀ (n : NNReal))
  let g₀ : ℕ → Γ := fun n => (g_cov n)⁻¹
  have hg₀_mem : ∀ n : ℕ, g₀ n • r₀ (n : NNReal) ∈ K := by
    intro n
    dsimp [g₀]
    rw [← (hk_cov n).2, inv_smul_smul]
    exact (hk_cov n).1
  have hg₀_dist : ∀ n : ℕ, dist (g₀ n • r₀ (n : NNReal)) o ≤ D :=
    fun n => Metric.mem_closedBall.mp (hK_sub (hg₀_mem n))
  obtain ⟨S, hS_cl, hS_fin⟩ := (Subgroup.fg_iff H).mp hfg
  have hSH : S ⊆ (H : Set Γ) := by
    rw [← hS_cl]
    exact Subgroup.subset_closure
  have : Finite S := hS_fin.to_subtype
  choose C_fn hC_fn using fun s : S => hfix ⟨s.1, hSH s.2⟩
  let R_fn : S → ℝ := fun s => max 0 (2 * D + C_fn s)
  let B_fn : S → Set X := fun s => Metric.closedBall o (R_fn s)
  let T_fn : S → Set Γ :=
    fun s => {g : Γ | ((fun x : X => g • x) '' (B_fn s) ∩ (B_fn s)).Nonempty}
  have : ∀ s : S, Finite (T_fn s) :=
    fun s => (hprop (B_fn s) (isCompact_closedBall o (R_fn s))).to_subtype
  have hw_mem : ∀ (n : ℕ) (s : S), g₀ n * s.1 * (g₀ n)⁻¹ ∈ T_fn s := by
    intro n s
    let w : Γ := g₀ n * s.1 * (g₀ n)⁻¹
    let p_n : X := g₀ n • r₀ (n : NNReal)
    have ho_B : o ∈ B_fn s := by
      rw [Metric.mem_closedBall, dist_self]
      exact le_max_left 0 _
    have hd1 : dist o p_n ≤ D := by
      rw [dist_comm]
      exact hg₀_dist n
    have hd2 : dist p_n ((g₀ n * s.1) • r₀ (n : NNReal)) ≤ C_fn s := by
      rw [mul_smul, (hiso (g₀ n)).dist_eq]
      exact hC_fn s (n : NNReal)
    have hd3 : dist ((g₀ n * s.1) • r₀ (n : NNReal)) (w • o) ≤ D := by
      dsimp [w]
      rw [mul_smul (g₀ n * s.1) (g₀ n)⁻¹ o, (hiso (g₀ n * s.1)).dist_eq,
          ← (hiso (g₀ n)).dist_eq, smul_inv_smul]
      exact hg₀_dist n
    have hwo_B : w • o ∈ B_fn s := by
      rw [Metric.mem_closedBall, dist_comm]
      have htri : dist o (w • o) ≤ 2 * D + C_fn s := by
        have ht1 := dist_triangle o p_n (w • o)
        have ht2 := dist_triangle p_n ((g₀ n * s.1) • r₀ (n : NNReal)) (w • o)
        linarith
      exact le_trans htri (le_max_right 0 _)
    exact ⟨w • o, ⟨o, ho_B, rfl⟩, hwo_B⟩
  let Φ : ℕ → ∀ s : S, T_fn s := fun n s => ⟨g₀ n * s.1 * (g₀ n)⁻¹, hw_mem n s⟩
  obtain ⟨y₀, hy₀⟩ := Finite.exists_infinite_fiber Φ
  have hfreq : ∃ᶠ n in Filter.atTop, Φ n = y₀ :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hy₀)
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
  let g₁ : ℕ → Γ := fun n => g₀ (φ n)
  let γ : Γ := g₁ 0
  have hg₁_conj : ∀ (n : ℕ) (h : H), g₁ n * h.1 * (g₁ n)⁻¹ = γ * h.1 * γ⁻¹ := by
    intro n h
    let E_n : Subgroup Γ :=
      { carrier := {x : Γ | g₁ n * x * (g₁ n)⁻¹ = γ * x * γ⁻¹}
        one_mem' := by simp
        mul_mem' := fun {a b} (ha : g₁ n * a * (g₁ n)⁻¹ = γ * a * γ⁻¹)
            (hb : g₁ n * b * (g₁ n)⁻¹ = γ * b * γ⁻¹) => by
          calc g₁ n * (a * b) * (g₁ n)⁻¹
              = (g₁ n * a * (g₁ n)⁻¹) * (g₁ n * b * (g₁ n)⁻¹) := by group
            _ = (γ * a * γ⁻¹) * (γ * b * γ⁻¹) := by rw [ha, hb]
            _ = γ * (a * b) * γ⁻¹ := by group
        inv_mem' := fun {a} (ha : g₁ n * a * (g₁ n)⁻¹ = γ * a * γ⁻¹) => by
          calc g₁ n * a⁻¹ * (g₁ n)⁻¹
              = (g₁ n * a * (g₁ n)⁻¹)⁻¹ := by group
            _ = (γ * a * γ⁻¹)⁻¹ := by rw [ha]
            _ = γ * a⁻¹ * γ⁻¹ := by group }
    have hSE : S ⊆ (E_n : Set Γ) := by
      intro s hs
      have h1 : Φ (φ n) = Φ (φ 0) := by rw [hφ_eq n, hφ_eq 0]
      have h2 := congr_arg (fun f : ∀ u : S, T_fn u => (f ⟨s, hs⟩).1) h1
      exact h2
    have hHE : H ≤ E_n := by
      rw [← hS_cl]
      exact (Subgroup.closure_le E_n).mpr hSE
    exact hHE h.2
  let t₁ : ℕ → ℝ := fun n => (φ n : ℝ)
  let F₁ : ℕ → ℝ → X :=
    fun n s => g₁ n • r₀ (mkNNReal (max 0 (t₁ n + s)) (le_max_left 0 _))
  have hF₁_lip : ∀ (n : ℕ) (s₁ s₂ : ℝ), dist (F₁ n s₁) (F₁ n s₂) ≤ |s₁ - s₂| := by
    intro n s₁ s₂
    have hdist : dist (F₁ n s₁) (F₁ n s₂) = |max 0 (t₁ n + s₁) - max 0 (t₁ n + s₂)| :=
      isom_ray_dist r₀ (hiso (g₁ n)) (max 0 (t₁ n + s₁)) (max 0 (t₁ n + s₂))
        (le_max_left 0 _) (le_max_left 0 _)
    rw [hdist]
    calc |max 0 (t₁ n + s₁) - max 0 (t₁ n + s₂)|
        ≤ |(t₁ n + s₁) - (t₁ n + s₂)| := abs_max_zero_sub_le _ _
      _ = |s₁ - s₂| := by
        have hsub : (t₁ n + s₁) - (t₁ n + s₂) = s₁ - s₂ := by ring
        rw [hsub]
  have hF₁_bdd : ∀ n : ℕ, dist (F₁ n 0) o ≤ D := by
    intro n
    have heq : mkNNReal (max 0 (t₁ n + 0)) (le_max_left 0 _) = (φ n : NNReal) := by
      ext
      change max 0 ((φ n : ℝ) + 0) = ((φ n : NNReal) : ℝ)
      rw [add_zero, max_eq_right (Nat.cast_nonneg (φ n)), NNReal.coe_natCast]
    have hpt : F₁ n 0 = g₀ (φ n) • r₀ (φ n : NNReal) :=
      congr_arg (fun u : NNReal => g₀ (φ n) • r₀ u) heq
    rw [hpt]
    exact hg₀_dist (φ n)
  obtain ⟨ψ, σ, hψ_mono, hσ_lim, hσ_unif⟩ :=
    extract_1lip_limit o F₁ hF₁_lip D hF₁_bdd
  let g : ℕ → Γ := fun n => g₁ (ψ n)
  let t : ℕ → ℝ := fun n => t₁ (ψ n)
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := fun n => Nat.cast_nonneg (φ (ψ n))
  have ht_top : Filter.Tendsto t Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hσ_line : IsGeodesicLine σ := by
    intro s₁ s₂
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht_top (max (-s₁) (-s₂)))
    have hev : (fun n : ℕ => dist (F₁ (ψ n) s₁) (F₁ (ψ n) s₂)) =ᶠ[Filter.atTop]
        fun _ : ℕ => |s₁ - s₂| := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have htn : max (-s₁) (-s₂) ≤ t n := hN n hn
      have h1 : 0 ≤ t n + s₁ := by linarith [le_max_left (-s₁) (-s₂)]
      have h2 : 0 ≤ t n + s₂ := by linarith [le_max_right (-s₁) (-s₂)]
      have hdist : dist (F₁ (ψ n) s₁) (F₁ (ψ n) s₂) = |max 0 (t n + s₁) - max 0 (t n + s₂)| :=
        isom_ray_dist r₀ (hiso (g₁ (ψ n))) (max 0 (t n + s₁)) (max 0 (t n + s₂))
          (le_max_left 0 _) (le_max_left 0 _)
      rw [hdist, max_eq_right h1, max_eq_right h2]
      have hsub : (t n + s₁) - (t n + s₂) = s₁ - s₂ := by ring
      rw [hsub]
    have hd : Filter.Tendsto (fun n : ℕ => dist (F₁ (ψ n) s₁) (F₁ (ψ n) s₂)) Filter.atTop
        (nhds (dist (σ s₁) (σ s₂))) := (hσ_lim s₁).dist (hσ_lim s₂)
    exact tendsto_nhds_unique (hd.congr' hev) tendsto_const_nhds
  refine ⟨γ, g, t, σ, ht_nonneg, ht_top, fun n h => hg₁_conj (ψ n) h, hσ_line, ?_⟩
  intro R ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht_top R)
  obtain ⟨N₂, hN₂⟩ := hσ_unif R ε hε
  refine ⟨max N₁ N₂, fun n hn s hs => ?_⟩
  have htR : R ≤ t n := hN₁ n (le_trans (le_max_left _ _) hn)
  have hnn₀ : 0 ≤ t n + s := by linarith [hs.1]
  refine ⟨hnn₀, fun hnn => ?_⟩
  have heq : (⟨t n + s, hnn⟩ : NNReal) = mkNNReal (max 0 (t n + s)) (le_max_left 0 _) := by
    ext
    exact (max_eq_right hnn).symm
  have hpt : g n • r₀ ⟨t n + s, hnn⟩ = F₁ (ψ n) s :=
    congr_arg (fun u : NNReal => g n • r₀ u) heq
  rw [hpt]
  exact hN₂ n (le_trans (le_max_right _ _) hn) s hs

end SubgroupsCAT0Tits
