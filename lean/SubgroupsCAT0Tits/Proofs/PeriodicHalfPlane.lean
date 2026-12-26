-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Proofs.CAT0Basics
public import SubgroupsCAT0Tits.Proofs.VisualBoundary
public import SubgroupsCAT0Tits.Proofs.Busemann

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Section 2.2: Half-Planes with One Period, Separation, Finiteness, and No Accumulation

Proves all results of Section 2.2 together with Corollary `cor:rt_finite` and Lemma
`lem:rt_no_accum` for flat rank `≤ 2` CAT(0) spaces:
- `exists_uniform_parallel_flat_bound`: uniform bound `Λ > 0` on the distance between parallel
  2-flats in a cocompact CAT(0) space of flat rank `≤ 2`;
- `lemma_rt_separation_general` & `lemma_rt_separation` (`lem:rt_separation`): `d(x, y) ≥ 2`
  for points at distance `Λ + 2` from a 2-flat `F` lying on lines parallel to non-parallel
  directions in `F`;
- `proposition_rt_period` (`prop:rt_period`): a periodic flat half-plane `H` has only finitely
  many branch points in `∂H`, and all other interior points of `∂H` are regular;
- `cor_rt_finite_of_two` (`cor:rt_finite`): finiteness of `M ∩ ∂H` from the `≤ 2` open-arc
  property (`lem:rt_two`);
- `lemma_rt_no_accum` (`lem:rt_no_accum`): boundary lines of branching flat half-planes along
  2-flats near an axis `c` cannot accumulate on `{g⁺, g⁻}`.
-/

@[expose] public section

namespace SubgroupsCAT0Tits

/-! ### Section 1: Core Metric, CAT(0) Projection, Euclidean, and Boundary Helpers -/

/-- Properness packing bound: in a proper metric space `X`, any pairwise `2`-separated finite
subset of `Metric.closedBall x₀ R` has cardinality bounded by a constant `N` depending only
on `x₀` and `R`. -/
lemma properness_packing_bound {X : Type*} [MetricSpace X] [ProperSpace X]
    (x₀ : X) (R : ℝ) :
    ∃ N : ℕ, ∀ (S : Finset X),
      (∀ x ∈ S, x ∈ Metric.closedBall x₀ R) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 ≤ dist x y) →
      S.card ≤ N := by
  classical
  have hcov : Metric.closedBall x₀ R ⊆ ⋃ y : X, Metric.ball y 1 := fun z _ =>
    Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨F, hF⟩ := (isCompact_closedBall x₀ R).elim_finite_subcover
    (fun y : X => Metric.ball y 1) (fun _ => Metric.isOpen_ball) hcov
  refine ⟨F.card, fun S hS_ball hS_sep => ?_⟩
  have hex : ∀ x : X, x ∈ S → ∃ y ∈ F, x ∈ Metric.ball y 1 := fun x hx => by
    rcases Set.mem_iUnion₂.mp (hF (hS_ball x hx)) with ⟨y, hyF, hxy⟩
    exact ⟨y, hyF, hxy⟩
  choose f hf using hex
  refine Finset.card_le_card_of_injOn (fun x => if h : x ∈ S then f x h else x₀) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    simp only [hx, ↓reduceDIte]
    exact (hf x hx).1
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    dsimp only at hxy
    simp only [hx, hy, ↓reduceDIte] at hxy
    by_contra hne
    have hd_sep : 2 ≤ dist x y := hS_sep x hx y hy hne
    have hdx : dist x (f x hx) < 1 := Metric.mem_ball.mp (hf x hx).2
    have hdy : dist y (f y hy) < 1 := Metric.mem_ball.mp (hf y hy).2
    rw [← hxy, dist_comm] at hdy
    linarith [dist_triangle x (f x hx) y]

/-- Arzelà–Ascoli subsequence extraction for `1`-Lipschitz maps from a separable metric space `E`
into a proper metric space `X`, bounded at a basepoint `e₀ : E`. -/
lemma extract_1lip_limit_sep {E X : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [Nonempty E] [MetricSpace X] [ProperSpace X]
    (e₀ : E) (o : X) (F : ℕ → E → X)
    (h_lip : ∀ (n : ℕ) (u v : E), dist (F n u) (F n v) ≤ dist u v)
    (D : ℝ) (h_bdd : ∀ n : ℕ, dist (F n e₀) o ≤ D) :
    ∃ (ψ : ℕ → ℕ) (G : E → X),
      StrictMono ψ ∧
      (∀ u : E, Filter.Tendsto (fun n => F (ψ n) u) Filter.atTop (nhds (G u))) ∧
      (∀ u v : E, dist (G u) (G v) ≤ dist u v) := by
  let q : ℕ → E := TopologicalSpace.denseSeq E
  have hq_dense : DenseRange q := TopologicalSpace.denseRange_denseSeq E
  let K_pi : Set (ℕ → X) :=
    {u : ℕ → X | ∀ k : ℕ, u k ∈ Metric.closedBall o (D + dist (q k) e₀)}
  have hK_pi_comp : IsCompact K_pi :=
    isCompact_pi_infinite fun k => isCompact_closedBall o (D + dist (q k) e₀)
  have h_in_K_pi : ∀ n : ℕ, (fun k : ℕ => F n (q k)) ∈ K_pi := by
    intro n k
    rw [Metric.mem_closedBall]
    have h1 := h_lip n (q k) e₀
    have h2 := h_bdd n
    have htri := dist_triangle (F n (q k)) (F n e₀) o
    linarith
  obtain ⟨L, _, ψ, hψ_mono, hψ_tendsto⟩ := hK_pi_comp.tendsto_subseq h_in_K_pi
  have hL_conv : ∀ k : ℕ, Filter.Tendsto (fun n : ℕ => F (ψ n) (q k)) Filter.atTop (nhds (L k)) :=
    tendsto_pi_nhds.mp hψ_tendsto
  have hex_lim : ∀ u : E, ∃ x : X, Filter.Tendsto (fun n : ℕ => F (ψ n) u) Filter.atTop (nhds x) := by
    intro u
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_)
    intro ε hε
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hq_dense u (ε / 4) (by linarith)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hL_conv k) (ε / 4) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm_qk : dist (F (ψ m) u) (F (ψ m) (q k)) ≤ dist u (q k) := h_lip (ψ m) u (q k)
    have hn_qk : dist (F (ψ n) u) (F (ψ n) (q k)) ≤ dist u (q k) := h_lip (ψ n) u (q k)
    have hm_L : dist (F (ψ m) (q k)) (L k) < ε / 4 := hN m hm
    have hn_L : dist (F (ψ n) (q k)) (L k) < ε / 4 := hN n hn
    have ht1 := dist_triangle (F (ψ m) u) (F (ψ m) (q k)) (F (ψ n) u)
    have ht2 := dist_triangle (F (ψ m) (q k)) (L k) (F (ψ n) u)
    have ht3 := dist_triangle (L k) (F (ψ n) (q k)) (F (ψ n) u)
    rw [dist_comm (L k) (F (ψ n) (q k)), dist_comm (F (ψ n) (q k)) (F (ψ n) u)] at ht3
    linarith
  choose G hG using hex_lim
  have hG_lip : ∀ u v : E, dist (G u) (G v) ≤ dist u v := by
    intro u v
    have hd := (hG u).dist (hG v)
    exact isClosed_Iic.mem_of_tendsto hd (Filter.Eventually.of_forall fun n => h_lip (ψ n) u v)
  exact ⟨ψ, G, hψ_mono, hG, hG_lip⟩

/-- Nearest-point projection onto a nonempty closed convex subset `C` of a proper CAT(0) space. -/
noncomputable def nearestProj {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) : X :=
  Classical.choose (exists_nearest_point_in_closed x C hC_closed hC_ne)

lemma nearestProj_mem {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) :
    nearestProj hC_closed hC_ne x ∈ C :=
  (Classical.choose_spec (exists_nearest_point_in_closed x C hC_closed hC_ne)).1

lemma nearestProj_le {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X)
    {y : X} (hy : y ∈ C) :
    dist x (nearestProj hC_closed hC_ne x) ≤ dist x y :=
  (Classical.choose_spec (exists_nearest_point_in_closed x C hC_closed hC_ne)).2 y hy

lemma dist_nearestProj_eq_infDist {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) :
    dist x (nearestProj hC_closed hC_ne x) = Metric.infDist x C := by
  apply le_antisymm
  · exact (Metric.le_infDist hC_ne).mpr fun y hy => nearestProj_le hC_closed hC_ne x hy
  · exact Metric.infDist_le_dist_of_mem (nearestProj_mem hC_closed hC_ne x)

/-- Uniqueness of nearest point in a closed convex subset of a CAT(0) space. -/
lemma nearest_point_unique {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {C : Set X} (hC_conv : IsClosedConvex C) {x p q : X}
    (hp : p ∈ C) (hq : q ∈ C)
    (hp_min : ∀ y ∈ C, dist x p ≤ dist x y)
    (hq_min : ∀ y ∈ C, dist x q ≤ dist x y) :
    p = q := by
  have hpq : dist x p = dist x q := le_antisymm (hp_min q hq) (hq_min p hp)
  obtain ⟨γ, hγ⟩ := hcat.1 p q
  have hm_mem : γ (1 / 2) ∈ C := hC_conv.2 p hp q hq γ hγ (1 / 2) (by norm_num)
  have hm_ge : dist x p ≤ dist x (γ (1 / 2)) := hp_min _ hm_mem
  obtain ⟨η, hη⟩ := hcat.1 p x
  have hcat_m := hcat.2 p q x γ η hγ hη (1 / 2) (by norm_num) 1 (by norm_num)
  rw [hη.2.1, dist_comm (γ (1 / 2)) x, dist_comm p x, dist_comm q x, hpq] at hcat_m
  have hsq : dist p q ^ 2 ≤ 0 := by
    have hge_sq : dist x q ^ 2 ≤ dist x (γ (1 / 2)) ^ 2 := by
      nlinarith [dist_nonneg (x := x) (y := p)]
    nlinarith
  have hd0 : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q), sq_nonneg (dist p q)]
  exact dist_eq_zero.mp hd0

lemma nearestProj_eq_of_mem_le {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {C : Set X} (hC_conv : IsClosedConvex C) (hC_ne : C.Nonempty)
    {x y : X} (hy : y ∈ C) (hle : dist x y ≤ Metric.infDist x C) :
    y = nearestProj hC_conv.1 hC_ne x := by
  refine nearest_point_unique hcat hC_conv (x := x) hy (nearestProj_mem hC_conv.1 hC_ne x) ?_ ?_
  · intro z hz
    exact hle.trans (Metric.infDist_le_dist_of_mem hz)
  · intro z hz
    exact nearestProj_le hC_conv.1 hC_ne x hz

/-- Nearest-point projection onto a nonempty closed convex subset of a proper CAT(0) space is
`1`-Lipschitz (`[BH99, Prop. II.2.4(4)]`). -/
lemma nearestProj_lipschitz {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {C : Set X} (hC_conv : IsClosedConvex C) (hC_ne : C.Nonempty)
    (x y : X) :
    dist (nearestProj hC_conv.1 hC_ne x) (nearestProj hC_conv.1 hC_ne y) ≤ dist x y := by
  set p := nearestProj hC_conv.1 hC_ne x
  set q := nearestProj hC_conv.1 hC_ne y
  have hp : p ∈ C := nearestProj_mem hC_conv.1 hC_ne x
  have hq : q ∈ C := nearestProj_mem hC_conv.1 hC_ne y
  have hp_min : ∀ z ∈ C, dist x p ≤ dist x z := fun z hz => nearestProj_le hC_conv.1 hC_ne x hz
  have hq_min : ∀ z ∈ C, dist y q ≤ dist y z := fun z hz => nearestProj_le hC_conv.1 hC_ne y hz
  have hobt1 : dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 :=
    nearest_proj_sq_add_le hcat hC_conv hp hp_min hq
  have hobt2 : dist y q ^ 2 + dist q p ^ 2 ≤ dist y p ^ 2 :=
    nearest_proj_sq_add_le hcat hC_conv hq hq_min hp
  rw [dist_comm q p] at hobt2
  obtain ⟨m, hm⟩ := exists_midpoint_cn hcat x q
  have hmp := hm p
  have hmy := hm y
  have htri : dist y p ≤ dist m p + dist m y := by
    have := dist_triangle y m p
    rw [dist_comm y m] at this
    linarith
  have hsq_tri : dist y p ^ 2 ≤ 2 * dist m p ^ 2 + 2 * dist m y ^ 2 := by
    have h1 : dist y p ^ 2 ≤ (dist m p + dist m y) ^ 2 := by
      nlinarith [dist_nonneg (x := y) (y := p), dist_nonneg (x := m) (y := p),
        dist_nonneg (x := m) (y := y)]
    nlinarith [sq_nonneg (dist m p - dist m y)]
  rw [dist_comm q p] at hmp
  rw [dist_comm q y] at hmy
  have hquad : dist x q ^ 2 + dist y p ^ 2 ≤
      dist x p ^ 2 + dist y q ^ 2 + dist p q ^ 2 + dist x y ^ 2 := by
    linarith
  have hsq_le : dist p q ^ 2 ≤ dist x y ^ 2 := by linarith
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := x) (y := y)]

/-- Distance to a closed convex subset is convex along geodesic segments in a CAT(0) space. -/
lemma infDist_geodesic_convex {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {C : Set X} (hC_conv : IsClosedConvex C) (hC_ne : C.Nonempty)
    {x y : X} {γ : ℝ → X} (hγ : IsGeodesicSegment x y γ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist (γ t) C ≤ (1 - t) * Metric.infDist x C + t * Metric.infDist y C := by
  let px := nearestProj hC_conv.1 hC_ne x
  let py := nearestProj hC_conv.1 hC_ne y
  obtain ⟨η, hη⟩ := hcat.1 px py
  have hηt : η t ∈ C := hC_conv.2 px (nearestProj_mem hC_conv.1 hC_ne x)
    py (nearestProj_mem hC_conv.1 hC_ne y) η hη t ht
  have hconv := dist_geodesic_convex hcat hγ hη ht
  rw [dist_nearestProj_eq_infDist hC_conv.1 hC_ne x,
    dist_nearestProj_eq_infDist hC_conv.1 hC_ne y] at hconv
  exact (Metric.infDist_le_dist_of_mem hηt).trans hconv

/-- A bounded convex function `ℝ → ℝ` is constant. -/
lemma bounded_convex_const {f : ℝ → ℝ} {B : ℝ}
    (hconv : ∀ (a b u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      f ((1 - u) * a + u * b) ≤ (1 - u) * f a + u * f b)
    (hbdd : ∀ t : ℝ, f t ≤ B) (s t : ℝ) :
    f s = f t := by
  have hle : ∀ a b : ℝ, f b ≤ f a := by
    intro a b
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((max 0 (B - f a)) / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let u : ℝ := 1 / ((k : ℝ) + 1)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    have hc := hconv a (a + ((k : ℝ) + 1) * (b - a)) u hu
    have harg : (1 - u) * a + u * (a + ((k : ℝ) + 1) * (b - a)) = b := by
      dsimp only [u]; field_simp [hk_pos.ne']; ring
    rw [harg] at hc
    have h1 : (1 - u) * f a + u * f (a + ((k : ℝ) + 1) * (b - a)) ≤ f a + u * max 0 (B - f a) := by
      have hB : f (a + ((k : ℝ) + 1) * (b - a)) ≤ B := hbdd _
      have h2 : f (a + ((k : ℝ) + 1) * (b - a)) - f a ≤ max 0 (B - f a) :=
        le_trans (by linarith) (le_max_right 0 (B - f a))
      have h3 := mul_le_mul_of_nonneg_left h2 hu.1
      linarith
    have h2 : u * max 0 (B - f a) < ε := by
      dsimp only [u]
      rw [one_div, inv_mul_lt_iff₀ hk_pos]
      have h3 := (div_lt_iff₀ hε).mp hk
      linarith
    linarith
  exact le_antisymm (hle t s) (hle s t)

/-- If a geodesic line `ℓ` stays at bounded distance from a nonempty closed convex set `C` in a
proper CAT(0) space, then `t ↦ infDist (ℓ t) C` is constant and the nearest-point projection
`t ↦ nearestProj (ℓ t)` is a unit-speed geodesic line in `C`. -/
lemma proj_line_of_bdd_dist {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {C : Set X} (hC_conv : IsClosedConvex C) (hC_ne : C.Nonempty)
    {ℓ : ℝ → X} (hℓ : IsGeodesicLine ℓ)
    {B : ℝ} (hbdd : ∀ t : ℝ, Metric.infDist (ℓ t) C ≤ B) :
    (∀ t : ℝ, Metric.infDist (ℓ t) C = Metric.infDist (ℓ 0) C) ∧
    IsGeodesicLine (fun t => nearestProj hC_conv.1 hC_ne (ℓ t)) := by
  have hseg : ∀ a b : ℝ, IsGeodesicSegment (ℓ a) (ℓ b) (fun u => ℓ ((1 - u) * a + u * b)) := by
    intro a b
    refine ⟨by simp, by simp, fun s _ t _ => ?_⟩
    rw [hℓ, hℓ]
    have hsub : ((1 - s) * a + s * b) - ((1 - t) * a + t * b) = (s - t) * (b - a) := by ring
    rw [hsub, abs_mul, abs_sub_comm b a]
  have hconst : ∀ t : ℝ, Metric.infDist (ℓ t) C = Metric.infDist (ℓ 0) C := fun t =>
    bounded_convex_const (fun a b u hu => infDist_geodesic_convex hcat hC_conv hC_ne (hseg a b) hu)
      hbdd t 0
  set D := Metric.infDist (ℓ 0) C
  set ℓ' : ℝ → X := fun t => nearestProj hC_conv.1 hC_ne (ℓ t)
  have hdist_D : ∀ t : ℝ, dist (ℓ t) (ℓ' t) = D := fun t => by
    rw [dist_nearestProj_eq_infDist hC_conv.1 hC_ne (ℓ t), hconst t]
  have hline : IsGeodesicLine ℓ' := by
    intro s t
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp [dist_self]
    have hle : dist (ℓ' s) (ℓ' t) ≤ t - s := by
      have h1 := nearestProj_lipschitz hcat hC_conv hC_ne (ℓ s) (ℓ t)
      rw [hℓ s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h1
      exact h1
    have hge : t - s ≤ dist (ℓ' s) (ℓ' t) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hD_nn : 0 ≤ D := Metric.infDist_nonneg
      obtain ⟨R, hR⟩ := exists_nat_gt ((t - s) * (2 * D) / ε)
      have hR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      let a : ℝ := s - ((R : ℝ) + 1)
      let b : ℝ := t + ((R : ℝ) + 1)
      have hab_pos : 0 < b - a := by dsimp only [a, b]; linarith
      obtain ⟨η, hη⟩ := hcat.1 (ℓ' a) (ℓ' b)
      have hη_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, η u = ℓ' ((1 - u) * a + u * b) := by
        intro u hu
        have hηu_C : η u ∈ C := hC_conv.2 (ℓ' a) (nearestProj_mem hC_conv.1 hC_ne _)
          (ℓ' b) (nearestProj_mem hC_conv.1 hC_ne _) η hη u hu
        have hconv := dist_geodesic_convex hcat (hseg a b) hη hu
        rw [hdist_D a, hdist_D b] at hconv
        have hle_D : dist (ℓ ((1 - u) * a + u * b)) (η u) ≤ D := by linarith
        rw [← hconst ((1 - u) * a + u * b)] at hle_D
        exact nearestProj_eq_of_mem_le hcat hC_conv hC_ne hηu_C hle_D
      let us : ℝ := (s - a) / (b - a)
      let ut : ℝ := (t - a) / (b - a)
      have hus : us ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by dsimp only [a]; linarith) hab_pos.le,
          (div_le_one hab_pos).mpr (by dsimp only [b]; linarith)⟩
      have hut : ut ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by dsimp only [a]; linarith) hab_pos.le,
          (div_le_one hab_pos).mpr (by dsimp only [b]; linarith)⟩
      have hargs : (1 - us) * a + us * b = s := by
        dsimp only [us]; field_simp [hab_pos.ne']; ring
      have hargt : (1 - ut) * a + ut * b = t := by
        dsimp only [ut]; field_simp [hab_pos.ne']; ring
      have hdist_st : dist (ℓ' s) (ℓ' t) = ((t - s) / (b - a)) * dist (ℓ' a) (ℓ' b) := by
        calc dist (ℓ' s) (ℓ' t)
            = dist (ℓ' ((1 - us) * a + us * b)) (ℓ' ((1 - ut) * a + ut * b)) := by rw [hargs, hargt]
          _ = dist (η us) (η ut) := by rw [← hη_eq us hus, ← hη_eq ut hut]
          _ = |us - ut| * dist (ℓ' a) (ℓ' b) := hη.2.2 us hus ut hut
          _ = ((t - s) / (b - a)) * dist (ℓ' a) (ℓ' b) := by
                have hsub : us - ut = -((t - s) / (b - a)) := by
                  dsimp only [us, ut]; field_simp [hab_pos.ne']; ring
                rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) hab_pos.le)]
      have htri_ab : b - a ≤ dist (ℓ' a) (ℓ' b) + 2 * D := by
        have h1 : dist (ℓ a) (ℓ b) = b - a := by
          rw [hℓ a b, abs_sub_comm, abs_of_nonneg hab_pos.le]
        have ht1 := dist_triangle (ℓ a) (ℓ' a) (ℓ b)
        have ht2 := dist_triangle (ℓ' a) (ℓ' b) (ℓ b)
        rw [hdist_D a] at ht1
        rw [dist_comm (ℓ' b) (ℓ b), hdist_D b] at ht2
        linarith
      have hmul : ((t - s) / (b - a)) * (b - a - 2 * D) ≤ dist (ℓ' s) (ℓ' t) := by
        rw [hdist_st]
        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.mpr hst) hab_pos.le)
      have hsimp : ((t - s) / (b - a)) * (b - a - 2 * D) =
          (t - s) - ((t - s) * (2 * D)) / (b - a) := by
        field_simp [hab_pos.ne']
      have herr : ((t - s) * (2 * D)) / (b - a) < ε := by
        rw [div_lt_iff₀ hab_pos]
        have h1 := (div_lt_iff₀ hε).mp hR
        have h2 : (R : ℝ) < b - a := by dsimp only [a, b]; linarith
        nlinarith
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact le_antisymm hle hge
  exact ⟨hconst, hline⟩

/-- A nonnegative convex function on `[0, ∞)` vanishing at `0` and bounded above is identically `0`. -/
lemma convex_zero_bounded_eq_zero {f : ℝ → ℝ} {B : ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hconv : ∀ a ≥ 0, ∀ b ≥ 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - u) * a + u * b) ≤ (1 - u) * f a + u * f b)
    (hbdd : ∀ t ≥ 0, f t ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    f t = 0 := by
  apply le_antisymm _ (hf_nn t ht)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 B / ε)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let u : ℝ := 1 / ((k : ℝ) + 1)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hk_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hc := hconv 0 le_rfl (((k : ℝ) + 1) * t) (mul_nonneg hk_pos.le ht) u hu
  have harg : (1 - u) * 0 + u * (((k : ℝ) + 1) * t) = t := by
    dsimp only [u]; field_simp [hk_pos.ne']; ring
  rw [harg, hf0, mul_zero, zero_add] at hc
  have h1 : u * f (((k : ℝ) + 1) * t) ≤ u * max 0 B :=
    mul_le_mul_of_nonneg_left ((hbdd _ (mul_nonneg hk_pos.le ht)).trans (le_max_right 0 B)) hu.1
  have h2 : u * max 0 B < ε := by
    dsimp only [u]
    rw [one_div, inv_mul_lt_iff₀ hk_pos]
    have h3 := (div_lt_iff₀ hε).mp hk
    linarith
  linarith

/-- A nonnegative convex function on `[0, ∞)` vanishing at `0` with linear upper bound `f t ≤ r * t`
is `r`-Lipschitz on `[0, ∞)`. -/
lemma convex_zero_slope_bound {f : ℝ → ℝ} {r : ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hconv : ∀ a ≥ 0, ∀ b ≥ 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - u) * a + u * b) ≤ (1 - u) * f a + u * f b)
    (hlin : ∀ t ≥ 0, f t ≤ r * t)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |f s - f t| ≤ r * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (f s), abs_sub_comm s]; exact this ht hs (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  have hmono : f s ≤ f t := by
    have ht_pos : 0 < t := lt_of_le_of_lt hs hlt
    have hu : s / t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs ht_pos.le, (div_le_one ht_pos).mpr hst⟩
    have hc := hconv 0 le_rfl t ht (s / t) hu
    have harg : (1 - s / t) * 0 + (s / t) * t = s := by field_simp [ht_pos.ne']; ring
    rw [harg, hf0, mul_zero, zero_add] at hc
    calc f s ≤ (s / t) * f t := hc
      _ ≤ 1 * f t := mul_le_mul_of_nonneg_right hu.2 (hf_nn t ht)
      _ = f t := one_mul _
  have hdiff_le : f t - f s ≤ r * (t - s) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((t - s) * (|r * s - f s|) / ε + t + 1)
    have hT_gt : t < (M : ℝ) := by
      have hnn : 0 ≤ (t - s) * (|r * s - f s|) / ε := by positivity
      linarith
    have hTs_pos : 0 < (M : ℝ) - s := by linarith
    let u : ℝ := (t - s) / ((M : ℝ) - s)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hst) hTs_pos.le, (div_le_one hTs_pos).mpr (by linarith)⟩
    have hc := hconv s hs (M : ℝ) (by linarith) u hu
    have harg : (1 - u) * s + u * (M : ℝ) = t := by
      dsimp only [u]; field_simp [hTs_pos.ne']; ring
    rw [harg] at hc
    have hM_le : f (M : ℝ) ≤ r * (M : ℝ) := hlin (M : ℝ) (by linarith)
    have hstep : f t - f s ≤ u * (r * (M : ℝ) - f s) := by
      have h1 := mul_le_mul_of_nonneg_left hM_le hu.1
      linarith
    have hrewrite : u * (r * (M : ℝ) - f s) = r * (t - s) + ((t - s) * (r * s - f s)) / ((M : ℝ) - s) := by
      dsimp only [u]; field_simp [hTs_pos.ne']; ring
    have herr : ((t - s) * (r * s - f s)) / ((M : ℝ) - s) ≤ ε := by
      have h1 : ((t - s) * (r * s - f s)) / ((M : ℝ) - s) ≤
          ((t - s) * |r * s - f s|) / ((M : ℝ) - s) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hst)) hTs_pos.le
      have h2 : ((t - s) * |r * s - f s|) / ((M : ℝ) - s) ≤ ε := by
        rw [div_le_iff₀ hTs_pos]
        have h3 : (t - s) * |r * s - f s| / ε < (M : ℝ) - s := by linarith
        have h4 := (div_lt_iff₀ hε).mp h3
        linarith
      linarith
    linarith
  rw [abs_sub_comm (f s), abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hmono),
    abs_of_nonneg (sub_nonneg.mpr hst)]
  exact hdiff_le

/-- A continuous convex function on `[0, ∞)` with `f 0 = 0`, `f ≥ 0`, unbounded above hits any
`A > 0` at a unique `t₀ > 0`, with `f t < A` for `t < t₀` and `A < f t` for `t > t₀`. -/
lemma convex_zero_unbounded_unique_hit {f : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hf0 : f 0 = 0) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hcont : ContinuousOn f (Set.Ici 0))
    (hconv : ∀ a ≥ 0, ∀ b ≥ 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - u) * a + u * b) ≤ (1 - u) * f a + u * f b)
    (hunbdd : ∀ M : ℝ, ∃ t ≥ 0, M < f t) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ f t₀ = A ∧
      (∀ t ∈ Set.Ico (0 : ℝ) t₀, f t < A) ∧
      (∀ t : ℝ, t₀ < t → A < f t) := by
  obtain ⟨T, hT_nn, hT_gt⟩ := hunbdd A
  have hT_pos : 0 < T := by
    by_contra hle; push Not at hle
    have h0 : T = 0 := le_antisymm hle hT_nn
    rw [h0, hf0] at hT_gt; linarith
  have hcont_Icc : ContinuousOn f (Set.Icc 0 T) :=
    hcont.mono (fun x hx => hx.1)
  have hA_mem : A ∈ Set.Icc (f 0) (f T) := ⟨by rw [hf0]; exact hA.le, hT_gt.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hT_nn hcont_Icc hA_mem
  have ht₀_pos : 0 < t₀ := by
    by_contra hle; push Not at hle
    have h0 : t₀ = 0 := le_antisymm hle ht₀_mem.1
    rw [h0, hf0] at ht₀_eq; linarith
  have hlt_left : ∀ t ∈ Set.Ico (0 : ℝ) t₀, f t < A := by
    intro t ht
    have hu : t / t₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 ht₀_pos.le, (div_le_one ht₀_pos).mpr ht.2.le⟩
    have hc := hconv 0 le_rfl t₀ ht₀_pos.le (t / t₀) hu
    have harg : (1 - t / t₀) * 0 + (t / t₀) * t₀ = t := by field_simp [ht₀_pos.ne']; ring
    rw [harg, hf0, mul_zero, zero_add, ht₀_eq] at hc
    have hfrac_lt : t / t₀ < 1 := (div_lt_one ht₀_pos).mpr ht.2
    nlinarith
  have hgt_right : ∀ t : ℝ, t₀ < t → A < f t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans ht₀_pos ht
    have hu : t₀ / t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht₀_pos.le ht_pos.le, (div_le_one ht_pos).mpr ht.le⟩
    have hc := hconv 0 le_rfl t ht_pos.le (t₀ / t) hu
    have harg : (1 - t₀ / t) * 0 + (t₀ / t) * t = t₀ := by field_simp [ht_pos.ne']; ring
    rw [harg, hf0, mul_zero, zero_add, ht₀_eq] at hc
    have hfrac_lt : t₀ / t < 1 := (div_lt_one ht_pos).mpr ht
    have hft_pos : 0 < f t := by
      by_contra hle; push Not at hle
      have hft0 : f t = 0 := le_antisymm hle (hf_nn t ht_pos.le)
      rw [hft0, mul_zero] at hc; linarith
    nlinarith
  exact ⟨t₀, ht₀_pos, ht₀_eq, hlt_left, hgt_right⟩

/-! ### Euclidean `ℝ²` Coordinate & Flat Helpers -/

/-- Closedness and geodesic convexity of the image of an isometric flat `f : ℝ^d → X`. -/
lemma isClosedConvex_range_flat {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → X} (hf : IsFlat d f) :
    IsClosedConvex (Set.range f) := by
  refine ⟨hf.isClosedEmbedding.isClosed_range, ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ γ hγ t ht
  let δ : ℝ → X := fun s => f ((1 - s) • u + s • v)
  have hδ : IsGeodesicSegment (f u) (f v) δ := by
    refine ⟨by simp [δ], by simp [δ], fun s₁ _ s₂ _ => ?_⟩
    dsimp only [δ]
    rw [hf.dist_eq, hf.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsub : ((1 - s₁) • u + s₁ • v) - ((1 - s₂) • u + s₂ • v) = (s₁ - s₂) • (v - u) := by
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  rw [Boundary.seg_unique hcat hγ hδ ht]
  exact ⟨(1 - t) • u + t • v, rfl⟩

/-- Closedness and geodesic convexity of the image of a flat half-plane `H : HalfPlane → X`. -/
lemma isClosedConvex_range_halfPlane {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {H : HalfPlane → X} (hH : IsFlatHalfPlane H) :
    IsClosedConvex (Set.range H) := by
  have hclosed_H : IsClosed {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} :=
    isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have : CompleteSpace HalfPlane := hclosed_H.completeSpace_coe
  refine ⟨hH.isClosedEmbedding.isClosed_range, ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ γ hγ t ht
  let δ : ℝ → X := fun s =>
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      H ⟨(1 - s) • u.1 + s • v.1, by
        change 0 ≤ ((1 - s) • u.1 + s • v.1) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (by linarith [hs.2]) u.2) (mul_nonneg hs.1 v.2)⟩
    else H u
  have hδ : IsGeodesicSegment (H u) (H v) δ := by
    refine ⟨by simp [δ], by simp [δ], fun s₁ hs₁ s₂ hs₂ => ?_⟩
    simp only [δ, hs₁, hs₂, ↓reduceDIte]
    rw [hH.dist_eq, hH.dist_eq]
    change dist ((1 - s₁) • u.1 + s₁ • v.1) ((1 - s₂) • u.1 + s₂ • v.1) =
      |s₁ - s₂| * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ((1 - s₁) • u.1 + s₁ • v.1) - ((1 - s₂) • u.1 + s₂ • v.1) =
        (s₁ - s₂) • (v.1 - u.1) := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  rw [Boundary.seg_unique hcat hγ hδ ht]
  simp only [δ, ht, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- Any unit-speed geodesic line in `ℝ²` is affine: `γ t = γ 0 + t • w` with `‖w‖ = 1`. -/
lemma euclid2_line_affine {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsGeodesicLine γ) :
    ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧ ∀ t : ℝ, γ t = γ 0 + t • w := by
  let w : EuclideanSpace ℝ (Fin 2) := γ 1 - γ 0
  have hw : ‖w‖ = 1 := by
    rw [← dist_eq_norm, hγ 1 0]; norm_num
  refine ⟨w, hw, fun t => ?_⟩
  have hdt : ‖γ t - γ 0‖ = |t| := by
    rw [← dist_eq_norm, hγ t 0, sub_zero]
  have hdt1 : ‖γ t - γ 1‖ = |t - 1| := by
    rw [← dist_eq_norm, hγ t 1]
  have hsub : γ t - γ 1 = (γ t - γ 0) - w := by dsimp only [w]; abel
  have h1 : ‖(γ t - γ 0) - w‖ ^ 2 = (t - 1) ^ 2 := by
    rw [← hsub, hdt1, sq_abs]
  have h2 : ‖(γ t - γ 0) - w‖ ^ 2 = ‖γ t - γ 0‖ ^ 2 - 2 * inner ℝ (γ t - γ 0) w + ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have hinner : inner ℝ (γ t - γ 0) w = t := by
    rw [hdt, sq_abs, hw, one_pow] at h2
    linarith
  have hnorm0 : ‖(γ t - γ 0) - t • w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hdt, sq_abs, hw,
      mul_one, sq_abs, hinner]
    ring
  have hzero : (γ t - γ 0) - t • w = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg ((γ t - γ 0) - t • w)]
  calc γ t = γ 0 + ((γ t - γ 0) - t • w) + t • w := by abel
    _ = γ 0 + 0 + t • w := by rw [hzero]
    _ = γ 0 + t • w := by abel

/-- Any unit-speed geodesic ray in `ℝ²` starting at `0` is linear: `r t = (t : ℝ) • r 1`. -/
lemma euclid2_ray_linear (r : GeodesicRay (0 : EuclideanSpace ℝ (Fin 2))) :
    ‖r 1‖ = 1 ∧ ∀ t : NNReal, r t = (t : ℝ) • r 1 := by
  have hw : ‖r 1‖ = 1 := by
    have h := r.dist_eq 1 0
    rw [r.map_zero', dist_zero_right] at h
    simpa using h
  refine ⟨hw, fun t => ?_⟩
  have hdt : ‖r t‖ = (t : ℝ) := by
    have h := r.dist_eq t 0
    rw [r.map_zero', dist_zero_right, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at h
    exact h
  have hdt1 : ‖r t - r 1‖ = |(t : ℝ) - 1| := by
    rw [← dist_eq_norm, r.dist_eq t 1]; simp
  have h1 : ‖r t - r 1‖ ^ 2 = ((t : ℝ) - 1) ^ 2 := by rw [hdt1, sq_abs]
  have h2 : ‖r t - r 1‖ ^ 2 = ‖r t‖ ^ 2 - 2 * inner ℝ (r t) (r 1) + ‖r 1‖ ^ 2 :=
    norm_sub_sq_real _ _
  have hinner : inner ℝ (r t) (r 1) = (t : ℝ) := by
    rw [hdt, hw, one_pow] at h2; linarith
  have hnorm0 : ‖r t - (t : ℝ) • r 1‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg,
      hdt, hw, mul_one, hinner]
    ring
  have hzero : r t - (t : ℝ) • r 1 = 0 := by
    rw [← norm_eq_zero]; nlinarith [norm_nonneg (r t - (t : ℝ) • r 1)]
  exact sub_eq_zero.mp hzero

/-- `90°` counterclockwise rotation of a vector in `ℝ²`. -/
noncomputable def orthoUnit2 (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-w 1, w 0]

lemma orthoUnit2_apply_0 (w : EuclideanSpace ℝ (Fin 2)) : orthoUnit2 w 0 = -w 1 := rfl
lemma orthoUnit2_apply_1 (w : EuclideanSpace ℝ (Fin 2)) : orthoUnit2 w 1 = w 0 := rfl

lemma euclid2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma euclid2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

lemma orthoUnit2_norm {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    ‖orthoUnit2 w‖ = 1 := by
  have h1 : ‖orthoUnit2 w‖ ^ 2 = 1 := by
    rw [euclid2_norm_sq, orthoUnit2_apply_0, orthoUnit2_apply_1]
    have h2 : ‖w‖ ^ 2 = 1 := by rw [hw]; norm_num
    rw [euclid2_norm_sq] at h2
    linarith
  nlinarith [norm_nonneg (orthoUnit2 w)]

lemma orthoUnit2_inner {w : EuclideanSpace ℝ (Fin 2)} :
    inner ℝ w (orthoUnit2 w) = 0 := by
  rw [euclid2_inner_eq, orthoUnit2_apply_0, orthoUnit2_apply_1]; ring

lemma euclid2_orthonormal_decomp {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    u = inner ℝ u w • w + inner ℝ u (orthoUnit2 w) • orthoUnit2 w := by
  have hsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have := euclid2_norm_sq w; rw [hw, one_pow] at this; linarith
  ext i
  fin_cases i
  · change u 0 = (inner ℝ u w • w + inner ℝ u (orthoUnit2 w) • orthoUnit2 w) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid2_inner_eq,
      orthoUnit2_apply_0, orthoUnit2_apply_1]
    calc u 0 = u 0 * (w 0 ^ 2 + w 1 ^ 2) := by rw [hsq, mul_one]
      _ = (u 0 * w 0 + u 1 * w 1) * w 0 + (u 0 * -w 1 + u 1 * w 0) * -w 1 := by ring
  · change u 1 = (inner ℝ u w • w + inner ℝ u (orthoUnit2 w) • orthoUnit2 w) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid2_inner_eq,
      orthoUnit2_apply_0, orthoUnit2_apply_1]
    calc u 1 = u 1 * (w 0 ^ 2 + w 1 ^ 2) := by rw [hsq, mul_one]
      _ = (u 0 * w 0 + u 1 * w 1) * w 1 + (u 0 * -w 1 + u 1 * w 0) * w 0 := by ring

lemma euclid2_orthonormal_norm_sq {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = inner ℝ u w ^ 2 + inner ℝ u (orthoUnit2 w) ^ 2 := by
  have hsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have := euclid2_norm_sq w; rw [hw, one_pow] at this; linarith
  rw [euclid2_norm_sq, euclid2_inner_eq, euclid2_inner_eq, orthoUnit2_apply_0, orthoUnit2_apply_1]
  nlinarith

lemma euclid2_nonparallel_inner_ortho_ne_zero {v w : EuclideanSpace ℝ (Fin 2)}
    (hw : ‖w‖ = 1) (hnp : ¬ ∃ c : ℝ, v = c • w) :
    inner ℝ v (orthoUnit2 w) ≠ 0 := by
  intro h0
  apply hnp
  refine ⟨inner ℝ v w, ?_⟩
  have hd := euclid2_orthonormal_decomp hw v
  rw [h0, zero_smul, add_zero] at hd
  exact hd

/-! ### Basepoint Change for `GeodesicRay` and Integer Powers of Isometric Equivalences -/

/-- Canonical bijection `GeodesicRay o₁ ≃ GeodesicRay o₂` sending each ray to the unique
asymptotic ray from `o₂`. -/
noncomputable def rayChangeBaseFun {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (ξ : GeodesicRay o₁) : GeodesicRay o₂ :=
  Classical.choose (exists_ray_from_asymptotic hcat o₂ ξ)

lemma dist_rayChangeBaseFun_le {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (ξ : GeodesicRay o₁) (t : NNReal) :
    dist (rayChangeBaseFun hcat o₁ o₂ ξ t) (ξ t) ≤ dist o₂ o₁ := by
  rcases Classical.choose_spec (exists_ray_from_asymptotic hcat o₂ ξ) with ⟨_, _, _, _, hdist, _⟩
  exact hdist t

lemma rayChangeBaseFun_unique {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {o₁ o₂ : X} {ξ : GeodesicRay o₁} {η : GeodesicRay o₂}
    (hbdd : ∃ C : ℝ, ∀ t : NNReal, dist (η t) (ξ t) ≤ C) :
    η = rayChangeBaseFun hcat o₁ o₂ ξ := by
  rcases hbdd with ⟨C, hC⟩
  refine Boundary.ray_eq_of_bdd_dist hcat ⟨C + dist o₂ o₁, fun t => ?_⟩
  have h1 := hC t
  have h2 := dist_rayChangeBaseFun_le hcat o₁ o₂ ξ t
  rw [dist_comm (rayChangeBaseFun hcat o₁ o₂ ξ t) (ξ t)] at h2
  linarith [dist_triangle (η t) (ξ t) (rayChangeBaseFun hcat o₁ o₂ ξ t)]

noncomputable def rayChangeBase {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) : GeodesicRay o₁ ≃ GeodesicRay o₂ where
  toFun := rayChangeBaseFun hcat o₁ o₂
  invFun := rayChangeBaseFun hcat o₂ o₁
  left_inv ξ := by
    symm
    refine rayChangeBaseFun_unique hcat ⟨dist o₂ o₁, fun t => ?_⟩
    rw [dist_comm]; exact dist_rayChangeBaseFun_le hcat o₁ o₂ ξ t
  right_inv η := by
    symm
    refine rayChangeBaseFun_unique hcat ⟨dist o₁ o₂, fun t => ?_⟩
    rw [dist_comm]; exact dist_rayChangeBaseFun_le hcat o₂ o₁ η t

lemma dist_rayChangeBase_le {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (ξ : GeodesicRay o₁) (t : NNReal) :
    dist (rayChangeBase hcat o₁ o₂ ξ t) (ξ t) ≤ dist o₂ o₁ :=
  dist_rayChangeBaseFun_le hcat o₁ o₂ ξ t

/-- `rayChangeBase` preserves `titsAngle`. -/
lemma titsAngle_rayChangeBase {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (ξ η : GeodesicRay o₁) :
    titsAngle (rayChangeBase hcat o₁ o₂ ξ) (rayChangeBase hcat o₁ o₂ η) = titsAngle ξ η := by
  have hle : ∀ (a b : X) (u v : GeodesicRay a),
      (⨆ t : Set.Ioi (0 : ℝ),
        dist (rayChangeBaseFun hcat a b u ⟨t.1, t.2.le⟩)
             (rayChangeBaseFun hcat a b v ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤
      (⨆ t : Set.Ioi (0 : ℝ), dist (u ⟨t.1, t.2.le⟩) (v ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    intro a b u v
    let S := ⨆ t : Set.Ioi (0 : ℝ), dist (u ⟨t.1, t.2.le⟩) (v ⟨t.1, t.2.le⟩) / (2 * t.1)
    refine ciSup_le fun t => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let C := dist b a
    obtain ⟨M, hM⟩ := exists_nat_gt (max t.1 (C / ε))
    have htpos : 0 < t.1 := t.2
    have hMpos : (0 : ℝ) < (M : ℝ) :=
      lt_of_lt_of_le htpos (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM))
    have htM : t.1 ≤ (M : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM)
    have hmono := Boundary.titsAngle_ratio_mono hcat (rayChangeBaseFun hcat a b u)
      (rayChangeBaseFun hcat a b v) (s := t) (t := ⟨(M : ℝ), hMpos⟩) htM
    let M' : NNReal := ⟨(M : ℝ), hMpos.le⟩
    have htri : dist (rayChangeBaseFun hcat a b u M') (rayChangeBaseFun hcat a b v M') ≤
        dist (u M') (v M') + 2 * C := by
      have h1 := dist_rayChangeBaseFun_le hcat a b u M'
      have h2 := dist_rayChangeBaseFun_le hcat a b v M'
      have h4 := dist_triangle4 (rayChangeBaseFun hcat a b u M') (u M') (v M')
        (rayChangeBaseFun hcat a b v M')
      rw [dist_comm (v M')] at h4
      linarith
    have hdiv : (dist (u M') (v M') + 2 * C) / (2 * (M : ℝ)) ≤ S + ε := by
      have hleS : dist (u M') (v M') / (2 * (M : ℝ)) ≤ S :=
        le_ciSup (Boundary.titsAngle_ratio_bddAbove u v) ⟨(M : ℝ), hMpos⟩
      have hCε : C / (M : ℝ) ≤ ε := by
        have h1 : C / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
        rw [div_le_iff₀ hMpos]
        exact ((div_lt_iff₀ hε).mp h1).le.trans (by rw [mul_comm])
      have hsplit : (dist (u M') (v M') + 2 * C) / (2 * (M : ℝ)) =
          dist (u M') (v M') / (2 * (M : ℝ)) + C / (M : ℝ) := by
        field_simp [hMpos.ne']
      linarith
    exact hmono.trans ((div_le_div_of_nonneg_right htri (by linarith)).trans hdiv)
  have heq : (⨆ t : Set.Ioi (0 : ℝ),
        dist (rayChangeBase hcat o₁ o₂ ξ ⟨t.1, t.2.le⟩)
             (rayChangeBase hcat o₁ o₂ η ⟨t.1, t.2.le⟩) / (2 * t.1)) =
      (⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    apply le_antisymm (hle o₁ o₂ ξ η)
    have hback := hle o₂ o₁ (rayChangeBase hcat o₁ o₂ ξ) (rayChangeBase hcat o₁ o₂ η)
    have hl1 : rayChangeBaseFun hcat o₂ o₁ (rayChangeBase hcat o₁ o₂ ξ) = ξ :=
      (rayChangeBase hcat o₁ o₂).left_inv ξ
    have hl2 : rayChangeBaseFun hcat o₂ o₁ (rayChangeBase hcat o₁ o₂ η) = η :=
      (rayChangeBase hcat o₁ o₂).left_inv η
    rwa [hl1, hl2] at hback
  unfold titsAngle
  rw [heq]

/-- `rayChangeBase` preserves `titsDist`. -/
lemma titsDist_rayChangeBase {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (ξ η : GeodesicRay o₁) :
    titsDist (rayChangeBase hcat o₁ o₂ ξ) (rayChangeBase hcat o₁ o₂ η) = titsDist ξ η := by
  let e := rayChangeBase hcat o₁ o₂
  have hle : ∀ (a b : X) (u v : GeodesicRay a),
      titsDist (rayChangeBase hcat a b u) (rayChangeBase hcat a b v) ≤ titsDist u v := by
    intro a b u v
    unfold titsDist
    refine le_iInf fun γ => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hcont => ?_
    refine iInf_le_of_le (fun t => rayChangeBase hcat a b (γ t)) ?_
    refine iInf_le_of_le (by simp [h0]) ?_
    refine iInf_le_of_le (by simp [h1]) ?_
    refine iInf_le_of_le (fun t ht ε hε => ?_) ?_
    · obtain ⟨δ, hδ, hδ'⟩ := hcont t ht ε hε
      exact ⟨δ, hδ, fun s hs hst => by rw [titsAngle_rayChangeBase]; exact hδ' s hs hst⟩
    · unfold titsCurveLength
      refine iSup_le fun n => iSup_le fun P => iSup_le fun hP => iSup_le fun hP0 => iSup_le fun hPn => ?_
      refine le_iSup_of_le n (le_iSup_of_le P (le_iSup_of_le hP (le_iSup_of_le hP0 (le_iSup_of_le hPn ?_))))
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [titsAngle_rayChangeBase]
  apply le_antisymm (hle o₁ o₂ ξ η)
  have hback := hle o₂ o₁ (e ξ) (e η)
  have hl1 : rayChangeBase hcat o₂ o₁ (e ξ) = ξ := e.left_inv ξ
  have hl2 : rayChangeBase hcat o₂ o₁ (e η) = η := e.left_inv η
  rwa [hl1, hl2] at hback

/-- Natural-number powers of an isometric equivalence `a : X ≃ᵢ X`. -/
def npowIsomEquiv {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) : ℕ → (X ≃ᵢ X)
  | 0 => IsometryEquiv.refl X
  | n + 1 => (npowIsomEquiv a n).trans a

/-- Integer powers of an isometric equivalence `a : X ≃ᵢ X`. -/
def zpowIsomEquiv {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) : ℤ → (X ≃ᵢ X)
  | Int.ofNat n => npowIsomEquiv a n
  | Int.negSucc n => npowIsomEquiv a.symm (n + 1)

lemma npowIsomEquiv_toEquiv {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) (n : ℕ) :
    (npowIsomEquiv a n).toEquiv = a.toEquiv ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    change a (npowIsomEquiv a n x) = (a.toEquiv ^ (n + 1)) x
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    rfl

lemma zpowIsomEquiv_toEquiv {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) (k : ℤ) :
    (zpowIsomEquiv a k).toEquiv = a.toEquiv ^ k := by
  cases k with
  | ofNat n =>
    change (npowIsomEquiv a n).toEquiv = a.toEquiv ^ (n : ℤ)
    rw [zpow_natCast, npowIsomEquiv_toEquiv]
  | negSucc n =>
    change (npowIsomEquiv a.symm (n + 1)).toEquiv = a.toEquiv ^ Int.negSucc n
    rw [npowIsomEquiv_toEquiv, zpow_negSucc, ← inv_pow]
    rfl

lemma zpowIsomEquiv_zero {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) (x : X) :
    zpowIsomEquiv a 0 x = x := rfl

lemma zpowIsomEquiv_add {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) (m n : ℤ) (x : X) :
    zpowIsomEquiv a (m + n) x = zpowIsomEquiv a m (zpowIsomEquiv a n x) := by
  change (zpowIsomEquiv a (m + n)).toEquiv x =
    ((zpowIsomEquiv a m).toEquiv * (zpowIsomEquiv a n).toEquiv) x
  rw [zpowIsomEquiv_toEquiv, zpowIsomEquiv_toEquiv, zpowIsomEquiv_toEquiv, zpow_add]

lemma zpowIsomEquiv_one {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) (x : X) :
    zpowIsomEquiv a 1 x = a x := rfl

lemma zpowIsomEquiv_neg_one {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) (x : X) :
    zpowIsomEquiv a (-1) x = a.symm x := rfl

/-- Multiplicative `ℤ`-action generated by an isometric equivalence `a : X ≃ᵢ X`. -/
@[instance_reducible]
def mulActionOfIsomEquiv {X : Type*} [MetricSpace X] (a : X ≃ᵢ X) :
    MulAction (Multiplicative ℤ) X where
  smul k x := zpowIsomEquiv a (Multiplicative.toAdd k) x
  one_smul x := zpowIsomEquiv_zero a x
  mul_smul k₁ k₂ x := by
    change zpowIsomEquiv a (Multiplicative.toAdd (k₁ * k₂)) x =
      zpowIsomEquiv a (Multiplicative.toAdd k₁) (zpowIsomEquiv a (Multiplicative.toAdd k₂) x)
    rw [toAdd_mul, zpowIsomEquiv_add]

/-- Distance between two rays from the same basepoint is bounded by `t * titsAngle ξ η`. -/
lemma dist_rays_le_mul_titsAngle {X : Type*} [MetricSpace X] {o : X}
    (ξ η : GeodesicRay o) (t : NNReal) :
    dist (ξ t) (η t) ≤ (t : ℝ) * titsAngle ξ η := by
  have h1 := dist_rays_le_two_mul_sin_half_titsAngle ξ η t
  have h2 : Real.sin (titsAngle ξ η / 2) ≤ titsAngle ξ η / 2 :=
    Real.sin_le (by linarith [Boundary.titsAngle_nonneg ξ η])
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (t : ℝ) by positivity)
  linarith

/-! ### Section 2: Uniform Parallel 2-Flat Bound (`Λ`) -/

/-- Uniform bound `Λ > 0` on the distance between parallel 2-flats in a proper CAT(0) space of
flat rank `≤ 2` with a cocompact isometric action. -/
theorem exists_uniform_parallel_flat_bound_cocompact {Γ X : Type} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hcat : IsCAT0 X) (hcoc : IsCocompactAction Γ X) (hrank : HasFlatRankLE X 2)
    (hIn : RankTwoPublishedInputs) :
    ∃ Λ : ℝ, 0 < Λ ∧
      ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X),
        IsFlat 2 f₁ → IsFlat 2 f₂ →
        (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
        Metric.infDist (f₁ 0) (Set.range f₂) ≤ Λ := by
  by_contra hno
  push Not at hno
  rcases hcoc with ⟨hiso, K, hK_comp, hK_cov⟩
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨R_K, _, hK_sub⟩ := hK_comp.isBounded.subset_closedBall_lt 0 o
  have hex : ∀ n : ℕ, ∃ (e : EuclideanSpace ℝ (Fin 3) → X),
      (∀ v w : EuclideanSpace ℝ (Fin 3),
        v 2 ∈ Set.Icc (0 : ℝ) (2 * ((n : ℝ) + 1)) →
        w 2 ∈ Set.Icc (0 : ℝ) (2 * ((n : ℝ) + 1)) →
        dist (e v) (e w) = dist v w) := by
    intro n
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    obtain ⟨f₁, f₂, hf₁, hf₂, hpar, hgt⟩ := hno (2 * ((n : ℝ) + 1)) hpos
    obtain ⟨e, he⟩ := hIn.bh99_flat_strip_2 hcat f₁ f₂ hf₁ hf₂ hpar
    exact ⟨e, fun v w hv hw => he v w ⟨hv.1, hv.2.trans hgt.le⟩ ⟨hw.1, hw.2.trans hgt.le⟩⟩
  choose e he using hex
  let shift : ℕ → EuclideanSpace ℝ (Fin 3) := fun n =>
    EuclideanSpace.single (2 : Fin 3) ((n : ℝ) + 1)
  choose g_cov k_cov hk_cov using fun n : ℕ => hK_cov (e n (shift n))
  let clamp : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun n v =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![v 0, v 1, max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (v 2))]
  have hclamp_in : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)),
      (clamp n v + shift n) 2 ∈ Set.Icc (0 : ℝ) (2 * ((n : ℝ) + 1)) := by
    intro n v
    have hshift2 : shift n 2 = (n : ℝ) + 1 := by
      simp [shift, EuclideanSpace.single]
    change max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (v 2)) + shift n 2 ∈ _
    rw [hshift2]
    constructor
    · linarith [le_max_left (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (v 2))]
    · have h1 : max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (v 2)) ≤ (n : ℝ) + 1 :=
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)
      linarith
  have hclamp_lip : ∀ (n : ℕ) (v w : EuclideanSpace ℝ (Fin 3)),
      dist (clamp n v) (clamp n w) ≤ dist v w := by
    intro n v w
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hc2 : |max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (v 2)) -
        max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (w 2))| ≤ |v 2 - w 2| := by
      have hmax : ∀ c a b : ℝ, |max c a - max c b| ≤ |a - b| := fun c a b => by
        rw [abs_le]
        rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
        · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
        · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
        · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [max_eq_left ha, max_eq_left hb, sub_self]
          exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      have hmin : ∀ c a b : ℝ, |min c a - min c b| ≤ |a - b| := fun c a b => by
        rw [abs_le]
        rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
        · rw [min_eq_left ha, min_eq_left hb, sub_self]
          exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
        · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
        · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [min_eq_right ha, min_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
      exact (hmax _ _ _).trans (hmin _ _ _)
    have hsq2 : dist ((clamp n v).ofLp 2) ((clamp n w).ofLp 2) ^ 2 ≤ dist (v.ofLp 2) (w.ofLp 2) ^ 2 := by
      change |max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (v 2)) -
          max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (w 2))| ^ 2 ≤ |v 2 - w 2| ^ 2
      nlinarith [abs_nonneg (v 2 - w 2), abs_nonneg (max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (v 2)) -
          max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (w 2)))]
    have h0 : dist ((clamp n v).ofLp 0) ((clamp n w).ofLp 0) = dist (v.ofLp 0) (w.ofLp 0) := rfl
    have h1 : dist ((clamp n v).ofLp 1) ((clamp n w).ofLp 1) = dist (v.ofLp 1) (w.ofLp 1) := rfl
    rw [h0, h1]
    linarith
  have hclamp_eq : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)),
      |v 2| ≤ (n : ℝ) + 1 → clamp n v = v := by
    intro n v hv
    have habs := abs_le.mp hv
    ext i
    fin_cases i
    · rfl
    · rfl
    · change max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (v 2)) = v 2
      rw [min_eq_right habs.2, max_eq_right habs.1]
  let E : ℕ → EuclideanSpace ℝ (Fin 3) → X :=
    fun n v => (g_cov n)⁻¹ • e n (clamp n v + shift n)
  have hE_lip : ∀ (n : ℕ) (v w : EuclideanSpace ℝ (Fin 3)), dist (E n v) (E n w) ≤ dist v w := by
    intro n v w
    dsimp only [E]
    rw [(hiso (g_cov n)⁻¹).dist_eq, he n _ _ (hclamp_in n v) (hclamp_in n w), dist_add_right]
    exact hclamp_lip n v w
  have hE_bdd : ∀ n : ℕ, dist (E n 0) o ≤ R_K := by
    intro n
    dsimp only [E]
    have hc0 : clamp n 0 = 0 := hclamp_eq n 0 (by simp; positivity)
    rw [hc0, zero_add, ← (hk_cov n).2, inv_smul_smul]
    exact Metric.mem_closedBall.mp (hK_sub (hk_cov n).1)
  obtain ⟨ψ, E_inf, hψ_mono, hE_lim, _⟩ := extract_1lip_limit_sep 0 o E hE_lip R_K hE_bdd
  have hE_iso : IsFlat 3 E_inf := by
    rw [IsFlat, isometry_iff_dist_eq]
    intro v w
    obtain ⟨N, hN⟩ := exists_nat_gt (max |v 2| |w 2|)
    have hev : (fun k => dist (E (ψ k) v) (E (ψ k) w)) =ᶠ[Filter.atTop] fun _ => dist v w := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun k hk => ?_⟩
      have hψk : (N : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast le_trans hk (hψ_mono.id_le k)
      have hv : |v 2| ≤ (ψ k : ℝ) + 1 := by linarith [le_max_left |v 2| |w 2|]
      have hw : |w 2| ≤ (ψ k : ℝ) + 1 := by linarith [le_max_right |v 2| |w 2|]
      dsimp only [E]
      rw [(hiso (g_cov (ψ k))⁻¹).dist_eq, he (ψ k) _ _ (hclamp_in (ψ k) v) (hclamp_in (ψ k) w),
        dist_add_right, hclamp_eq (ψ k) v hv, hclamp_eq (ψ k) w hw]
    exact tendsto_nhds_unique (((hE_lim v).dist (hE_lim w)).congr' hev) tendsto_const_nhds
  have hle2 : 3 ≤ 2 := hrank 3 E_inf hE_iso
  omega

/-- Uniform bound `Λ > 0` on the distance between parallel 2-flats under a geometric CAT(0)
action `Γ ↷ X` with `HasFlatRankLE X 2`. -/
theorem exists_uniform_parallel_flat_bound {Γ X : Type} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (hIn : RankTwoPublishedInputs) :
    ∃ Λ : ℝ, 0 < Λ ∧
      ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X),
        IsFlat 2 f₁ → IsFlat 2 f₂ →
        (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
        Metric.infDist (f₁ 0) (Set.range f₂) ≤ Λ :=
  exists_uniform_parallel_flat_bound_cocompact hact.1 ⟨hact.2.1, hact.2.2.2⟩ hrank hIn

/-! ### Section 3: Separation Lemma (`lem:rt_separation`) -/

/-- Trivial `MulAction` of `PUnit` on any type, used to invoke `bh99_cm15_line_split` without a
group. -/
private instance : Group PUnit where
  mul _ _ := PUnit.unit
  one := PUnit.unit
  inv _ := PUnit.unit
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel _ := rfl

private instance (X : Type*) : MulAction PUnit X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Core separation estimate from the proof of `lem:rt_separation`: if `F` is a 2-flat in `X`,
`v, w` are non-parallel unit vectors in `ℝ²`, `x` has `d(x, F) ≥ Λ + 2` and lies on a line `ℓ`
parallel to `t ↦ F (t • v)`, and `y` lies on ANY line `m` parallel to `t ↦ F (t • w)`, then
`d(x, y) ≥ 2`. -/
theorem lemma_rt_separation_general {X : Type} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (hIn : RankTwoPublishedInputs)
    {Λ : ℝ}
    (hΛ : ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X),
      IsFlat 2 f₁ → IsFlat 2 f₂ →
      (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
      Metric.infDist (f₁ 0) (Set.range f₂) ≤ Λ)
    (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F)
    (v w : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hnp : ¬ ∃ c : ℝ, v = c • w)
    (x y : X) (hxF : Λ + 2 ≤ Metric.infDist x (Set.range F))
    (ℓ : ℝ → X) (hℓ : IsGeodesicLine ℓ) (hℓ0 : ℓ 0 = x)
    (hℓ_par : ∃ C : ℝ, ∀ t : ℝ, dist (ℓ t) (F (t • v)) ≤ C)
    (m : ℝ → X) (hm : IsGeodesicLine m) (hm0 : m 0 = y)
    (hm_par : ∃ C : ℝ, ∀ t : ℝ, dist (m t) (F (t • w)) ≤ C) :
    2 ≤ dist x y := by
  let o : X := F 0
  let σW : ℝ → X := fun t => F (t • w)
  have hσW : IsGeodesicLine σW := fun s t => by
    dsimp only [σW]
    rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, hw, mul_one, Real.norm_eq_abs]
  let ηW : GeodesicRay o := ⟨fun t => F ((t : ℝ) • w), by simp [o], fun s t => by
    rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, hw, mul_one, Real.norm_eq_abs]⟩
  let ηW' : GeodesicRay o := ⟨fun t => F ((-(t : ℝ)) • w), by simp [o], fun s t => by
    rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, hw, mul_one, Real.norm_eq_abs]
    have : -(s : ℝ) - -(t : ℝ) = -((s : ℝ) - (t : ℝ)) := by ring
    rw [this, abs_neg]⟩
  have hσW_end : LineHasEndpoints σW ηW ηW' :=
    ⟨⟨0, fun t => by simp [σW, ηW]⟩, ⟨0, fun t => by simp [σW, ηW']⟩⟩
  -- Split the parallel set `P_W = ℝ × Z` of `σW`
  obtain ⟨Z, z₀, hz₀, P_emb, _, _, hZ_conv, hP0, hPσ, hP_sq, _, _, _, hP_lines⟩ :=
    hIn.parallel_inputs.bh99_cm15_line_split X PUnit o σW ηW ηW' hcat
      (fun _ => isometry_id) hσW hσW_end (fun _ => ⟨⟨0, fun _ => by simp⟩, ⟨0, fun _ => by simp⟩⟩)
  let PW : Set X := Set.range (fun p : ℝ × Z => P_emb p.1 p.2)
  have hPW_ne : PW.Nonempty := ⟨o, ⟨(0, ⟨z₀, hz₀⟩), by dsimp only; rw [hPσ]; simp [σW, o]⟩⟩
  have hPW_closed : IsClosed PW := by
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu hlim
    choose ab hab using hu
    dsimp only at hab
    have hca : CauchySeq (fun n => (ab n).1) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      refine ⟨N, fun i hi j hj => ?_⟩
      have hsq := hP_sq (ab i).1 (ab j).1 (ab i).2 (ab j).2
      rw [hab i, hab j] at hsq
      have hd : dist (u i) (u j) < ε := hN i hi j hj
      rw [Real.dist_eq]
      have hle : |(ab i).1 - (ab j).1| ≤ dist (u i) (u j) := by
        nlinarith [sq_abs ((ab i).1 - (ab j).1), sq_nonneg (dist (ab i).2.1 (ab j).2.1),
          abs_nonneg ((ab i).1 - (ab j).1), dist_nonneg (x := u i) (y := u j)]
      linarith
    have hcb : CauchySeq (fun n => (ab n).2.1) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      refine ⟨N, fun i hi j hj => ?_⟩
      have hsq := hP_sq (ab i).1 (ab j).1 (ab i).2 (ab j).2
      rw [hab i, hab j] at hsq
      have hd : dist (u i) (u j) < ε := hN i hi j hj
      have hle : dist (ab i).2.1 (ab j).2.1 ≤ dist (u i) (u j) := by
        nlinarith [sq_nonneg ((ab i).1 - (ab j).1),
          dist_nonneg (x := (ab i).2.1) (y := (ab j).2.1), dist_nonneg (x := u i) (y := u j)]
      linarith
    obtain ⟨a_lim, ha_lim⟩ := cauchySeq_tendsto_of_complete hca
    obtain ⟨b_lim, hb_lim⟩ := cauchySeq_tendsto_of_complete hcb
    have hb_mem : b_lim ∈ Z := hZ_conv.1.mem_of_tendsto hb_lim (Filter.Eventually.of_forall fun n => (ab n).2.2)
    have hP_lim : Filter.Tendsto (fun n => P_emb (ab n).1 (ab n).2) Filter.atTop
        (nhds (P_emb a_lim ⟨b_lim, hb_mem⟩)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha_lim (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hb_lim (ε / 2) (by linarith)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hsq := hP_sq (ab n).1 a_lim (ab n).2 ⟨b_lim, hb_mem⟩
      have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
      have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq] at h1
      have hsq_lt : dist (P_emb (ab n).1 (ab n).2) (P_emb a_lim ⟨b_lim, hb_mem⟩) ^ 2 < ε ^ 2 := by
        have ha2 : ((ab n).1 - a_lim) ^ 2 ≤ (ε / 2) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((ab n).1 - a_lim)]
        have hb2 : dist (ab n).2.1 b_lim ^ 2 ≤ (ε / 2) ^ 2 := by
          nlinarith [dist_nonneg (x := (ab n).2.1) (y := b_lim)]
        nlinarith
      nlinarith [dist_nonneg (x := P_emb (ab n).1 (ab n).2) (y := P_emb a_lim ⟨b_lim, hb_mem⟩)]
    have hP_lim' : Filter.Tendsto u Filter.atTop (nhds (P_emb a_lim ⟨b_lim, hb_mem⟩)) := by
      simpa only [hab] using hP_lim
    rw [tendsto_nhds_unique hlim hP_lim']
    exact ⟨(a_lim, ⟨b_lim, hb_mem⟩), rfl⟩
  have hPW_conv : IsClosedConvex PW := by
    refine ⟨hPW_closed, ?_⟩
    rintro _ ⟨⟨s₁, z₁⟩, rfl⟩ _ ⟨⟨s₂, z₂⟩, rfl⟩ γ hγ t ht
    obtain ⟨η, hη⟩ := hcat.1 z₁.1 z₂.1
    let δ : ℝ → X := fun u =>
      if hu : u ∈ Set.Icc (0 : ℝ) 1 then
        P_emb ((1 - u) * s₁ + u * s₂) ⟨η u, hZ_conv.2 z₁.1 z₁.2 z₂.1 z₂.2 η hη u hu⟩
      else P_emb s₁ z₁
    have hδ : IsGeodesicSegment (P_emb s₁ z₁) (P_emb s₂ z₂) δ := by
      refine ⟨by simp [δ, hη.1], by simp [δ, hη.2.1], fun u₁ hu₁ u₂ hu₂ => ?_⟩
      simp only [δ, hu₁, hu₂, ↓reduceDIte]
      have hsq1 := hP_sq ((1 - u₁) * s₁ + u₁ * s₂) ((1 - u₂) * s₁ + u₂ * s₂)
        ⟨η u₁, hZ_conv.2 z₁.1 z₁.2 z₂.1 z₂.2 η hη u₁ hu₁⟩
        ⟨η u₂, hZ_conv.2 z₁.1 z₁.2 z₂.1 z₂.2 η hη u₂ hu₂⟩
      have hsq2 := hP_sq s₁ s₂ z₁ z₂
      rw [hη.2.2 u₁ hu₁ u₂ hu₂] at hsq1
      have hsub : ((1 - u₁) * s₁ + u₁ * s₂) - ((1 - u₂) * s₁ + u₂ * s₂) = (u₁ - u₂) * (s₂ - s₁) := by
        ring
      rw [hsub] at hsq1
      have hsq_eq : dist (P_emb ((1 - u₁) * s₁ + u₁ * s₂)
            ⟨η u₁, hZ_conv.2 z₁.1 z₁.2 z₂.1 z₂.2 η hη u₁ hu₁⟩)
          (P_emb ((1 - u₂) * s₁ + u₂ * s₂)
            ⟨η u₂, hZ_conv.2 z₁.1 z₁.2 z₂.1 z₂.2 η hη u₂ hu₂⟩) ^ 2 =
          (|u₁ - u₂| * dist (P_emb s₁ z₁) (P_emb s₂ z₂)) ^ 2 := by
        rw [mul_pow, hsq2, sq_abs]
        linarith [show ((u₁ - u₂) * (s₂ - s₁)) ^ 2 = (u₁ - u₂) ^ 2 * (s₁ - s₂) ^ 2 by ring,
          show (|u₁ - u₂| * dist z₁.1 z₂.1) ^ 2 = (u₁ - u₂) ^ 2 * dist z₁.1 z₂.1 ^ 2 by
            rw [mul_pow, sq_abs]]
      nlinarith [dist_nonneg (x := P_emb ((1 - u₁) * s₁ + u₁ * s₂)
        ⟨η u₁, hZ_conv.2 z₁.1 z₁.2 z₂.1 z₂.2 η hη u₁ hu₁⟩)
        (y := P_emb ((1 - u₂) * s₁ + u₂ * s₂)
        ⟨η u₂, hZ_conv.2 z₁.1 z₁.2 z₂.1 z₂.2 η hη u₂ hu₂⟩),
        mul_nonneg (abs_nonneg (u₁ - u₂)) (dist_nonneg (x := P_emb s₁ z₁) (y := P_emb s₂ z₂))]
    rw [Boundary.seg_unique hcat hγ hδ ht]
    simp only [δ, ht, ↓reduceDIte]
    exact ⟨((1 - t) * s₁ + t * s₂, ⟨η t, hZ_conv.2 z₁.1 z₁.2 z₂.1 z₂.2 η hη t ht⟩), rfl⟩
  -- `y ∈ PW` since `m` is parallel to `σW`
  have hy_PW : y ∈ PW := by
    rcases hm_par with ⟨Cm, hCm⟩
    have hm_end : LineHasEndpoints m ηW ηW' :=
      ⟨⟨Cm, fun t => hCm (t : ℝ)⟩, ⟨Cm, fun t => hCm (-(t : ℝ))⟩⟩
    obtain ⟨zm, tm, htm⟩ := hP_lines m hm hm_end
    refine ⟨(0 + tm, zm), ?_⟩
    dsimp only
    rw [← htm 0, hm0]
  -- Product coordinates of `F` inside `PW = ℝ × Z`
  let w_perp : EuclideanSpace ℝ (Fin 2) := orthoUnit2 w
  have hw_perp : ‖w_perp‖ = 1 := orthoUnit2_norm hw
  have hF_coord : ∀ r : ℝ, ∃ z : Z, ∀ s : ℝ, F (s • w + r • w_perp) = P_emb s z := by
    intro r
    let τ : ℝ → X := fun s => F (s • w + r • w_perp)
    have hτ : IsGeodesicLine τ := fun s₁ s₂ => by
      dsimp only [τ]
      rw [hF.dist_eq, dist_eq_norm]
      have hsub : (s₁ • w + r • w_perp) - (s₂ • w + r • w_perp) = (s₁ - s₂) • w := by module
      rw [hsub, norm_smul, hw, mul_one, Real.norm_eq_abs]
    have hτ_end : LineHasEndpoints τ ηW ηW' := by
      have hdist : ∀ s : ℝ, dist (τ s) (F (s • w)) = |r| := fun s => by
        dsimp only [τ]
        rw [hF.dist_eq, dist_eq_norm]
        have hsub : (s • w + r • w_perp) - s • w = r • w_perp := by module
        rw [hsub, norm_smul, hw_perp, mul_one, Real.norm_eq_abs]
      exact ⟨⟨|r|, fun t => (hdist (t : ℝ)).le⟩, ⟨|r|, fun t => (hdist (-(t : ℝ))).le⟩⟩
    obtain ⟨z, t₀, hz_eq⟩ := hP_lines τ hτ hτ_end
    -- Show `t₀ = 0` by comparing `dist (τ s) (F 0) ^ 2` for `s = 0, 1, -1`
    have hsq_s : ∀ s : ℝ, (s + t₀) ^ 2 + dist z.1 z₀ ^ 2 = s ^ 2 + r ^ 2 := fun s => by
      have h1 : dist (P_emb (s + t₀) z) (P_emb 0 ⟨z₀, hz₀⟩) ^ 2 = (s + t₀) ^ 2 + dist z.1 z₀ ^ 2 := by
        simpa using hP_sq (s + t₀) 0 z ⟨z₀, hz₀⟩
      have h2 : P_emb (s + t₀) z = F (s • w + r • w_perp) := (hz_eq s).symm
      have h3 : P_emb 0 ⟨z₀, hz₀⟩ = F 0 := by rw [hPσ]; simp [σW]
      rw [h2, h3, hF.dist_eq, dist_zero_right] at h1
      have h4 : ‖s • w + r • w_perp‖ ^ 2 = s ^ 2 + r ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hw, hw_perp, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          orthoUnit2_inner]
        ring
      linarith
    have ht₀ : t₀ = 0 := by
      have h1 := hsq_s 1
      have hm1 := hsq_s (-1)
      linarith
    subst ht₀
    exact ⟨z, fun s => by simpa using hz_eq s⟩
  choose zF hzF using hF_coord
  have hF_in_PW : ∀ u : EuclideanSpace ℝ (Fin 2), F u ∈ PW := fun u => by
    rw [euclid2_orthonormal_decomp hw u]
    exact ⟨(inner ℝ u w, zF (inner ℝ u w_perp)), (hzF _ _).symm⟩
  -- Project `ℓ` to `PW`
  rcases hℓ_par with ⟨Cℓ, hCℓ⟩
  have hℓ_bdd_PW : ∀ t : ℝ, Metric.infDist (ℓ t) PW ≤ Cℓ := fun t =>
    (Metric.infDist_le_dist_of_mem (hF_in_PW (t • v))).trans (hCℓ t)
  obtain ⟨hℓ_const_PW, hℓ'_line⟩ := proj_line_of_bdd_dist hcat hPW_conv hPW_ne hℓ hℓ_bdd_PW
  let ℓ' : ℝ → X := fun t => nearestProj hPW_conv.1 hPW_ne (ℓ t)
  set D := Metric.infDist (ℓ 0) PW
  have hℓ'_dist_D : ∀ t : ℝ, dist (ℓ t) (ℓ' t) = D := fun t => by
    rw [dist_nearestProj_eq_infDist hPW_conv.1 hPW_ne (ℓ t), hℓ_const_PW t]
  have hℓ'_mem : ∀ t : ℝ, ℓ' t ∈ PW := fun t => nearestProj_mem hPW_conv.1 hPW_ne (ℓ t)
  choose αζ hαζ using hℓ'_mem
  let α : ℝ → ℝ := fun t => (αζ t).1
  let ζ : ℝ → Z := fun t => (αζ t).2
  have hℓ'_eq : ∀ t : ℝ, ℓ' t = P_emb (α t) (ζ t) := fun t => (hαζ t).symm
  -- Determine `α` (affine with slope `a = ⟪v, w⟫`) and `ζ` (constant-speed `|b|` line in `Z`)
  let a : ℝ := inner ℝ v w
  let b : ℝ := inner ℝ v w_perp
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    have h1 := euclid2_orthonormal_norm_sq hw v
    rw [hv, one_pow] at h1
    exact h1.symm
  have hb_ne : b ≠ 0 := euclid2_nonparallel_inner_ortho_ne_zero hw hnp
  have hF_tv : ∀ t : ℝ, F (t • v) = P_emb (t * a) (zF (t * b)) := fun t => by
    have h1 : t • v = (t * a) • w + (t * b) • w_perp := by
      conv_lhs => rw [euclid2_orthonormal_decomp hw v]
      rw [smul_add, smul_smul, smul_smul]
    rw [h1, hzF]
  have hℓ'_near_F : ∀ t : ℝ, dist (ℓ' t) (F (t • v)) ≤ D + Cℓ := fun t => by
    have ht := dist_triangle (ℓ' t) (ℓ t) (F (t • v))
    rw [dist_comm (ℓ' t) (ℓ t), hℓ'_dist_D t] at ht
    linarith [hCℓ t]
  have hα_near : ∀ t : ℝ, |α t - t * a| ≤ D + Cℓ := fun t => by
    have hsq := hP_sq (α t) (t * a) (ζ t) (zF (t * b))
    rw [← hℓ'_eq t, ← hF_tv t] at hsq
    have hd := hℓ'_near_F t
    nlinarith [sq_abs (α t - t * a), sq_nonneg (dist (ζ t).1 (zF (t * b)).1),
      abs_nonneg (α t - t * a), dist_nonneg (x := ℓ' t) (y := F (t • v))]
  have hζ_near : ∀ t : ℝ, dist (ζ t).1 (zF (t * b)).1 ≤ D + Cℓ := fun t => by
    have hsq := hP_sq (α t) (t * a) (ζ t) (zF (t * b))
    rw [← hℓ'_eq t, ← hF_tv t] at hsq
    have hd := hℓ'_near_F t
    nlinarith [sq_nonneg (α t - t * a),
      dist_nonneg (x := (ζ t).1) (y := (zF (t * b)).1), dist_nonneg (x := ℓ' t) (y := F (t • v))]
  -- Show `α` is affine using geodesic uniqueness in `PW = ℝ × Z`
  have hα_aff : ∀ s₁ s₂ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 →
      α ((1 - u) * s₁ + u * s₂) = (1 - u) * α s₁ + u * α s₂ := by
    intro s₁ s₂ u hu
    let γ : ℝ → X := fun r => ℓ' ((1 - r) * s₁ + r * s₂)
    have hγ : IsGeodesicSegment (ℓ' s₁) (ℓ' s₂) γ := by
      refine ⟨by simp [γ], by simp [γ], fun r₁ _ r₂ _ => ?_⟩
      dsimp only [γ]
      rw [hℓ'_line, hℓ'_line]
      have hsub : ((1 - r₁) * s₁ + r₁ * s₂) - ((1 - r₂) * s₁ + r₂ * s₂) = (r₁ - r₂) * (s₂ - s₁) := by
        ring
      rw [hsub, abs_mul, abs_sub_comm s₂ s₁]
    obtain ⟨η, hη⟩ := hcat.1 (ζ s₁).1 (ζ s₂).1
    let δ : ℝ → X := fun r =>
      if hr : r ∈ Set.Icc (0 : ℝ) 1 then
        P_emb ((1 - r) * α s₁ + r * α s₂) ⟨η r, hZ_conv.2 (ζ s₁).1 (ζ s₁).2 (ζ s₂).1 (ζ s₂).2 η hη r hr⟩
      else ℓ' s₁
    have hδ : IsGeodesicSegment (ℓ' s₁) (ℓ' s₂) δ := by
      refine ⟨by simp [δ, hη.1, hℓ'_eq], by simp [δ, hη.2.1, hℓ'_eq], fun r₁ hr₁ r₂ hr₂ => ?_⟩
      simp only [δ, hr₁, hr₂, ↓reduceDIte]
      have hsq1 := hP_sq ((1 - r₁) * α s₁ + r₁ * α s₂) ((1 - r₂) * α s₁ + r₂ * α s₂)
        ⟨η r₁, hZ_conv.2 _ (ζ s₁).2 _ (ζ s₂).2 η hη r₁ hr₁⟩
        ⟨η r₂, hZ_conv.2 _ (ζ s₁).2 _ (ζ s₂).2 η hη r₂ hr₂⟩
      have hsq2 := hP_sq (α s₁) (α s₂) (ζ s₁) (ζ s₂)
      rw [← hℓ'_eq s₁, ← hℓ'_eq s₂] at hsq2
      rw [hη.2.2 r₁ hr₁ r₂ hr₂] at hsq1
      have hsub : ((1 - r₁) * α s₁ + r₁ * α s₂) - ((1 - r₂) * α s₁ + r₂ * α s₂) =
          (r₁ - r₂) * (α s₂ - α s₁) := by ring
      rw [hsub] at hsq1
      have hsq_eq : dist (P_emb ((1 - r₁) * α s₁ + r₁ * α s₂)
            ⟨η r₁, hZ_conv.2 _ (ζ s₁).2 _ (ζ s₂).2 η hη r₁ hr₁⟩)
          (P_emb ((1 - r₂) * α s₁ + r₂ * α s₂)
            ⟨η r₂, hZ_conv.2 _ (ζ s₁).2 _ (ζ s₂).2 η hη r₂ hr₂⟩) ^ 2 =
          (|r₁ - r₂| * dist (ℓ' s₁) (ℓ' s₂)) ^ 2 := by
        rw [mul_pow, hsq2, sq_abs]
        linarith [show ((r₁ - r₂) * (α s₂ - α s₁)) ^ 2 = (r₁ - r₂) ^ 2 * (α s₁ - α s₂) ^ 2 by ring,
          show (|r₁ - r₂| * dist (ζ s₁).1 (ζ s₂).1) ^ 2 = (r₁ - r₂) ^ 2 * dist (ζ s₁).1 (ζ s₂).1 ^ 2 by
            rw [mul_pow, sq_abs]]
      nlinarith [dist_nonneg (x := P_emb ((1 - r₁) * α s₁ + r₁ * α s₂)
          ⟨η r₁, hZ_conv.2 _ (ζ s₁).2 _ (ζ s₂).2 η hη r₁ hr₁⟩)
        (y := P_emb ((1 - r₂) * α s₁ + r₂ * α s₂)
          ⟨η r₂, hZ_conv.2 _ (ζ s₁).2 _ (ζ s₂).2 η hη r₂ hr₂⟩),
        mul_nonneg (abs_nonneg (r₁ - r₂)) (dist_nonneg (x := ℓ' s₁) (y := ℓ' s₂))]
    have heq := Boundary.seg_unique hcat hγ hδ hu
    dsimp only [γ, δ] at heq
    simp only [hu, ↓reduceDIte] at heq
    rw [hℓ'_eq] at heq
    have hsq0 := hP_sq (α ((1 - u) * s₁ + u * s₂)) ((1 - u) * α s₁ + u * α s₂)
      (ζ ((1 - u) * s₁ + u * s₂)) ⟨η u, hZ_conv.2 _ (ζ s₁).2 _ (ζ s₂).2 η hη u hu⟩
    rw [heq, dist_self, zero_pow (by norm_num)] at hsq0
    have hzero : (α ((1 - u) * s₁ + u * s₂) - ((1 - u) * α s₁ + u * α s₂)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (α ((1 - u) * s₁ + u * s₂) - ((1 - u) * α s₁ + u * α s₂)),
        sq_nonneg (dist (ζ ((1 - u) * s₁ + u * s₂)).1 (η u))]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hα_formula : ∀ t : ℝ, α t = α 0 + t * a := by
    -- First show `α t = α 0 + t * (α 1 - α 0)` for all `t : ℝ`
    have haff1 : ∀ t : ℝ, α t = α 0 + t * (α 1 - α 0) := by
      intro t
      rcases le_total 0 t with ht | ht
      · rcases le_total t 1 with ht1 | ht1
        · have h := hα_aff 0 1 t ⟨ht, ht1⟩
          simp only [mul_zero, zero_add, mul_one] at h; linarith
        · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
          have h := hα_aff 0 t (1 / t) ⟨by positivity, (div_le_one ht_pos).mpr ht1⟩
          have harg : (1 - 1 / t) * 0 + 1 / t * t = 1 := by field_simp [ht_pos.ne']; ring
          rw [harg] at h
          have hmul := congrArg (· * t) h
          have hlhs : ((1 - 1 / t) * α 0 + 1 / t * α t) * t = (t - 1) * α 0 + α t := by
            field_simp [ht_pos.ne']
          linarith
      · have hpos : 0 < 1 - t := by linarith
        have h := hα_aff t 1 ((-t) / (1 - t)) ⟨div_nonneg (by linarith) hpos.le,
          (div_le_one hpos).mpr (by linarith)⟩
        have harg : (1 - (-t) / (1 - t)) * t + (-t) / (1 - t) * 1 = 0 := by
          field_simp [hpos.ne']; ring
        rw [harg] at h
        have hmul := congrArg (· * (1 - t)) h
        have hlhs : ((1 - (-t) / (1 - t)) * α t + (-t) / (1 - t) * α 1) * (1 - t) =
            α t - t * α 1 := by field_simp [hpos.ne']; ring
        linarith
    -- Now `α 1 - α 0 = a` because `|α t - t * a| ≤ D + Cℓ` for all `t`
    have hslope : α 1 - α 0 = a := by
      by_contra hne
      have hpos : 0 < |α 1 - α 0 - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨T, hT⟩ := exists_nat_gt ((|α 0| + D + Cℓ + 1) / |α 1 - α 0 - a|)
      have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
      have hnear := hα_near ((T : ℝ) + 1)
      rw [haff1 ((T : ℝ) + 1)] at hnear
      have heq : α 0 + ((T : ℝ) + 1) * (α 1 - α 0) - ((T : ℝ) + 1) * a =
          α 0 + ((T : ℝ) + 1) * (α 1 - α 0 - a) := by ring
      rw [heq] at hnear
      have htri : ((T : ℝ) + 1) * |α 1 - α 0 - a| - |α 0| ≤
          |α 0 + ((T : ℝ) + 1) * (α 1 - α 0 - a)| := by
        have h1 := abs_sub_abs_le_abs_sub (((T : ℝ) + 1) * (α 1 - α 0 - a)) (-α 0)
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hT_pos,
          add_comm (((T : ℝ) + 1) * (α 1 - α 0 - a))] at h1
        exact h1
      have hgt := (div_lt_iff₀ hpos).mp hT
      have hmul : (T : ℝ) * |α 1 - α 0 - a| ≤ ((T : ℝ) + 1) * |α 1 - α 0 - a| := by nlinarith
      linarith
    intro t
    rw [haff1 t, hslope]
  have hζ_dist : ∀ s₁ s₂ : ℝ, dist (ζ s₁).1 (ζ s₂).1 = |b| * |s₁ - s₂| := by
    intro s₁ s₂
    have hsq := hP_sq (α s₁) (α s₂) (ζ s₁) (ζ s₂)
    rw [← hℓ'_eq s₁, ← hℓ'_eq s₂, hℓ'_line s₁ s₂, hα_formula s₁, hα_formula s₂] at hsq
    have hsub : (α 0 + s₁ * a) - (α 0 + s₂ * a) = (s₁ - s₂) * a := by ring
    rw [hsub, sq_abs] at hsq
    have hsq_eq : dist (ζ s₁).1 (ζ s₂).1 ^ 2 = (|b| * |s₁ - s₂|) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]
      nlinarith
    nlinarith [dist_nonneg (x := (ζ s₁).1) (y := (ζ s₂).1),
      mul_nonneg (abs_nonneg b) (abs_nonneg (s₁ - s₂))]
  -- Construct the parallel 2-flat `F'` containing `ℓ' 0`
  let F' : EuclideanSpace ℝ (Fin 2) → X := fun u =>
    P_emb (inner ℝ u w) (ζ (inner ℝ u w_perp / b))
  have hF'_flat : IsFlat 2 F' := by
    rw [IsFlat, isometry_iff_dist_eq]
    intro u₁ u₂
    dsimp only [F']
    have hsq := hP_sq (inner ℝ u₁ w) (inner ℝ u₂ w)
      (ζ (inner ℝ u₁ w_perp / b)) (ζ (inner ℝ u₂ w_perp / b))
    rw [hζ_dist] at hsq
    have hdiv : |b| * |inner ℝ u₁ w_perp / b - inner ℝ u₂ w_perp / b| =
        |inner ℝ (u₁ - u₂) w_perp| := by
      rw [← sub_div, abs_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hb_ne), inner_sub_left]
    rw [hdiv, sq_abs] at hsq
    have h1 : inner ℝ u₁ w - inner ℝ u₂ w = inner ℝ (u₁ - u₂) w := (inner_sub_left _ _ _).symm
    rw [h1] at hsq
    have hnorm := euclid2_orthonormal_norm_sq hw (u₁ - u₂)
    rw [← dist_eq_norm] at hnorm
    have hsq_eq : dist (P_emb (inner ℝ u₁ w) (ζ (inner ℝ u₁ w_perp / b)))
        (P_emb (inner ℝ u₂ w) (ζ (inner ℝ u₂ w_perp / b))) ^ 2 = dist u₁ u₂ ^ 2 := by
      linarith
    nlinarith [dist_nonneg (x := P_emb (inner ℝ u₁ w) (ζ (inner ℝ u₁ w_perp / b)))
      (y := P_emb (inner ℝ u₂ w) (ζ (inner ℝ u₂ w_perp / b))), dist_nonneg (x := u₁) (y := u₂)]
  have hF'_par : ∀ u : EuclideanSpace ℝ (Fin 2), dist (F' u) (F u) ≤ D + Cℓ := by
    intro u
    dsimp only [F']
    conv_rhs => skip
    have hFu : F u = P_emb (inner ℝ u w) (zF (inner ℝ u w_perp)) := by
      conv_lhs => rw [euclid2_orthonormal_decomp hw u]
      exact hzF (inner ℝ u w_perp) (inner ℝ u w)
    rw [hFu]
    have hsq := hP_sq (inner ℝ u w) (inner ℝ u w)
      (ζ (inner ℝ u w_perp / b)) (zF (inner ℝ u w_perp))
    rw [sub_self, zero_pow (by norm_num), zero_add] at hsq
    have hcancel : (inner ℝ u w_perp / b) * b = inner ℝ u w_perp := div_mul_cancel₀ _ hb_ne
    have hnear := hζ_near (inner ℝ u w_perp / b)
    rw [hcancel] at hnear
    have heq : dist (P_emb (inner ℝ u w) (ζ (inner ℝ u w_perp / b)))
        (P_emb (inner ℝ u w) (zF (inner ℝ u w_perp))) =
        dist (ζ (inner ℝ u w_perp / b)).1 (zF (inner ℝ u w_perp)).1 := by
      nlinarith [dist_nonneg (x := P_emb (inner ℝ u w) (ζ (inner ℝ u w_perp / b)))
        (y := P_emb (inner ℝ u w) (zF (inner ℝ u w_perp))),
        dist_nonneg (x := (ζ (inner ℝ u w_perp / b)).1) (y := (zF (inner ℝ u w_perp)).1)]
    rw [heq]
    exact hnear
  -- Shift `F'` and `F` by `u₀ := (α 0) • w` so `F' u₀ = ℓ' 0`
  let u₀ : EuclideanSpace ℝ (Fin 2) := (α 0) • w
  let F'_shift : EuclideanSpace ℝ (Fin 2) → X := fun u => F' (u + u₀)
  let F_shift : EuclideanSpace ℝ (Fin 2) → X := fun u => F (u + u₀)
  have hF'_shift_flat : IsFlat 2 F'_shift :=
    hF'_flat.comp (isometry_iff_dist_eq.mpr fun u₁ u₂ => dist_add_right u₁ u₂ u₀)
  have hF_shift_flat : IsFlat 2 F_shift :=
    hF.comp (isometry_iff_dist_eq.mpr fun u₁ u₂ => dist_add_right u₁ u₂ u₀)
  have hrange_shift : Set.range F_shift = Set.range F := by
    ext z; constructor
    · rintro ⟨u, rfl⟩; exact ⟨u + u₀, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u - u₀, by simp [F_shift]⟩
  have hF'_shift_0 : F'_shift 0 = ℓ' 0 := by
    simp only [F'_shift, F', u₀, w_perp, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hw,
      one_pow, mul_one, orthoUnit2_inner, mul_zero, zero_div, RCLike.conj_to_real, hℓ'_eq 0]
  have hinf_le_Λ : Metric.infDist (ℓ' 0) (Set.range F) ≤ Λ := by
    rw [← hF'_shift_0, ← hrange_shift]
    exact hΛ F'_shift F_shift hF'_shift_flat hF_shift_flat ⟨D + Cℓ, fun u => hF'_par (u + u₀)⟩
  -- Conclude `2 ≤ D = dist x (ℓ' 0) ≤ dist x y`
  have htri_inf : Metric.infDist x (Set.range F) ≤ dist x (ℓ' 0) + Metric.infDist (ℓ' 0) (Set.range F) := by
    rw [add_comm]
    exact Metric.infDist_le_infDist_add_dist
  have hDx : dist x (ℓ' 0) = D := by rw [← hℓ0, hℓ'_dist_D 0]
  have hD_ge : 2 ≤ D := by linarith
  have hD_le_xy : D ≤ dist x y := by
    rw [← hℓ0]
    exact Metric.infDist_le_dist_of_mem hy_PW
  linarith

/-- Lemma `lem:rt_separation`: Let `F` be a flat plane in `X`, `v` and `w` non-parallel unit
directions in `F`, and `x, y` points with `d(x, F) = d(y, F) = Λ + 2`. If `x` lies on a line
parallel to `v` and `y` on a line parallel to `w`, then `d(x, y) ≥ 2`. -/
theorem lemma_rt_separation {X : Type} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (hIn : RankTwoPublishedInputs)
    {Λ : ℝ}
    (hΛ : ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X),
      IsFlat 2 f₁ → IsFlat 2 f₂ →
      (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
      Metric.infDist (f₁ 0) (Set.range f₂) ≤ Λ)
    (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F)
    (v w : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hnp : ¬ ∃ c : ℝ, v = c • w)
    (x y : X)
    (hxF : Metric.infDist x (Set.range F) = Λ + 2)
    (_hyF : Metric.infDist y (Set.range F) = Λ + 2)
    (ℓ : ℝ → X) (hℓ : IsGeodesicLine ℓ) (hℓ0 : ℓ 0 = x)
    (hℓ_par : ∃ C : ℝ, ∀ t : ℝ, dist (ℓ t) (F (t • v)) ≤ C)
    (m : ℝ → X) (hm : IsGeodesicLine m) (hm0 : m 0 = y)
    (hm_par : ∃ C : ℝ, ∀ t : ℝ, dist (m t) (F (t • w)) ≤ C) :
    2 ≤ dist x y :=
  lemma_rt_separation_general hcat hIn hΛ F hF v w hv hw hnp x y hxF.ge ℓ hℓ hℓ0 hℓ_par m hm hm0 hm_par

/-! ### Section 4: Periodic Flat Half-Planes (`prop:rt_period` and `cor:rt_finite`) -/

/-- Polar point `(r cos θ, r sin θ)` in `HalfPlane` for `θ ∈ [0, π]` and `r ≥ 0`. -/
noncomputable def halfPlanePolar (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) (r : NNReal) :
    HalfPlane :=
  ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r : ℝ) * Real.cos θ, (r : ℝ) * Real.sin θ], by
    change 0 ≤ (r : ℝ) * Real.sin θ
    exact mul_nonneg r.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)⟩

/-- Ideal boundary `∂H ⊆ GeodesicRay o` of a flat half-plane `H : HalfPlane → X`:
rays starting at `o` that stay at bounded distance from `Set.range H`. -/
def halfPlaneBoundary {X : Type*} [MetricSpace X] (o : X) (H : HalfPlane → X) :
    Set (GeodesicRay o) :=
  {p : GeodesicRay o | ∃ C : ℝ, ∀ t : NNReal, Metric.infDist (p t) (Set.range H) ≤ C}

/-- Ideal boundary `∂F ⊆ GeodesicRay o` of a 2-flat `F : ℝ² → X`:
rays starting at `o` that stay at bounded distance from `Set.range F`. -/
def flatBoundary {X : Type*} [MetricSpace X] (o : X) (F : EuclideanSpace ℝ (Fin 2) → X) :
    Set (GeodesicRay o) :=
  {p : GeodesicRay o | ∃ C : ℝ, ∀ t : NNReal, Metric.infDist (p t) (Set.range F) ≤ C}

/-- The two ideal endpoints of the boundary line `t ↦ H (t, 0)` of a flat half-plane `H`. -/
def halfPlaneBoundaryEnds {X : Type*} [MetricSpace X] (o : X) (H : HalfPlane → X) :
    Set (GeodesicRay o) :=
  {p : GeodesicRay o |
    (∃ C : ℝ, ∀ t : NNReal,
      dist (p t) (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ), 0], le_rfl⟩) ≤ C) ∨
    (∃ C : ℝ, ∀ t : NNReal,
      dist (p t) (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(t : ℝ), 0], le_rfl⟩) ≤ C)}

/-- A branch point of `∂H`: a point `p ∈ ∂H` that is not an end of the boundary line of `H`
for which there exists a unit-speed Tits geodesic `α : [0, ε] → ∂_T X` (`ε > 0`) with `α 0 = p`
and `α r ∉ ∂H` for all `r ∈ (0, ε]`. -/
def IsHalfPlaneBranchPoint {X : Type*} [MetricSpace X] (o : X) (H : HalfPlane → X)
    (p : GeodesicRay o) : Prop :=
  p ∈ halfPlaneBoundary o H ∧
  p ∉ halfPlaneBoundaryEnds o H ∧
  ∃ (ε : ℝ) (α : ℝ → GeodesicRay o),
    0 < ε ∧ IsTitsGeodesic p (α ε) ε α ∧
    ∀ r ∈ Set.Ioc (0 : ℝ) ε, α r ∉ halfPlaneBoundary o H

/-- A regular point of `∂H`: a point `p ∈ ∂H` admitting a Tits-open neighborhood contained in `∂H`. -/
def IsHalfPlaneRegularPoint {X : Type*} [MetricSpace X] (o : X) (H : HalfPlane → X)
    (p : GeodesicRay o) : Prop :=
  p ∈ halfPlaneBoundary o H ∧
  ∃ r : ℝ, 0 < r ∧ ∀ q : GeodesicRay o, titsAngle p q < r → q ∈ halfPlaneBoundary o H

/-- Geodesic ray inside `H` starting at `H 0` in direction `θ ∈ [0, π]`. -/
noncomputable def halfPlaneOriginRay {X : Type*} [MetricSpace X]
    (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) : GeodesicRay (H ⟨0, le_rfl⟩) where
  toFun t := H (halfPlanePolar θ hθ0 hθpi t)
  map_zero' := by
    congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [halfPlanePolar]
  dist_eq s t := by
    rw [hH.dist_eq]
    change dist (halfPlanePolar θ hθ0 hθpi s).1 (halfPlanePolar θ hθ0 hθpi t).1 = _
    rw [dist_eq_norm]
    have hsq : ‖(halfPlanePolar θ hθ0 hθpi s).1 - (halfPlanePolar θ hθ0 hθpi t).1‖ ^ 2 =
        ((s : ℝ) - (t : ℝ)) ^ 2 := by
      rw [euclid2_norm_sq]
      change ((s : ℝ) * Real.cos θ - (t : ℝ) * Real.cos θ) ^ 2 +
        ((s : ℝ) * Real.sin θ - (t : ℝ) * Real.sin θ) ^ 2 = _
      have hsc := Real.sin_sq_add_cos_sq θ
      calc ((s : ℝ) * Real.cos θ - (t : ℝ) * Real.cos θ) ^ 2 +
            ((s : ℝ) * Real.sin θ - (t : ℝ) * Real.sin θ) ^ 2
          = ((s : ℝ) - (t : ℝ)) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = ((s : ℝ) - (t : ℝ)) ^ 2 := by rw [hsc, mul_one]
    have hsq2 : ‖(halfPlanePolar θ hθ0 hθpi s).1 - (halfPlanePolar θ hθ0 hθpi t).1‖ ^ 2 =
        |(s : ℝ) - (t : ℝ)| ^ 2 := by rw [hsq, sq_abs]
    nlinarith [norm_nonneg ((halfPlanePolar θ hθ0 hθpi s).1 - (halfPlanePolar θ hθ0 hθpi t).1),
      abs_nonneg ((s : ℝ) - (t : ℝ))]

/-- Ideal boundary ray of `H` in direction `θ ∈ [0, π]` based at an arbitrary point `o : X`. -/
noncomputable def halfPlaneRay {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) : GeodesicRay o :=
  rayChangeBase hcat (H ⟨0, le_rfl⟩) o (halfPlaneOriginRay H hH θ hθ0 hθpi)

lemma dist_halfPlanePolar_eq (θ₁ : ℝ) (h₁0 : 0 ≤ θ₁) (h₁pi : θ₁ ≤ Real.pi)
    (θ₂ : ℝ) (h₂0 : 0 ≤ θ₂) (h₂pi : θ₂ ≤ Real.pi) (t : NNReal) :
    dist (halfPlanePolar θ₁ h₁0 h₁pi t) (halfPlanePolar θ₂ h₂0 h₂pi t) =
      2 * (t : ℝ) * Real.sin (|θ₁ - θ₂| / 2) := by
  change dist (halfPlanePolar θ₁ h₁0 h₁pi t).1 (halfPlanePolar θ₂ h₂0 h₂pi t).1 = _
  rw [dist_eq_norm]
  have hsq : ‖(halfPlanePolar θ₁ h₁0 h₁pi t).1 - (halfPlanePolar θ₂ h₂0 h₂pi t).1‖ ^ 2 =
      (2 * (t : ℝ) * Real.sin (|θ₁ - θ₂| / 2)) ^ 2 := by
    rw [euclid2_norm_sq]
    change ((t : ℝ) * Real.cos θ₁ - (t : ℝ) * Real.cos θ₂) ^ 2 +
      ((t : ℝ) * Real.sin θ₁ - (t : ℝ) * Real.sin θ₂) ^ 2 = _
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    have hsub := Real.cos_sub θ₁ θ₂
    have hhalf : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have h2m : θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) := by ring
      conv_lhs => rw [h2m, Real.cos_two_mul']
      have hsc := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      linarith
    have hsin_abs : Real.sin (|θ₁ - θ₂| / 2) ^ 2 = Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      rcases le_total 0 (θ₁ - θ₂) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    rw [mul_pow, hsin_abs]
    nlinarith
  have habs_le : |θ₁ - θ₂| / 2 ≤ Real.pi / 2 := by
    have : |θ₁ - θ₂| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsin_nn : 0 ≤ Real.sin (|θ₁ - θ₂| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  nlinarith [norm_nonneg ((halfPlanePolar θ₁ h₁0 h₁pi t).1 - (halfPlanePolar θ₂ h₂0 h₂pi t).1),
    mul_nonneg (show 0 ≤ 2 * (t : ℝ) by positivity) hsin_nn]

lemma titsAngle_halfPlaneOriginRay {X : Type*} [MetricSpace X]
    (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    (θ₁ : ℝ) (h₁0 : 0 ≤ θ₁) (h₁pi : θ₁ ≤ Real.pi)
    (θ₂ : ℝ) (h₂0 : 0 ≤ θ₂) (h₂pi : θ₂ ≤ Real.pi) :
    titsAngle (halfPlaneOriginRay H hH θ₁ h₁0 h₁pi) (halfPlaneOriginRay H hH θ₂ h₂0 h₂pi) =
      |θ₁ - θ₂| := by
  unfold titsAngle
  have hfun : (fun t : Set.Ioi (0 : ℝ) =>
      dist (halfPlaneOriginRay H hH θ₁ h₁0 h₁pi ⟨t.1, t.2.le⟩)
           (halfPlaneOriginRay H hH θ₂ h₂0 h₂pi ⟨t.1, t.2.le⟩) / (2 * t.1)) =
      fun _ => Real.sin (|θ₁ - θ₂| / 2) := by
    ext t
    change dist (H (halfPlanePolar θ₁ h₁0 h₁pi ⟨t.1, t.2.le⟩))
      (H (halfPlanePolar θ₂ h₂0 h₂pi ⟨t.1, t.2.le⟩)) / (2 * t.1) = _
    rw [hH.dist_eq, dist_halfPlanePolar_eq θ₁ h₁0 h₁pi θ₂ h₂0 h₂pi ⟨t.1, t.2.le⟩]
    have htpos : (0 : ℝ) < 2 * t.1 := by have : 0 < t.1 := t.2; linarith
    change (2 * t.1 * Real.sin (|θ₁ - θ₂| / 2)) / (2 * t.1) = _
    exact mul_div_cancel_left₀ _ htpos.ne'
  rw [hfun]
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  rw [ciSup_const]
  have habs_le : |θ₁ - θ₂| / 2 ≤ Real.pi / 2 := by
    have : |θ₁ - θ₂| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rw [Real.arcsin_sin (by linarith [abs_nonneg (θ₁ - θ₂), Real.pi_pos]) habs_le]
  ring

lemma titsAngle_halfPlaneRay {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    (θ₁ : ℝ) (h₁0 : 0 ≤ θ₁) (h₁pi : θ₁ ≤ Real.pi)
    (θ₂ : ℝ) (h₂0 : 0 ≤ θ₂) (h₂pi : θ₂ ≤ Real.pi) :
    titsAngle (halfPlaneRay hcat o H hH θ₁ h₁0 h₁pi) (halfPlaneRay hcat o H hH θ₂ h₂0 h₂pi) =
      |θ₁ - θ₂| := by
  unfold halfPlaneRay
  rw [titsAngle_rayChangeBase]
  exact titsAngle_halfPlaneOriginRay H hH θ₁ h₁0 h₁pi θ₂ h₂0 h₂pi

lemma mem_halfPlaneBoundary_iff {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) (H : HalfPlane → X) (hH : IsFlatHalfPlane H) (p : GeodesicRay o) :
    p ∈ halfPlaneBoundary o H ↔
      ∃ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi), p = halfPlaneRay hcat o H hH θ hθ0 hθpi := by
  constructor
  · rintro ⟨C, hC⟩
    let oH := H ⟨0, le_rfl⟩
    let p' : GeodesicRay oH := rayChangeBase hcat o oH p
    have hH_conv := isClosedConvex_range_halfPlane hcat hH
    have hH_ne : (Set.range H).Nonempty := ⟨oH, ⟨⟨0, le_rfl⟩, rfl⟩⟩
    let f : ℝ → ℝ := fun t => Metric.infDist (p' (Real.toNNReal t)) (Set.range H)
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      rw [Real.toNNReal_zero, p'.map_zero']
      exact Metric.infDist_zero_of_mem ⟨⟨0, le_rfl⟩, rfl⟩
    have hf_conv : ∀ a ≥ 0, ∀ b ≥ 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        f ((1 - u) * a + u * b) ≤ (1 - u) * f a + u * f b := by
      intro a ha b hb u hu
      let γ : ℝ → X := fun s => p' (Real.toNNReal ((1 - s) * a + s * b))
      have hγ : IsGeodesicSegment (p' (Real.toNNReal a)) (p' (Real.toNNReal b)) γ := by
        refine ⟨by simp [γ], by simp [γ], fun s₁ hs₁ s₂ hs₂ => ?_⟩
        dsimp only [γ]
        rw [p'.dist_eq, p'.dist_eq]
        have hnn1 : 0 ≤ (1 - s₁) * a + s₁ * b :=
          add_nonneg (mul_nonneg (by linarith [hs₁.2]) ha) (mul_nonneg hs₁.1 hb)
        have hnn2 : 0 ≤ (1 - s₂) * a + s₂ * b :=
          add_nonneg (mul_nonneg (by linarith [hs₂.2]) ha) (mul_nonneg hs₂.1 hb)
        rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2,
          Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]
        have hsub : ((1 - s₁) * a + s₁ * b) - ((1 - s₂) * a + s₂ * b) = (s₁ - s₂) * (b - a) := by ring
        rw [hsub, abs_mul, abs_sub_comm b a]
      exact infDist_geodesic_convex hcat hH_conv hH_ne hγ hu
    have hf_bdd : ∀ t ≥ 0, f t ≤ C + dist oH o := by
      intro t _
      have h1 : Metric.infDist (p' (Real.toNNReal t)) (Set.range H) ≤
          Metric.infDist (p (Real.toNNReal t)) (Set.range H) +
          dist (p' (Real.toNNReal t)) (p (Real.toNNReal t)) := Metric.infDist_le_infDist_add_dist
      have h2 := hC (Real.toNNReal t)
      have h3 := dist_rayChangeBase_le hcat o oH p (Real.toNNReal t)
      change Metric.infDist (p' (Real.toNNReal t)) (Set.range H) ≤ C + dist oH o
      linarith
    have hp'_in : ∀ t : NNReal, p' t ∈ Set.range H := by
      intro t
      have h0 : f (t : ℝ) = 0 :=
        convex_zero_bounded_eq_zero hf0 (fun _ _ => Metric.infDist_nonneg) hf_conv hf_bdd t.coe_nonneg
      dsimp only [f] at h0
      rw [Real.toNNReal_coe] at h0
      exact (hH_conv.1.mem_iff_infDist_zero hH_ne).mpr h0
    choose v hv using hp'_in
    have hv0 : v 0 = ⟨0, le_rfl⟩ := hH.injective (by rw [hv 0, p'.map_zero'])
    let rE : GeodesicRay (0 : EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun t => (v t).1
        map_zero' := by rw [hv0]
        dist_eq := fun s t => by
          have h1 := p'.dist_eq s t
          rw [← hv s, ← hv t, hH.dist_eq] at h1
          exact h1 }
    obtain ⟨hr1_norm, hr_lin⟩ := euclid2_ray_linear rE
    have hsq1 : (v 1).1 0 ^ 2 + (v 1).1 1 ^ 2 = 1 := by
      have h := euclid2_norm_sq (v 1).1
      change ‖rE 1‖ ^ 2 = _ at h
      rw [hr1_norm, one_pow] at h
      exact h.symm
    have hx_le : -1 ≤ (v 1).1 0 ∧ (v 1).1 0 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg ((v 1).1 1)]
    let θ : ℝ := Real.arccos ((v 1).1 0)
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
    have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
    have hcos : Real.cos θ = (v 1).1 0 := Real.cos_arccos hx_le.1 hx_le.2
    have hsin : Real.sin θ = (v 1).1 1 := by
      have h1 : Real.sin θ ^ 2 = (v 1).1 1 ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        rw [hcos] at this; linarith
      have h2 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
      have h3 : 0 ≤ (v 1).1 1 := (v 1).2
      nlinarith
    have hp'_eq : p' = halfPlaneOriginRay H hH θ hθ0 hθpi := by
      ext t
      change p' t = H (halfPlanePolar θ hθ0 hθpi t)
      rw [← hv t]
      congr 1; apply Subtype.ext; ext i
      have hlin := hr_lin t
      change (v t).1 = (t : ℝ) • (v 1).1 at hlin
      rw [hlin]
      fin_cases i
      · change ((t : ℝ) • (v 1).1) 0 = (t : ℝ) * Real.cos θ
        rw [PiLp.smul_apply, smul_eq_mul, hcos]
      · change ((t : ℝ) • (v 1).1) 1 = (t : ℝ) * Real.sin θ
        rw [PiLp.smul_apply, smul_eq_mul, hsin]
    refine ⟨θ, hθ0, hθpi, ?_⟩
    unfold halfPlaneRay
    rw [← hp'_eq]
    exact ((rayChangeBase hcat o oH).left_inv p).symm
  · rintro ⟨θ, hθ0, hθpi, rfl⟩
    refine ⟨dist o (H ⟨0, le_rfl⟩), fun t => ?_⟩
    calc Metric.infDist (halfPlaneRay hcat o H hH θ hθ0 hθpi t) (Set.range H)
        ≤ dist (halfPlaneRay hcat o H hH θ hθ0 hθpi t) (H (halfPlanePolar θ hθ0 hθpi t)) :=
          Metric.infDist_le_dist_of_mem ⟨halfPlanePolar θ hθ0 hθpi t, rfl⟩
      _ ≤ dist o (H ⟨0, le_rfl⟩) :=
          dist_rayChangeBaseFun_le hcat (H ⟨0, le_rfl⟩) o (halfPlaneOriginRay H hH θ hθ0 hθpi) t

lemma mem_halfPlaneBoundaryEnds_iff {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) (H : HalfPlane → X) (hH : IsFlatHalfPlane H) (p : GeodesicRay o) :
    p ∈ halfPlaneBoundaryEnds o H ↔
      p = halfPlaneRay hcat o H hH 0 le_rfl Real.pi_pos.le ∨
      p = halfPlaneRay hcat o H hH Real.pi Real.pi_pos.le le_rfl := by
  have h0_eq : ∀ t : NNReal,
      halfPlanePolar 0 le_rfl Real.pi_pos.le t =
      ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ), 0], le_rfl⟩ := fun t => by
    apply Subtype.ext; ext i; fin_cases i <;> simp [halfPlanePolar]
  have hpi_eq : ∀ t : NNReal,
      halfPlanePolar Real.pi Real.pi_pos.le le_rfl t =
      ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(t : ℝ), 0], le_rfl⟩ := fun t => by
    apply Subtype.ext; ext i; fin_cases i <;> simp [halfPlanePolar]
  constructor
  · rintro (⟨C, hC⟩ | ⟨C, hC⟩)
    · left
      refine rayChangeBaseFun_unique hcat ⟨C, fun t => ?_⟩
      simpa [halfPlaneOriginRay, h0_eq t] using hC t
    · right
      refine rayChangeBaseFun_unique hcat ⟨C, fun t => ?_⟩
      simpa [halfPlaneOriginRay, hpi_eq t] using hC t
  · rintro (rfl | rfl)
    · left
      refine ⟨dist o (H ⟨0, le_rfl⟩), fun t => ?_⟩
      rw [← h0_eq t]
      exact dist_rayChangeBaseFun_le hcat (H ⟨0, le_rfl⟩) o
        (halfPlaneOriginRay H hH 0 le_rfl Real.pi_pos.le) t
    · right
      refine ⟨dist o (H ⟨0, le_rfl⟩), fun t => ?_⟩
      rw [← hpi_eq t]
      exact dist_rayChangeBaseFun_le hcat (H ⟨0, le_rfl⟩) o
        (halfPlaneOriginRay H hH Real.pi Real.pi_pos.le le_rfl) t

lemma rayChangeBase_mem_halfPlaneBoundary {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (H : HalfPlane → X) (p : GeodesicRay o₁) :
    rayChangeBase hcat o₁ o₂ p ∈ halfPlaneBoundary o₂ H ↔ p ∈ halfPlaneBoundary o₁ H := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + dist o₂ o₁, fun t => ?_⟩
    have h1 : Metric.infDist (p t) (Set.range H) ≤
        Metric.infDist (rayChangeBase hcat o₁ o₂ p t) (Set.range H) +
        dist (p t) (rayChangeBase hcat o₁ o₂ p t) := Metric.infDist_le_infDist_add_dist
    have h2 := dist_rayChangeBase_le hcat o₁ o₂ p t
    rw [dist_comm] at h2
    linarith [hC t]
  · rintro ⟨C, hC⟩
    refine ⟨C + dist o₂ o₁, fun t => ?_⟩
    have h1 : Metric.infDist (rayChangeBase hcat o₁ o₂ p t) (Set.range H) ≤
        Metric.infDist (p t) (Set.range H) +
        dist (rayChangeBase hcat o₁ o₂ p t) (p t) := Metric.infDist_le_infDist_add_dist
    have h2 := dist_rayChangeBase_le hcat o₁ o₂ p t
    linarith [hC t]

lemma rayChangeBase_mem_halfPlaneBoundaryEnds {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (H : HalfPlane → X) (p : GeodesicRay o₁) :
    rayChangeBase hcat o₁ o₂ p ∈ halfPlaneBoundaryEnds o₂ H ↔ p ∈ halfPlaneBoundaryEnds o₁ H := by
  constructor
  · rintro (⟨C, hC⟩ | ⟨C, hC⟩)
    · left; refine ⟨C + dist o₂ o₁, fun t => ?_⟩
      have h1 := dist_rayChangeBase_le hcat o₁ o₂ p t
      have h2 := hC t
      rw [dist_comm] at h1
      linarith [dist_triangle (p t) (rayChangeBase hcat o₁ o₂ p t)
        (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ), 0], le_rfl⟩)]
    · right; refine ⟨C + dist o₂ o₁, fun t => ?_⟩
      have h1 := dist_rayChangeBase_le hcat o₁ o₂ p t
      have h2 := hC t
      rw [dist_comm] at h1
      linarith [dist_triangle (p t) (rayChangeBase hcat o₁ o₂ p t)
        (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(t : ℝ), 0], le_rfl⟩)]
  · rintro (⟨C, hC⟩ | ⟨C, hC⟩)
    · left; refine ⟨C + dist o₂ o₁, fun t => ?_⟩
      have h1 := dist_rayChangeBase_le hcat o₁ o₂ p t
      have h2 := hC t
      linarith [dist_triangle (rayChangeBase hcat o₁ o₂ p t) (p t)
        (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ), 0], le_rfl⟩)]
    · right; refine ⟨C + dist o₂ o₁, fun t => ?_⟩
      have h1 := dist_rayChangeBase_le hcat o₁ o₂ p t
      have h2 := hC t
      linarith [dist_triangle (rayChangeBase hcat o₁ o₂ p t) (p t)
        (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(t : ℝ), 0], le_rfl⟩)]

lemma rayChangeBase_isBranchPoint {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (H : HalfPlane → X) (p : GeodesicRay o₁) :
    IsHalfPlaneBranchPoint o₂ H (rayChangeBase hcat o₁ o₂ p) ↔ IsHalfPlaneBranchPoint o₁ H p := by
  let e := rayChangeBase hcat o₁ o₂
  constructor
  · rintro ⟨hmem, hne, ε, α, hε, hgeo, hout⟩
    refine ⟨(rayChangeBase_mem_halfPlaneBoundary hcat o₁ o₂ H p).mp hmem,
      fun h => hne ((rayChangeBase_mem_halfPlaneBoundaryEnds hcat o₁ o₂ H p).mpr h),
      ε, fun r => e.symm (α r), hε, ?_, ?_⟩
    · refine ⟨hgeo.1, by dsimp only; rw [hgeo.2.1]; exact e.symm_apply_apply p, rfl, fun s hs t ht => ?_⟩
      change titsDist (rayChangeBase hcat o₂ o₁ (α s)) (rayChangeBase hcat o₂ o₁ (α t)) = _
      rw [titsDist_rayChangeBase]
      exact hgeo.2.2.2 s hs t ht
    · intro r hr hmem'
      apply hout r hr
      have h1 := (rayChangeBase_mem_halfPlaneBoundary hcat o₁ o₂ H (e.symm (α r))).mpr hmem'
      simpa [e] using h1
  · rintro ⟨hmem, hne, ε, α, hε, hgeo, hout⟩
    refine ⟨(rayChangeBase_mem_halfPlaneBoundary hcat o₁ o₂ H p).mpr hmem,
      fun h => hne ((rayChangeBase_mem_halfPlaneBoundaryEnds hcat o₁ o₂ H p).mp h),
      ε, fun r => e (α r), hε, ?_, ?_⟩
    · refine ⟨hgeo.1, by dsimp only; rw [hgeo.2.1], rfl, fun s hs t ht => ?_⟩
      rw [titsDist_rayChangeBase]
      exact hgeo.2.2.2 s hs t ht
    · intro r hr hmem'
      exact hout r hr ((rayChangeBase_mem_halfPlaneBoundary hcat o₁ o₂ H (α r)).mp hmem')

lemma rayChangeBase_isRegularPoint {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o₁ o₂ : X) (H : HalfPlane → X) (p : GeodesicRay o₁) :
    IsHalfPlaneRegularPoint o₂ H (rayChangeBase hcat o₁ o₂ p) ↔ IsHalfPlaneRegularPoint o₁ H p := by
  let e := rayChangeBase hcat o₁ o₂
  constructor
  · rintro ⟨hmem, r, hr, hnbhd⟩
    refine ⟨(rayChangeBase_mem_halfPlaneBoundary hcat o₁ o₂ H p).mp hmem, r, hr, fun q hq => ?_⟩
    have hq' : titsAngle (e p) (e q) < r := by rwa [titsAngle_rayChangeBase]
    exact (rayChangeBase_mem_halfPlaneBoundary hcat o₁ o₂ H q).mp (hnbhd (e q) hq')
  · rintro ⟨hmem, r, hr, hnbhd⟩
    refine ⟨(rayChangeBase_mem_halfPlaneBoundary hcat o₁ o₂ H p).mpr hmem, r, hr, fun q hq => ?_⟩
    have hq' : titsAngle p (e.symm q) < r := by
      have h1 : titsAngle (e p) (e (e.symm q)) < r := by simpa [e] using hq
      rwa [titsAngle_rayChangeBase] at h1
    have h1 := (rayChangeBase_mem_halfPlaneBoundary hcat o₁ o₂ H (e.symm q)).mpr (hnbhd (e.symm q) hq')
    simpa [e] using h1

lemma isClosed_halfPlaneBoundary_tits {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    {ξ : ℕ → GeodesicRay o} {p : GeodesicRay o}
    (hξ : ∀ n, ξ n ∈ halfPlaneBoundary o H)
    (hlim : Filter.Tendsto (fun n => titsAngle (ξ n) p) Filter.atTop (nhds 0)) :
    p ∈ halfPlaneBoundary o H := by
  have hex : ∀ n, ∃ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) Real.pi ∧
      ∀ (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi), ξ n = halfPlaneRay hcat o H hH θ h0 hpi := by
    intro n
    obtain ⟨θ, h0, hpi, heq⟩ := (mem_halfPlaneBoundary_iff hcat o H hH (ξ n)).mp (hξ n)
    exact ⟨θ, ⟨h0, hpi⟩, fun _ _ => heq⟩
  choose θ hθ_mem hθ_eq using hex
  obtain ⟨θ₀, hθ₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hθ_mem
  have hp_eq : p = halfPlaneRay hcat o H hH θ₀ hθ₀_mem.1 hθ₀_mem.2 := by
    ext t
    have hlim1 : Filter.Tendsto (fun n => ξ (φ n) t) Filter.atTop (nhds (p t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim.comp hφ_mono.tendsto_atTop)
        (ε / ((t : ℝ) + 1)) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      dsimp only [Function.comp_apply] at h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Boundary.titsAngle_nonneg _ _)] at h1
      have h2 := dist_rays_le_mul_titsAngle (ξ (φ n)) p t
      rcases eq_or_lt_of_le t.coe_nonneg with ht0 | htpos
      · have ht' : t = 0 := by ext; exact ht0.symm
        subst ht'; simp [(ξ (φ n)).map_zero', p.map_zero', hε]
      · have h3 : (t : ℝ) * titsAngle (ξ (φ n)) p < (t : ℝ) * (ε / ((t : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left h1 htpos
        have h4 : (t : ℝ) * (ε / ((t : ℝ) + 1)) ≤ ε := by
          have : (t : ℝ) / ((t : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc (t : ℝ) * (ε / ((t : ℝ) + 1)) = ((t : ℝ) / ((t : ℝ) + 1)) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right this hε.le
            _ = ε := one_mul _
        linarith
    have hlim2 : Filter.Tendsto (fun n => ξ (φ n) t) Filter.atTop
        (nhds (halfPlaneRay hcat o H hH θ₀ hθ₀_mem.1 hθ₀_mem.2 t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / ((t : ℝ) + 1)) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq] at h1
      have h2 : dist (ξ (φ n) t) (halfPlaneRay hcat o H hH θ₀ hθ₀_mem.1 hθ₀_mem.2 t) ≤
          (t : ℝ) * |θ (φ n) - θ₀| := by
        have h := dist_rays_le_mul_titsAngle (ξ (φ n))
          (halfPlaneRay hcat o H hH θ₀ hθ₀_mem.1 hθ₀_mem.2) t
        have hang : titsAngle (ξ (φ n)) (halfPlaneRay hcat o H hH θ₀ hθ₀_mem.1 hθ₀_mem.2) =
            |θ (φ n) - θ₀| := by
          rw [hθ_eq (φ n) (hθ_mem (φ n)).1 (hθ_mem (φ n)).2, titsAngle_halfPlaneRay]
        rwa [hang] at h
      rcases eq_or_lt_of_le t.coe_nonneg with ht0 | htpos
      · have ht' : t = 0 := by ext; exact ht0.symm
        subst ht'; simp [(ξ (φ n)).map_zero', (halfPlaneRay hcat o H hH θ₀ hθ₀_mem.1 hθ₀_mem.2).map_zero', hε]
      · have h3 : (t : ℝ) * |θ (φ n) - θ₀| < (t : ℝ) * (ε / ((t : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left h1 htpos
        have h4 : (t : ℝ) * (ε / ((t : ℝ) + 1)) ≤ ε := by
          have : (t : ℝ) / ((t : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc (t : ℝ) * (ε / ((t : ℝ) + 1)) = ((t : ℝ) / ((t : ℝ) + 1)) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right this hε.le
            _ = ε := one_mul _
        linarith
    exact tendsto_nhds_unique hlim1 hlim2
  exact (mem_halfPlaneBoundary_iff hcat o H hH p).mpr ⟨θ₀, hθ₀_mem.1, hθ₀_mem.2, hp_eq⟩

/-- Common subsequence extraction for finitely many sequences of `1`-Lipschitz maps `ℝ → X`. -/
lemma extract_fin_1lip_limit {m : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
    (o : X) (G : Fin m → ℕ → ℝ → X)
    (hlip : ∀ i n s₁ s₂, dist (G i n s₁) (G i n s₂) ≤ |s₁ - s₂|)
    (D : ℝ) (hbdd : ∀ i n, dist (G i n 0) o ≤ D) :
    ∃ (ψ : ℕ → ℕ) (L : Fin m → ℝ → X),
      StrictMono ψ ∧
      ∀ i s, Filter.Tendsto (fun n => G i (ψ n) s) Filter.atTop (nhds (L i s)) := by
  induction m with
  | zero => exact ⟨id, Fin.elim0, strictMono_id, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨ψ₁, L₁, hψ₁, hL₁⟩ := ih (fun i => G i.castSucc)
      (fun i => hlip i.castSucc) (fun i => hbdd i.castSucc)
    obtain ⟨ψ₂, L_last, hψ₂, hL_last, _⟩ :=
      extract_1lip_limit_sep (0 : ℝ) o (fun n => G (Fin.last m) (ψ₁ n))
        (fun n s₁ s₂ => by rw [Real.dist_eq]; exact hlip (Fin.last m) (ψ₁ n) s₁ s₂)
        D (fun n => hbdd (Fin.last m) (ψ₁ n))
    refine ⟨ψ₁ ∘ ψ₂, Fin.lastCases L_last L₁, hψ₁.comp hψ₂, fun i s => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hL_last s
    · simp only [Fin.lastCases_castSucc]
      exact (hL₁ j s).comp hψ₂.tendsto_atTop

/-- Translation formula for integer powers `zpowIsomEquiv a k` acting on a periodic half-plane `H`. -/
lemma zpowIsomEquiv_halfPlane_trans {X : Type*} [MetricSpace X]
    (H : HalfPlane → X) (a : X ≃ᵢ X) (τ : ℝ)
    (ha_trans : ∀ z : HalfPlane,
      a (H z) = H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.1 0 + τ, z.1 1], z.2⟩)
    (k : ℤ) (z : HalfPlane) :
    zpowIsomEquiv a k (H z) =
      H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.1 0 + (k : ℝ) * τ, z.1 1], z.2⟩ := by
  have ha_symm : ∀ w : HalfPlane,
      a.symm (H w) = H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w.1 0 - τ, w.1 1], w.2⟩ := by
    intro w
    let w' : HalfPlane := ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w.1 0 - τ, w.1 1], w.2⟩
    have h1 := ha_trans w'
    have hw'_eq : (⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w'.1 0 + τ, w'.1 1], w'.2⟩ : HalfPlane) = w := by
      apply Subtype.ext; ext i; fin_cases i
      · change (w.1 0 - τ) + τ = w.1 0; ring
      · rfl
    rw [hw'_eq] at h1
    rw [← h1, a.symm_apply_apply]
  have hnpow : ∀ (b : X ≃ᵢ X) (s : ℝ),
      (∀ w : HalfPlane, b (H w) = H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w.1 0 + s, w.1 1], w.2⟩) →
      ∀ (n : ℕ) (w : HalfPlane),
        npowIsomEquiv b n (H w) = H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w.1 0 + (n : ℝ) * s, w.1 1], w.2⟩ := by
    intro b s hb n
    induction n with
    | zero =>
      intro w
      change H w = _
      congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp
    | succ n ih =>
      intro w
      change b (npowIsomEquiv b n (H w)) = _
      rw [ih w, hb]
      congr 1; apply Subtype.ext; ext i; fin_cases i
      · change (w.1 0 + (n : ℝ) * s) + s = w.1 0 + ((n + 1 : ℕ) : ℝ) * s
        push_cast; ring
      · rfl
  cases k with
  | ofNat n =>
    simpa [zpowIsomEquiv] using hnpow a τ ha_trans n z
  | negSucc n =>
    have hb : ∀ w : HalfPlane,
        a.symm (H w) = H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w.1 0 + (-τ), w.1 1], w.2⟩ := by
      intro w
      rw [ha_symm w]
      rfl
    have h := hnpow a.symm (-τ) hb (n + 1) z
    change npowIsomEquiv a.symm (n + 1) (H z) = _
    rw [h]
    congr 1; apply Subtype.ext; ext i; fin_cases i
    · change z.1 0 + ((n + 1 : ℕ) : ℝ) * (-τ) = z.1 0 + ((Int.negSucc n : ℤ) : ℝ) * τ
      rw [Int.cast_negSucc]
      ring
    · rfl

set_option maxHeartbeats 800000 in
/-- Part 1 of Proposition `prop:rt_period` at basepoint `oH = H 0`: finitely many branch points. -/
private theorem proposition_rt_period_origin_finite_branch {Γ X : Type} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hcat : IsCAT0 X) (hcoc : IsCocompactAction Γ X) (hrank : HasFlatRankLE X 2)
    (hIn : RankTwoPublishedInputs)
    (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    (a : X ≃ᵢ X) (τ : ℝ) (hτ : 0 < τ)
    (ha_trans : ∀ z : HalfPlane,
      a (H z) = H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.1 0 + τ, z.1 1], z.2⟩) :
    let oH := H ⟨0, le_rfl⟩
    {p : GeodesicRay oH | IsHalfPlaneBranchPoint oH H p}.Finite := by
  intro oH
  obtain ⟨Λ, hΛ_pos, hΛ⟩ := exists_uniform_parallel_flat_bound_cocompact hcat hcoc hrank hIn
  let A : ℝ := Λ + 2
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hH_conv := isClosedConvex_range_halfPlane hcat hH
  have hH_ne : (Set.range H).Nonempty := ⟨oH, ⟨⟨0, le_rfl⟩, rfl⟩⟩
  rcases hcoc with ⟨hiso, K, hK_comp, hK_cov⟩
  obtain ⟨R_K, _, hK_sub⟩ := hK_comp.isBounded.subset_closedBall_lt 0 oH
  obtain ⟨N_max, hN_max⟩ := properness_packing_bound oH (R_K + τ + A + 1)
  have hcat1 := hIn.bh99_cat1_tits oH hcat
  -- Equivariance of `Set.range H` and `infDist · (Set.range H)` under `zpowIsomEquiv a k`
  have ha_range : ∀ (k : ℤ), (fun x => zpowIsomEquiv a k x) '' Set.range H = Set.range H := by
    intro k
    ext y; constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      dsimp only
      rw [zpowIsomEquiv_halfPlane_trans H a τ ha_trans k z]
      exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      let z' : HalfPlane := ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.1 0 + ((-k : ℤ) : ℝ) * τ, z.1 1], z.2⟩
      refine ⟨H z', ⟨z', rfl⟩, ?_⟩
      dsimp only
      rw [zpowIsomEquiv_halfPlane_trans H a τ ha_trans k z']
      congr 1; apply Subtype.ext; ext i; fin_cases i
      · change z.1 0 + ((-k : ℤ) : ℝ) * τ + (k : ℝ) * τ = z.1 0
        rw [Int.cast_neg]; ring
      · rfl
  have ha_infDist : ∀ (k : ℤ) (x : X),
      Metric.infDist (zpowIsomEquiv a k x) (Set.range H) = Metric.infDist x (Set.range H) := by
    intro k x
    apply le_antisymm
    · refine (Metric.le_infDist hH_ne).mpr fun y hy => ?_
      calc Metric.infDist (zpowIsomEquiv a k x) (Set.range H)
          ≤ dist (zpowIsomEquiv a k x) (zpowIsomEquiv a k y) :=
            Metric.infDist_le_dist_of_mem (by rw [← ha_range k]; exact ⟨y, hy, rfl⟩)
        _ = dist x y := (zpowIsomEquiv a k).isometry.dist_eq x y
    · refine (Metric.le_infDist hH_ne).mpr fun y hy => ?_
      rw [← ha_range k] at hy
      rcases hy with ⟨z, hz, rfl⟩
      calc Metric.infDist x (Set.range H)
          ≤ dist x z := Metric.infDist_le_dist_of_mem hz
        _ = dist (zpowIsomEquiv a k x) (zpowIsomEquiv a k z) :=
            ((zpowIsomEquiv a k).isometry.dist_eq x z).symm
  -- Coordinate projection `πH : X → HalfPlane` with `H (πH x) = nearestProj (Set.range H) x`
  have hex_πH : ∀ x : X, ∃ z : HalfPlane, H z = nearestProj hH_conv.1 hH_ne x := fun x =>
    nearestProj_mem hH_conv.1 hH_ne x
  choose πH hπH using hex_πH
  have hπH_lip : ∀ x y : X, dist (πH x) (πH y) ≤ dist x y := fun x y => by
    rw [← hH.dist_eq, hπH x, hπH y]
    exact nearestProj_lipschitz hcat hH_conv hH_ne x y
  have hπH_zpow : ∀ (k : ℤ) (x : X),
      πH (zpowIsomEquiv a k x) =
        ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(πH x).1 0 + (k : ℝ) * τ, (πH x).1 1], (πH x).2⟩ := by
    intro k x
    apply hH.injective
    rw [hπH, ← zpowIsomEquiv_halfPlane_trans H a τ ha_trans k (πH x), hπH]
    have hmem_z : zpowIsomEquiv a k (nearestProj hH_conv.1 hH_ne x) ∈
        (fun y => zpowIsomEquiv a k y) '' Set.range H :=
      ⟨_, nearestProj_mem hH_conv.1 hH_ne x, rfl⟩
    rw [ha_range k] at hmem_z
    symm
    refine nearestProj_eq_of_mem_le hcat hH_conv hH_ne hmem_z ?_
    rw [(zpowIsomEquiv a k).isometry.dist_eq, dist_nearestProj_eq_infDist, ha_infDist]
  -- Step 1: Any `N + 1` pairwise distinct branch points satisfy `N + 1 ≤ N_max`
  have hbound_card : ∀ (N : ℕ) (p : Fin (N + 1) → GeodesicRay oH),
      Function.Injective p → (∀ i, IsHalfPlaneBranchPoint oH H (p i)) → N + 1 ≤ N_max := by
    classical
    intro N p hp_inj hp_br
    -- Extract angle `θ i ∈ (0, π)` and branch geodesic `α i` of length `ε_i > 0`
    have hex_data : ∀ i : Fin (N + 1),
        ∃ (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (ε : ℝ) (α : ℝ → GeodesicRay oH),
          p i = halfPlaneOriginRay H hH θ hθ0.le hθpi.le ∧
          0 < ε ∧ IsTitsGeodesic (p i) (α ε) ε α ∧
          ∀ r ∈ Set.Ioc (0 : ℝ) ε, α r ∉ halfPlaneBoundary oH H := by
      intro i
      rcases hp_br i with ⟨hmem, hne, ε, α, hε, hgeo, hout⟩
      obtain ⟨θ, h0, hpi, hpeq⟩ := (mem_halfPlaneBoundary_iff hcat oH H hH (p i)).mp hmem
      have hpeq' : p i = halfPlaneOriginRay H hH θ h0 hpi := by
        rw [hpeq]; unfold halfPlaneRay
        exact (rayChangeBaseFun_unique hcat ⟨0, fun t => by simp⟩).symm
      have hθ0_lt : 0 < θ := by
        rcases eq_or_lt_of_le h0 with rfl | hlt
        · exfalso; apply hne
          rw [mem_halfPlaneBoundaryEnds_iff hcat oH H hH]
          exact Or.inl hpeq
        · exact hlt
      have hθpi_lt : θ < Real.pi := by
        rcases eq_or_lt_of_le hpi with rfl | hlt
        · exfalso; apply hne
          rw [mem_halfPlaneBoundaryEnds_iff hcat oH H hH]
          exact Or.inr hpeq
        · exact hlt
      exact ⟨θ, hθ0_lt, hθpi_lt, ε, α, hpeq', hε, hgeo, hout⟩
    choose θ hθ0 hθpi ε_i α hpeq hε_i hgeo hout using hex_data
    -- Common `ε ∈ (0, π/2]`
    let ε : ℝ := min (Real.pi / 2)
      (Finset.univ.inf' Finset.univ_nonempty ε_i)
    have hε_pos : 0 < ε := by
      refine lt_min (by positivity) ?_
      rw [Finset.lt_inf'_iff]
      intro i _; exact hε_i i
    have hε_le_pi2 : ε ≤ Real.pi / 2 := min_le_left _ _
    have hε_le_i : ∀ i, ε ≤ ε_i i := fun i =>
      (min_le_right _ _).trans (Finset.inf'_le ε_i (Finset.mem_univ i))
    have hα_ang : ∀ (i : Fin (N + 1)) (r₁ r₂ : ℝ),
        r₁ ∈ Set.Icc (0 : ℝ) ε → r₂ ∈ Set.Icc (0 : ℝ) ε →
        titsAngle (α i r₁) (α i r₂) = |r₁ - r₂| := by
      intro i r₁ r₂ hr₁ hr₂
      have hd := (hgeo i).2.2.2 r₁ ⟨hr₁.1, hr₁.2.trans (hε_le_i i)⟩ r₂ ⟨hr₂.1, hr₂.2.trans (hε_le_i i)⟩
      have hlt_pi : |r₁ - r₂| < Real.pi := by
        have : |r₁ - r₂| ≤ ε := abs_le.mpr ⟨by linarith [hr₁.1, hr₂.2], by linarith [hr₁.2, hr₂.1]⟩
        linarith [Real.pi_pos]
      have hd_lt : titsDist (α i r₁) (α i r₂) < ENNReal.ofReal Real.pi := by
        rw [hd]; exact ENNReal.ofReal_lt_ofReal_iff Real.pi_pos |>.mpr hlt_pi
      have heq := (hcat1.2.2.2.2.1 (α i r₁) (α i r₂)).1 hd_lt
      rw [hd] at heq
      exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (Boundary.titsAngle_nonneg _ _)).mp heq |>.symm
    -- Exit functions `g i r t := infDist (α i r t) (Set.range H)`
    let g : Fin (N + 1) → ℝ → ℝ → ℝ :=
      fun i r t => Metric.infDist (α i r (Real.toNNReal t)) (Set.range H)
    have hg0 : ∀ i r, g i r 0 = 0 := fun i r => by
      dsimp only [g]; rw [Real.toNNReal_zero, (α i r).map_zero']
      exact Metric.infDist_zero_of_mem ⟨⟨0, le_rfl⟩, rfl⟩
    have hg_conv : ∀ i r, ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        g i r ((1 - u) * t₁ + u * t₂) ≤ (1 - u) * g i r t₁ + u * g i r t₂ := by
      intro i r t₁ ht₁ t₂ ht₂ u hu
      let γ : ℝ → X := fun s => α i r (Real.toNNReal ((1 - s) * t₁ + s * t₂))
      have hγ : IsGeodesicSegment (α i r (Real.toNNReal t₁)) (α i r (Real.toNNReal t₂)) γ := by
        refine ⟨by simp [γ], by simp [γ], fun s₁ hs₁ s₂ hs₂ => ?_⟩
        dsimp only [γ]
        rw [(α i r).dist_eq, (α i r).dist_eq]
        have hnn1 : 0 ≤ (1 - s₁) * t₁ + s₁ * t₂ :=
          add_nonneg (mul_nonneg (by linarith [hs₁.2]) ht₁) (mul_nonneg hs₁.1 ht₂)
        have hnn2 : 0 ≤ (1 - s₂) * t₁ + s₂ * t₂ :=
          add_nonneg (mul_nonneg (by linarith [hs₂.2]) ht₁) (mul_nonneg hs₂.1 ht₂)
        rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2,
          Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂]
        have hsub : ((1 - s₁) * t₁ + s₁ * t₂) - ((1 - s₂) * t₁ + s₂ * t₂) = (s₁ - s₂) * (t₂ - t₁) := by ring
        rw [hsub, abs_mul, abs_sub_comm t₂ t₁]
      exact infDist_geodesic_convex hcat hH_conv hH_ne hγ hu
    have hg_lin : ∀ i, ∀ r ∈ Set.Icc (0 : ℝ) ε, ∀ t ≥ 0, g i r t ≤ r * t := by
      intro i r hr t ht
      have h1 : g i r t ≤ dist (α i r (Real.toNNReal t)) (p i (Real.toNNReal t)) := by
        refine Metric.infDist_le_dist_of_mem ?_
        rw [hpeq i]; exact ⟨halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le (Real.toNNReal t), rfl⟩
      have h2 := dist_rays_le_mul_titsAngle (α i r) (p i) (Real.toNNReal t)
      have hang : titsAngle (α i r) (p i) = r := by
        rw [← (hgeo i).2.1, hα_ang i r 0 hr ⟨le_rfl, hε_pos.le⟩, sub_zero, abs_of_nonneg hr.1]
      rw [hang, Real.coe_toNNReal t ht] at h2
      nlinarith
    have hg_lip_t : ∀ i r t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → |g i r t₁ - g i r t₂| ≤ |t₁ - t₂| := by
      intro i r t₁ t₂ ht₁ ht₂
      have h1 : g i r t₁ - g i r t₂ ≤ dist (α i r (Real.toNNReal t₁)) (α i r (Real.toNNReal t₂)) := by
        linarith [Metric.infDist_le_infDist_add_dist (x := α i r (Real.toNNReal t₁))
          (y := α i r (Real.toNNReal t₂)) (s := Set.range H)]
      have h2 : g i r t₂ - g i r t₁ ≤ dist (α i r (Real.toNNReal t₂)) (α i r (Real.toNNReal t₁)) := by
        linarith [Metric.infDist_le_infDist_add_dist (x := α i r (Real.toNNReal t₂))
          (y := α i r (Real.toNNReal t₁)) (s := Set.range H)]
      rw [(α i r).dist_eq, Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂] at h1
      rw [(α i r).dist_eq, Real.coe_toNNReal _ ht₂, Real.coe_toNNReal _ ht₁, abs_sub_comm] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hg_lip_r : ∀ i, ∀ r₁ ∈ Set.Icc (0 : ℝ) ε, ∀ r₂ ∈ Set.Icc (0 : ℝ) ε, ∀ t ≥ 0,
        |g i r₁ t - g i r₂ t| ≤ t * |r₁ - r₂| := by
      intro i r₁ hr₁ r₂ hr₂ t ht
      have hd : dist (α i r₁ (Real.toNNReal t)) (α i r₂ (Real.toNNReal t)) ≤ t * |r₁ - r₂| := by
        have h := dist_rays_le_mul_titsAngle (α i r₁) (α i r₂) (Real.toNNReal t)
        rwa [hα_ang i r₁ r₂ hr₁ hr₂, Real.coe_toNNReal t ht] at h
      have h1 : g i r₁ t - g i r₂ t ≤ dist (α i r₁ (Real.toNNReal t)) (α i r₂ (Real.toNNReal t)) := by
        linarith [Metric.infDist_le_infDist_add_dist (x := α i r₁ (Real.toNNReal t))
          (y := α i r₂ (Real.toNNReal t)) (s := Set.range H)]
      have h2 : g i r₂ t - g i r₁ t ≤ dist (α i r₂ (Real.toNNReal t)) (α i r₁ (Real.toNNReal t)) := by
        linarith [Metric.infDist_le_infDist_add_dist (x := α i r₂ (Real.toNNReal t))
          (y := α i r₁ (Real.toNNReal t)) (s := Set.range H)]
      rw [dist_comm] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Unique exit time `t_exit i r > 0` for `r ∈ (0, ε]`
    have hex_exit : ∀ (i : Fin (N + 1)) (r : ℝ),
        ∃ t₀ : ℝ, r ∈ Set.Ioc (0 : ℝ) ε →
          0 < t₀ ∧ g i r t₀ = A ∧
          (∀ t ∈ Set.Ico (0 : ℝ) t₀, g i r t < A) ∧
          (∀ t : ℝ, t₀ < t → A < g i r t) := by
      intro i r
      by_cases hr : r ∈ Set.Ioc (0 : ℝ) ε
      · have hcont : ContinuousOn (g i r) (Set.Ici 0) := by
          intro t ht
          rw [Metric.continuousWithinAt_iff]
          intro δ hδ
          refine ⟨δ, hδ, fun s hs hst => ?_⟩
          rw [Real.dist_eq] at hst ⊢
          exact (hg_lip_t i r s t hs ht).trans_lt hst
        have hunbdd : ∀ M : ℝ, ∃ t ≥ 0, M < g i r t := by
          intro M
          by_contra hall; push Not at hall
          apply hout i r ⟨hr.1, hr.2.trans (hε_le_i i)⟩
          exact ⟨M, fun t => by simpa [g, Real.toNNReal_coe] using hall (t : ℝ) t.coe_nonneg⟩
        obtain ⟨t₀, ht₀_pos, ht₀_eq, hlt, hgt⟩ :=
          convex_zero_unbounded_unique_hit hA_pos (hg0 i r) (fun _ _ => Metric.infDist_nonneg)
            hcont (hg_conv i r) hunbdd
        exact ⟨t₀, fun _ => ⟨ht₀_pos, ht₀_eq, hlt, hgt⟩⟩
      · exact ⟨1, fun h => absurd h hr⟩
    choose t_exit ht_exit using hex_exit
    -- Continuity of `t_exit i` on `(0, ε]`
    have ht_exit_cont : ∀ i, ContinuousOn (t_exit i) (Set.Ioc (0 : ℝ) ε) := by
      intro i r₀ hr₀
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      obtain ⟨ht₀_pos, ht₀_eq, hlt, hgt⟩ := ht_exit i r₀ hr₀
      let δ' : ℝ := min (δ / 2) (t_exit i r₀ / 2)
      have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
      have hlo_nn : 0 ≤ t_exit i r₀ - δ' := by
        have : δ' ≤ t_exit i r₀ / 2 := min_le_right _ _
        linarith
      have hlo_lt : g i r₀ (t_exit i r₀ - δ') < A := hlt _ ⟨hlo_nn, by linarith⟩
      have hhi_gt : A < g i r₀ (t_exit i r₀ + δ') := hgt _ (by linarith)
      let η : ℝ := min (A - g i r₀ (t_exit i r₀ - δ')) (g i r₀ (t_exit i r₀ + δ') - A)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
      let M : ℝ := t_exit i r₀ + δ' + 1
      have hM_pos : 0 < M := by positivity
      refine ⟨η / M, div_pos hη_pos hM_pos, fun r hr hrr₀ => ?_⟩
      rw [Real.dist_eq] at hrr₀ ⊢
      obtain ⟨htr_pos, htr_eq, htr_lt, htr_gt⟩ := ht_exit i r hr
      have hdiff_lo : |g i r (t_exit i r₀ - δ') - g i r₀ (t_exit i r₀ - δ')| < η := by
        have h1 := hg_lip_r i r ⟨hr.1.le, hr.2⟩ r₀ ⟨hr₀.1.le, hr₀.2⟩ (t_exit i r₀ - δ') hlo_nn
        have h2 : (t_exit i r₀ - δ') * |r - r₀| < M * (η / M) := by
          have : t_exit i r₀ - δ' < M := by dsimp only [M]; linarith
          nlinarith [abs_nonneg (r - r₀)]
        rw [mul_div_cancel₀ _ hM_pos.ne'] at h2
        linarith
      have hdiff_hi : |g i r (t_exit i r₀ + δ') - g i r₀ (t_exit i r₀ + δ')| < η := by
        have h1 := hg_lip_r i r ⟨hr.1.le, hr.2⟩ r₀ ⟨hr₀.1.le, hr₀.2⟩ (t_exit i r₀ + δ') (by linarith)
        have h2 : (t_exit i r₀ + δ') * |r - r₀| < M * (η / M) := by
          have : t_exit i r₀ + δ' < M := by dsimp only [M]; linarith
          nlinarith [abs_nonneg (r - r₀)]
        rw [mul_div_cancel₀ _ hM_pos.ne'] at h2
        linarith
      have hgr_lo : g i r (t_exit i r₀ - δ') < A := by
        have h1 := (abs_lt.mp hdiff_lo).2
        have h2 : η ≤ A - g i r₀ (t_exit i r₀ - δ') := min_le_left _ _
        linarith
      have hgr_hi : A < g i r (t_exit i r₀ + δ') := by
        have h1 := (abs_lt.mp hdiff_hi).1
        have h2 : η ≤ g i r₀ (t_exit i r₀ + δ') - A := min_le_right _ _
        linarith
      have ht_gt_lo : t_exit i r₀ - δ' < t_exit i r := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt'
        · rw [← heq, htr_eq] at hgr_lo; linarith
        · linarith [htr_gt _ hlt']
      have ht_lt_hi : t_exit i r < t_exit i r₀ + δ' := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt'
        · rw [heq, htr_eq] at hgr_hi; linarith
        · linarith [htr_lt _ ⟨by linarith, hlt'⟩]
      have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
      rw [abs_lt]; constructor <;> linarith
    -- Height function `h_fn i r := (πH (α i r (t_exit i r))).1 1`
    let h_fn : Fin (N + 1) → ℝ → ℝ :=
      fun i r => (πH (α i r (Real.toNNReal (t_exit i r)))).1 1
    have hh_cont : ∀ i, ContinuousOn (h_fn i) (Set.Ioc (0 : ℝ) ε) := by
      intro i r₀ hr₀
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      have hcont_t := Metric.continuousWithinAt_iff.mp (ht_exit_cont i r₀ hr₀)
      obtain ⟨η₁, hη₁_pos, hη₁⟩ := hcont_t (δ / 2) (by linarith)
      let M : ℝ := t_exit i r₀ + 1
      have hM_pos : 0 < M := by linarith [(ht_exit i r₀ hr₀).1]
      refine ⟨min η₁ (δ / (2 * M)), lt_min hη₁_pos (by positivity), fun r hr hrr₀ => ?_⟩
      have h1 : |t_exit i r - t_exit i r₀| < δ / 2 := by
        have := hη₁ hr (lt_of_lt_of_le hrr₀ (min_le_left _ _))
        rwa [Real.dist_eq] at this
      have h2 : |r - r₀| < δ / (2 * M) := by
        have := lt_of_lt_of_le hrr₀ (min_le_right _ _)
        rwa [Real.dist_eq] at this
      have hd_ray : dist (α i r (Real.toNNReal (t_exit i r))) (α i r₀ (Real.toNNReal (t_exit i r₀))) < δ := by
        have ht1 : dist (α i r (Real.toNNReal (t_exit i r))) (α i r (Real.toNNReal (t_exit i r₀))) < δ / 2 := by
          rw [(α i r).dist_eq, Real.coe_toNNReal _ (ht_exit i r hr).1.le,
            Real.coe_toNNReal _ (ht_exit i r₀ hr₀).1.le]
          exact h1
        have ht2 : dist (α i r (Real.toNNReal (t_exit i r₀))) (α i r₀ (Real.toNNReal (t_exit i r₀))) < δ / 2 := by
          have ha := dist_rays_le_mul_titsAngle (α i r) (α i r₀) (Real.toNNReal (t_exit i r₀))
          rw [hα_ang i r r₀ ⟨hr.1.le, hr.2⟩ ⟨hr₀.1.le, hr₀.2⟩,
            Real.coe_toNNReal _ (ht_exit i r₀ hr₀).1.le] at ha
          have hlt : t_exit i r₀ * |r - r₀| < M * (δ / (2 * M)) := by
            have : t_exit i r₀ < M := by dsimp only [M]; linarith
            nlinarith [abs_nonneg (r - r₀), (ht_exit i r₀ hr₀).1]
          have hsimp : M * (δ / (2 * M)) = δ / 2 := by field_simp [hM_pos.ne']
          linarith
        linarith [dist_triangle (α i r (Real.toNNReal (t_exit i r)))
          (α i r (Real.toNNReal (t_exit i r₀))) (α i r₀ (Real.toNNReal (t_exit i r₀)))]
      have hcoord : |h_fn i r - h_fn i r₀| ≤
          dist (πH (α i r (Real.toNNReal (t_exit i r)))) (πH (α i r₀ (Real.toNNReal (t_exit i r₀)))) := by
        have hsq := euclid2_norm_sq ((πH (α i r (Real.toNNReal (t_exit i r)))).1 -
          (πH (α i r₀ (Real.toNNReal (t_exit i r₀)))).1)
        rw [PiLp.sub_apply, PiLp.sub_apply] at hsq
        have hdist_eq : dist (πH (α i r (Real.toNNReal (t_exit i r))))
            (πH (α i r₀ (Real.toNNReal (t_exit i r₀)))) =
            ‖(πH (α i r (Real.toNNReal (t_exit i r)))).1 -
              (πH (α i r₀ (Real.toNNReal (t_exit i r₀)))).1‖ := by
          rw [Subtype.dist_eq, dist_eq_norm]
        rw [hdist_eq]
        have h1' : (h_fn i r - h_fn i r₀) ^ 2 ≤ ‖(πH (α i r (Real.toNNReal (t_exit i r)))).1 -
            (πH (α i r₀ (Real.toNNReal (t_exit i r₀)))).1‖ ^ 2 := by
          rw [hsq]; nlinarith [sq_nonneg ((πH (α i r (Real.toNNReal (t_exit i r)))).1 0 -
            (πH (α i r₀ (Real.toNNReal (t_exit i r₀)))).1 0)]
        rw [← sq_abs] at h1'
        nlinarith [abs_nonneg (h_fn i r - h_fn i r₀), norm_nonneg ((πH (α i r (Real.toNNReal (t_exit i r)))).1 -
            (πH (α i r₀ (Real.toNNReal (t_exit i r₀)))).1)]
      rw [Real.dist_eq]
      exact (hcoord.trans (hπH_lip _ _)).trans_lt hd_ray
    -- Lower bound: `h_fn i r ≥ t_exit i r * (sin (θ i) - r) - A` and `t_exit i r ≥ A / r`
    have ht_exit_lb : ∀ i, ∀ r ∈ Set.Ioc (0 : ℝ) ε, A / r ≤ t_exit i r := by
      intro i r hr
      have h1 := hg_lin i r ⟨hr.1.le, hr.2⟩ (t_exit i r) (ht_exit i r hr).1.le
      rw [(ht_exit i r hr).2.1] at h1
      exact (div_le_iff₀ hr.1).mpr (by linarith)
    have hh_lb : ∀ i, ∀ r ∈ Set.Ioc (0 : ℝ) ε,
        t_exit i r * (Real.sin (θ i) - r) - A ≤ h_fn i r := by
      intro i r hr
      let t_nn : NNReal := Real.toNNReal (t_exit i r)
      have ht_coe : (t_nn : ℝ) = t_exit i r := Real.coe_toNNReal _ (ht_exit i r hr).1.le
      let z := πH (α i r t_nn)
      let z₀ := halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le t_nn
      have hd_zz₀ : dist z z₀ ≤ A + r * t_exit i r := by
        rw [← hH.dist_eq, hπH]
        have h1 : dist (nearestProj hH_conv.1 hH_ne (α i r t_nn)) (α i r t_nn) = A := by
          rw [dist_comm, dist_nearestProj_eq_infDist]
          exact (ht_exit i r hr).2.1
        have h2 : dist (α i r t_nn) (H z₀) ≤ r * t_exit i r := by
          have ha := dist_rays_le_mul_titsAngle (α i r) (p i) t_nn
          have hang : titsAngle (α i r) (p i) = r := by
            rw [← (hgeo i).2.1, hα_ang i r 0 ⟨hr.1.le, hr.2⟩ ⟨le_rfl, hε_pos.le⟩,
              sub_zero, abs_of_nonneg hr.1.le]
          have hpz : p i t_nn = H z₀ := by rw [hpeq i]; rfl
          rw [hang, ht_coe, hpz] at ha
          nlinarith
        linarith [dist_triangle (nearestProj hH_conv.1 hH_ne (α i r t_nn)) (α i r t_nn) (H z₀)]
      have hcoord : z₀.1 1 - z.1 1 ≤ dist z z₀ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hsq := euclid2_norm_sq (z.1 - z₀.1)
        rw [PiLp.sub_apply, PiLp.sub_apply] at hsq
        have h1 : (z₀.1 1 - z.1 1) ^ 2 ≤ ‖z.1 - z₀.1‖ ^ 2 := by
          rw [hsq]; nlinarith [sq_nonneg (z.1 0 - z₀.1 0)]
        nlinarith [norm_nonneg (z.1 - z₀.1)]
      have hz₀_1 : z₀.1 1 = t_exit i r * Real.sin (θ i) := by
        change (t_nn : ℝ) * Real.sin (θ i) = _; rw [ht_coe]
      change t_exit i r * (Real.sin (θ i) - r) - A ≤ z.1 1
      linarith
    -- Choose `H₀ ≥ 1` above `h_fn i ε` for all `i`, and solve `h_fn i (r_seq i n) = H₀ + n`
    let H₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty (fun i => h_fn i ε) + 1)
    have hH₀_pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hH₀_ge : ∀ i, h_fn i ε ≤ H₀ := fun i =>
      le_trans (by linarith [Finset.le_sup' (f := fun j => h_fn j ε) (Finset.mem_univ i)]) (le_max_right _ _)
    let h_seq : ℕ → ℝ := fun n => H₀ + (n : ℝ)
    have hex_r : ∀ (i : Fin (N + 1)) (n : ℕ), ∃ r ∈ Set.Ioc (0 : ℝ) ε, h_fn i r = h_seq n := by
      intro i n
      have hsin_pos : 0 < Real.sin (θ i) := Real.sin_pos_of_pos_of_lt_pi (hθ0 i) (hθpi i)
      let r_lo : ℝ := min (ε / 2) (min (Real.sin (θ i) / 2) (A * Real.sin (θ i) / (2 * (h_seq n + A + 1))))
      have hr_lo_pos : 0 < r_lo :=
        lt_min (by linarith) (lt_min (by linarith) (by
          have : 0 < h_seq n + A + 1 := by dsimp only [h_seq]; positivity
          positivity))
      have hr_lo_le : r_lo ≤ ε := (min_le_left _ _).trans (by linarith)
      have hr_lo_mem : r_lo ∈ Set.Ioc (0 : ℝ) ε := ⟨hr_lo_pos, hr_lo_le⟩
      have hh_lo_ge : h_seq n ≤ h_fn i r_lo := by
        have h1 := hh_lb i r_lo hr_lo_mem
        have h2 := ht_exit_lb i r_lo hr_lo_mem
        have h3 : r_lo ≤ Real.sin (θ i) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h4 : r_lo ≤ A * Real.sin (θ i) / (2 * (h_seq n + A + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h5 : (A / r_lo) * (Real.sin (θ i) / 2) ≤ t_exit i r_lo * (Real.sin (θ i) - r_lo) :=
          mul_le_mul h2 (by linarith) (by linarith) (ht_exit i r_lo hr_lo_mem).1.le
        have h6 : h_seq n + A + 1 ≤ (A / r_lo) * (Real.sin (θ i) / 2) := by
          have hden : 0 < 2 * (h_seq n + A + 1) := by dsimp only [h_seq]; positivity
          have hm := (le_div_iff₀ hden).mp h4
          have hmul : (h_seq n + A + 1) * (2 * r_lo) ≤ A * Real.sin (θ i) := by linarith
          have hdiv := (le_div_iff₀ (show 0 < 2 * r_lo by linarith)).mpr hmul
          have heq : A * Real.sin (θ i) / (2 * r_lo) = (A / r_lo) * (Real.sin (θ i) / 2) := by ring
          linarith
        linarith
      have hh_eps_le : h_fn i ε ≤ h_seq n := by
        dsimp only [h_seq]; linarith [hH₀_ge i, Nat.cast_nonneg (α := ℝ) n]
      have hcont_sub : ContinuousOn (h_fn i) (Set.Icc r_lo ε) :=
        (hh_cont i).mono fun x hx => ⟨lt_of_lt_of_le hr_lo_pos hx.1, hx.2⟩
      obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc' hr_lo_le hcont_sub ⟨hh_eps_le, hh_lo_ge⟩
      exact ⟨r, ⟨lt_of_lt_of_le hr_lo_pos hr_icc.1, hr_icc.2⟩, hr_eq⟩
    choose r_seq hr_mem hr_eq using hex_r
    -- `r_seq i n → 0` as `n → ∞`, because `h_fn i` is bounded on `[δ, ε]` for every `δ > 0`
    have hr_tendsto : ∀ i, Filter.Tendsto (r_seq i) Filter.atTop (nhds 0) := by
      intro i
      rw [Metric.tendsto_atTop]
      intro δ hδ
      let δ' : ℝ := min δ ε
      have hδ'_pos : 0 < δ' := lt_min hδ hε_pos
      have hcomp_img : IsCompact ((h_fn i) '' Set.Icc δ' ε) :=
        isCompact_Icc.image_of_continuousOn
          ((hh_cont i).mono fun x hx => ⟨lt_of_lt_of_le hδ'_pos hx.1, hx.2⟩)
      obtain ⟨M, hM⟩ := hcomp_img.isBounded.subset_closedBall 0
      obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt (M + 1)
      refine ⟨K_nat, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_mem i n).1]
      by_contra hge; push Not at hge
      have hr_in : r_seq i n ∈ Set.Icc δ' ε :=
        ⟨(min_le_left δ ε).trans hge, (hr_mem i n).2⟩
      have hmem_ball := hM ⟨r_seq i n, hr_in, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hr_eq i n] at hmem_ball
      have hle_M : h_seq n ≤ M := (le_abs_self _).trans hmem_ball
      have hn_ge : (K_nat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [h_seq] at hle_M
      linarith [hH₀_pos]
    have ht_top : ∀ i, Filter.Tendsto (fun n => t_exit i (r_seq i n)) Filter.atTop Filter.atTop := by
      intro i
      rw [Filter.tendsto_atTop_atTop]
      intro B
      let δ : ℝ := A / max 1 B
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨K_nat, hK_nat⟩ := Metric.tendsto_atTop.mp (hr_tendsto i) δ hδ_pos
      refine ⟨K_nat, fun n hn => ?_⟩
      have hr_lt : r_seq i n < δ := by
        have h := hK_nat n hn
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hr_mem i n).1] at h
      have hlb := ht_exit_lb i (r_seq i n) (hr_mem i n)
      have hmax_le : max 1 B ≤ A / r_seq i n := by
        rw [le_div_iff₀ (hr_mem i n).1]
        have h1 : r_seq i n * max 1 B < δ * max 1 B :=
          mul_lt_mul_of_pos_right hr_lt (by positivity)
        have h2 : δ * max 1 B = A := div_mul_cancel₀ A (by positivity)
        linarith
      exact (le_max_right 1 B).trans (hmax_le.trans hlb)
    -- Shift exit points into `[0, τ) × {h_seq n}` via `a ^ k_seq i n`
    let z_raw : Fin (N + 1) → ℕ → HalfPlane :=
      fun i n => πH (α i (r_seq i n) (Real.toNNReal (t_exit i (r_seq i n))))
    let k_seq : Fin (N + 1) → ℕ → ℤ := fun i n => -⌊(z_raw i n).1 0 / τ⌋
    let u_seq : Fin (N + 1) → ℕ → ℝ := fun i n => (z_raw i n).1 0 + (k_seq i n : ℝ) * τ
    have hu_mem : ∀ i n, u_seq i n ∈ Set.Icc (0 : ℝ) τ := by
      intro i n
      dsimp only [u_seq, k_seq]
      rw [Int.cast_neg]
      have hfl := Int.floor_le ((z_raw i n).1 0 / τ)
      have hlt := Int.lt_floor_add_one ((z_raw i n).1 0 / τ)
      have h1 := (le_div_iff₀ hτ).mp hfl
      have h2 := (div_lt_iff₀ hτ).mp hlt
      constructor <;> linarith
    let z_shift : Fin (N + 1) → ℕ → HalfPlane := fun i n =>
      ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u_seq i n, h_seq n], by
        change 0 ≤ h_seq n; dsimp only [h_seq]; positivity⟩
    let x_seq : Fin (N + 1) → ℕ → X := fun i n =>
      zpowIsomEquiv a (k_seq i n) (α i (r_seq i n) (Real.toNNReal (t_exit i (r_seq i n))))
    have hπH_x : ∀ i n, πH (x_seq i n) = z_shift i n := by
      intro i n
      dsimp only [x_seq, z_shift]
      rw [hπH_zpow]
      apply Subtype.ext; ext j; fin_cases j
      · rfl
      · exact hr_eq i n
    have hdist_x_H0h : ∀ i n,
        dist (x_seq i n) (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, h_seq n], by
          change 0 ≤ h_seq n; dsimp only [h_seq]; positivity⟩) ≤ A + τ := by
      intro i n
      have h1 : dist (x_seq i n) (H (z_shift i n)) = A := by
        rw [← hπH_x i n, hπH, dist_nearestProj_eq_infDist]
        dsimp only [x_seq]
        rw [ha_infDist]
        exact (ht_exit i (r_seq i n) (hr_mem i n)).2.1
      have h2 : dist (H (z_shift i n)) (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, h_seq n], by
          change 0 ≤ h_seq n; dsimp only [h_seq]; positivity⟩) ≤ τ := by
        rw [hH.dist_eq, Subtype.dist_eq, dist_eq_norm]
        change ‖(z_shift i n).1 - (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, h_seq n]‖ ≤ τ
        have hsq : ‖(z_shift i n).1 - (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, h_seq n]‖ ^ 2 =
            (u_seq i n) ^ 2 := by
          rw [euclid2_norm_sq]
          change (u_seq i n - 0) ^ 2 + (h_seq n - h_seq n) ^ 2 = _; ring
        have hu := hu_mem i n
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hu.1]
        exact hu.2
      linarith [dist_triangle (x_seq i n) (H (z_shift i n))
        (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, h_seq n], by
          change 0 ≤ h_seq n; dsimp only [h_seq]; positivity⟩)]
    -- Rays through `x_seq i n`
    let L_raw : Fin (N + 1) → ℕ → ℝ → X := fun i n s =>
      zpowIsomEquiv a (k_seq i n) (α i (r_seq i n) (Real.toNNReal (max 0 (t_exit i (r_seq i n) + s))))
    -- Key ray-direction estimate: for `s ≥ 0`, `L_raw i n s` stays within `A + r_seq i n * s` of
    -- the ray from `H (z_shift i n)` in direction `θ i`
    have hL_dir_est : ∀ (i : Fin (N + 1)) (n : ℕ) (s : ℝ) (hs : 0 ≤ s),
        dist (L_raw i n s)
          (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![u_seq i n + s * Real.cos (θ i), h_seq n + s * Real.sin (θ i)], by
            change 0 ≤ h_seq n + s * Real.sin (θ i)
            have hsin_nn : 0 ≤ Real.sin (θ i) := Real.sin_nonneg_of_nonneg_of_le_pi (hθ0 i).le (hθpi i).le
            have hh_nn : 0 ≤ h_seq n := by dsimp only [h_seq]; positivity
            positivity⟩) ≤ A + r_seq i n * s := by
      intro i n s hs
      let s_nn : NNReal := ⟨s, hs⟩
      let t_n : ℝ := t_exit i (r_seq i n)
      have ht_n_pos : 0 < t_n := (ht_exit i (r_seq i n) (hr_mem i n)).1
      let y_ray : GeodesicRay (H (z_shift i n)) :=
        { toFun := fun r => H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![u_seq i n + (r : ℝ) * Real.cos (θ i), h_seq n + (r : ℝ) * Real.sin (θ i)], by
            change 0 ≤ h_seq n + (r : ℝ) * Real.sin (θ i)
            have hsin_nn : 0 ≤ Real.sin (θ i) := Real.sin_nonneg_of_nonneg_of_le_pi (hθ0 i).le (hθpi i).le
            have hh_nn : 0 ≤ h_seq n := by dsimp only [h_seq]; positivity
            positivity⟩
          map_zero' := by
            congr 1; apply Subtype.ext; ext j; fin_cases j <;> simp [z_shift]
          dist_eq := fun r₁ r₂ => by
            rw [hH.dist_eq, Subtype.dist_eq, dist_eq_norm]
            change ‖((WithLp.equiv 2 (Fin 2 → ℝ)).symm
                ![u_seq i n + (r₁ : ℝ) * Real.cos (θ i), h_seq n + (r₁ : ℝ) * Real.sin (θ i)]) -
                ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
                ![u_seq i n + (r₂ : ℝ) * Real.cos (θ i), h_seq n + (r₂ : ℝ) * Real.sin (θ i)])‖ =
                |(r₁ : ℝ) - (r₂ : ℝ)|
            have hsq : ‖((WithLp.equiv 2 (Fin 2 → ℝ)).symm
                ![u_seq i n + (r₁ : ℝ) * Real.cos (θ i), h_seq n + (r₁ : ℝ) * Real.sin (θ i)]) -
                ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
                ![u_seq i n + (r₂ : ℝ) * Real.cos (θ i), h_seq n + (r₂ : ℝ) * Real.sin (θ i)])‖ ^ 2 =
                ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 := by
              rw [euclid2_norm_sq]
              change ((u_seq i n + (r₁ : ℝ) * Real.cos (θ i)) - (u_seq i n + (r₂ : ℝ) * Real.cos (θ i))) ^ 2 +
                ((h_seq n + (r₁ : ℝ) * Real.sin (θ i)) - (h_seq n + (r₂ : ℝ) * Real.sin (θ i))) ^ 2 = _
              have hsc := Real.sin_sq_add_cos_sq (θ i)
              calc _ = ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 * (Real.sin (θ i) ^ 2 + Real.cos (θ i) ^ 2) := by ring
                _ = ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 := by rw [hsc, mul_one]
            rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs] }
      let q_ray : GeodesicRay (x_seq i n) := rayChangeBase hcat (H (z_shift i n)) (x_seq i n) y_ray
      have hq_dist_y : dist (q_ray s_nn) (y_ray s_nn) ≤ A := by
        have h1 := dist_rayChangeBase_le hcat (H (z_shift i n)) (x_seq i n) y_ray s_nn
        have h2 : dist (x_seq i n) (H (z_shift i n)) = A := by
          rw [← hπH_x i n, hπH, dist_nearestProj_eq_infDist]
          dsimp only [x_seq]; rw [ha_infDist]
          exact (ht_exit i (r_seq i n) (hr_mem i n)).2.1
        linarith
      let L_ray : GeodesicRay (x_seq i n) :=
        { toFun := fun r => zpowIsomEquiv a (k_seq i n) (α i (r_seq i n) (Real.toNNReal (t_n + (r : ℝ))))
          map_zero' := by simp [x_seq, t_n]
          dist_eq := fun r₁ r₂ => by
            rw [(zpowIsomEquiv a (k_seq i n)).isometry.dist_eq, (α i (r_seq i n)).dist_eq,
              Real.coe_toNNReal _ (by linarith [r₁.coe_nonneg]),
              Real.coe_toNNReal _ (by linarith [r₂.coe_nonneg])]
            have : (t_n + (r₁ : ℝ)) - (t_n + (r₂ : ℝ)) = (r₁ : ℝ) - (r₂ : ℝ) := by ring
            rw [this] }
      have hL_ray_eq : L_ray s_nn = L_raw i n s := by
        dsimp only [L_ray, L_raw, s_nn, t_n]
        congr 2; rw [max_eq_right (by linarith)]; rfl
      -- Compute `titsAngle L_ray q_ray = r_seq i n` via `a ^ (-k_seq i n)` and `rayChangeBase`
      let _ : MulAction (Multiplicative ℤ) X := mulActionOfIsomEquiv a
      have hisoZ : ∀ m : Multiplicative ℤ, Isometry (fun x : X => m • x) :=
        fun m => (zpowIsomEquiv a (Multiplicative.toAdd m)).isometry
      have hq_base : rayChangeBase hcat (x_seq i n) oH q_ray = p i := by
        symm
        refine rayChangeBaseFun_unique hcat ⟨A + ‖(z_shift i n).1‖, fun r => ?_⟩
        have h1 := dist_rayChangeBase_le hcat (H (z_shift i n)) (x_seq i n) y_ray r
        have h2 : dist (x_seq i n) (H (z_shift i n)) = A := by
          rw [← hπH_x i n, hπH, dist_nearestProj_eq_infDist]
          dsimp only [x_seq]; rw [ha_infDist]
          exact (ht_exit i (r_seq i n) (hr_mem i n)).2.1
        have h3 : dist (y_ray r) (p i r) = ‖(z_shift i n).1‖ := by
          rw [hpeq i]
          change dist (H _) (H (halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r)) = _
          rw [hH.dist_eq, Subtype.dist_eq, dist_eq_norm]
          congr 1; ext j; fin_cases j
          · change (u_seq i n + (r : ℝ) * Real.cos (θ i)) - (r : ℝ) * Real.cos (θ i) = u_seq i n; ring
          · change (h_seq n + (r : ℝ) * Real.sin (θ i)) - (r : ℝ) * Real.sin (θ i) = h_seq n; ring
        rw [dist_comm (p i r)]
        linarith [dist_triangle (q_ray r) (y_ray r) (p i r)]
      have hL_base : rayChangeBase hcat (x_seq i n) oH L_ray =
          Boundary.boundaryAct hcat hisoZ oH (Multiplicative.ofAdd (k_seq i n)) (α i (r_seq i n)) := by
        symm
        refine rayChangeBaseFun_unique hcat
          ⟨dist oH (zpowIsomEquiv a (k_seq i n) oH) + t_n, fun r => ?_⟩
        have h1 := Boundary.dist_boundaryAct_le hcat hisoZ oH
          (Multiplicative.ofAdd (k_seq i n)) (α i (r_seq i n)) r
        have h2 : dist (zpowIsomEquiv a (k_seq i n) (α i (r_seq i n) r)) (L_ray r) = t_n := by
          dsimp only [L_ray]
          rw [(zpowIsomEquiv a (k_seq i n)).isometry.dist_eq, (α i (r_seq i n)).dist_eq,
            Real.coe_toNNReal _ (by linarith [r.coe_nonneg])]
          have : (r : ℝ) - (t_n + (r : ℝ)) = -t_n := by ring
          rw [this, abs_neg, abs_of_pos ht_n_pos]
        change dist (Boundary.boundaryAct hcat hisoZ oH (Multiplicative.ofAdd (k_seq i n))
          (α i (r_seq i n)) r) (L_ray r) ≤ _
        have h1' : dist (Boundary.boundaryAct hcat hisoZ oH (Multiplicative.ofAdd (k_seq i n))
            (α i (r_seq i n)) r) (zpowIsomEquiv a (k_seq i n) (α i (r_seq i n) r)) ≤
            dist oH (zpowIsomEquiv a (k_seq i n) oH) := h1
        linarith [dist_triangle (Boundary.boundaryAct hcat hisoZ oH (Multiplicative.ofAdd (k_seq i n))
          (α i (r_seq i n)) r) (zpowIsomEquiv a (k_seq i n) (α i (r_seq i n) r)) (L_ray r)]
      have hp_fix : Boundary.boundaryAct hcat hisoZ oH (Multiplicative.ofAdd (k_seq i n)) (p i) = p i := by
        symm
        refine Boundary.boundaryAct_unique hcat hisoZ oH (Multiplicative.ofAdd (k_seq i n)) (p i) (p i)
          ⟨|(k_seq i n : ℝ) * τ|, fun r => ?_⟩
        change dist (p i r) (zpowIsomEquiv a (k_seq i n) (p i r)) ≤ _
        rw [hpeq i]
        change dist (H (halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r))
          (zpowIsomEquiv a (k_seq i n) (H (halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r))) ≤ _
        rw [zpowIsomEquiv_halfPlane_trans H a τ ha_trans, hH.dist_eq, Subtype.dist_eq, dist_eq_norm]
        have hsq : ‖(halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r).1 -
            ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![(halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r).1 0 + (k_seq i n : ℝ) * τ,
                (halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r).1 1])‖ ^ 2 =
            |(k_seq i n : ℝ) * τ| ^ 2 := by
          rw [euclid2_norm_sq, sq_abs]
          change ((r : ℝ) * Real.cos (θ i) - ((r : ℝ) * Real.cos (θ i) + (k_seq i n : ℝ) * τ)) ^ 2 +
            ((r : ℝ) * Real.sin (θ i) - (r : ℝ) * Real.sin (θ i)) ^ 2 = _
          ring
        nlinarith [norm_nonneg ((halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r).1 -
            ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![(halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r).1 0 + (k_seq i n : ℝ) * τ,
                (halfPlanePolar (θ i) (hθ0 i).le (hθpi i).le r).1 1])),
          abs_nonneg ((k_seq i n : ℝ) * τ)]
      have hang_Lq : titsAngle L_ray q_ray = r_seq i n := by
        rw [← titsAngle_rayChangeBase hcat (x_seq i n) oH L_ray q_ray, hL_base, hq_base, ← hp_fix,
          Boundary.titsAngle_boundaryAct, ← (hgeo i).2.1,
          hα_ang i (r_seq i n) 0 ⟨(hr_mem i n).1.le, (hr_mem i n).2⟩ ⟨le_rfl, hε_pos.le⟩,
          sub_zero, abs_of_pos (hr_mem i n).1]
      have hd_Lq : dist (L_ray s_nn) (q_ray s_nn) ≤ r_seq i n * s := by
        have h := dist_rays_le_mul_titsAngle L_ray q_ray s_nn
        rw [hang_Lq] at h
        change dist (L_ray s_nn) (q_ray s_nn) ≤ s * r_seq i n at h
        linarith
      rw [← hL_ray_eq]
      exact (dist_triangle (L_ray s_nn) (q_ray s_nn) (y_ray s_nn)).trans (by linarith)
    -- Move `(0, h_seq n)` into `K` via `γ_cov n : Γ`
    let base_H : ℕ → HalfPlane := fun n =>
      ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, h_seq n], by
        change 0 ≤ h_seq n; dsimp only [h_seq]; positivity⟩
    choose γ_cov k_cov hk_cov using fun n : ℕ => hK_cov (H (base_H n))
    let γ : ℕ → Γ := fun n => (γ_cov n)⁻¹
    have hγ_base_K : ∀ n : ℕ, γ n • H (base_H n) ∈ K := fun n => by
      dsimp only [γ]; rw [← (hk_cov n).2, inv_smul_smul]; exact (hk_cov n).1
    have hγ_base_bdd : ∀ n : ℕ, dist (γ n • H (base_H n)) oH ≤ R_K := fun n =>
      Metric.mem_closedBall.mp (hK_sub (hγ_base_K n))
    -- Shifted half-plane maps `F_seq n : ℝ² → X`
    let F_seq : ℕ → EuclideanSpace ℝ (Fin 2) → X := fun n u =>
      γ n • H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, max 0 (u 1 + h_seq n)], le_max_left 0 _⟩
    have hF_lip : ∀ n u v, dist (F_seq n u) (F_seq n v) ≤ dist u v := by
      intro n u v
      dsimp only [F_seq]
      rw [(hiso (γ n)).dist_eq, hH.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have hmax : |max 0 (u 1 + h_seq n) - max 0 (v 1 + h_seq n)| ≤ |u 1 - v 1| := by
        have h1 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
          rw [abs_le]
          rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
          · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
          · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
          · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
          · rw [max_eq_left ha, max_eq_left hb, sub_self]
            exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
        have h2 := h1 (u 1 + h_seq n) (v 1 + h_seq n)
        have hsub : (u 1 + h_seq n) - (v 1 + h_seq n) = u 1 - v 1 := by ring
        rwa [hsub] at h2
      have hsq1 := euclid2_norm_sq ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, max 0 (u 1 + h_seq n)] -
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, max 0 (v 1 + h_seq n)])
      have hsq2 := euclid2_norm_sq (u - v)
      have hle_sq : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, max 0 (u 1 + h_seq n)] -
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, max 0 (v 1 + h_seq n)]‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
        rw [hsq1, hsq2]
        change (u 0 - v 0) ^ 2 + (max 0 (u 1 + h_seq n) - max 0 (v 1 + h_seq n)) ^ 2 ≤
          (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2
        have : (max 0 (u 1 + h_seq n) - max 0 (v 1 + h_seq n)) ^ 2 ≤ (u 1 - v 1) ^ 2 := by
          rw [← sq_abs, ← sq_abs (u 1 - v 1)]
          nlinarith [abs_nonneg (max 0 (u 1 + h_seq n) - max 0 (v 1 + h_seq n)), abs_nonneg (u 1 - v 1)]
        linarith
      nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, max 0 (u 1 + h_seq n)] -
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, max 0 (v 1 + h_seq n)]), norm_nonneg (u - v)]
    have hF_0 : ∀ n, F_seq n 0 = γ n • H (base_H n) := fun n => by
      dsimp only [F_seq, base_H]
      congr 2; apply Subtype.ext; ext j; fin_cases j
      · rfl
      · change max 0 (0 + h_seq n) = h_seq n
        rw [zero_add, max_eq_right (by dsimp only [h_seq]; positivity)]
    have hF_bdd : ∀ n, dist (F_seq n 0) oH ≤ R_K := fun n => by rw [hF_0]; exact hγ_base_bdd n
    -- Extract common subsequence `ψ` for `F_seq`, `γ n • L_raw i n`, and `u_seq i n`
    obtain ⟨ψ₁, F', hψ₁, hF'_lim, _⟩ := extract_1lip_limit_sep 0 oH F_seq hF_lip R_K hF_bdd
    have hL_lip : ∀ (i : Fin (N + 1)) (n : ℕ) (s₁ s₂ : ℝ),
        dist (γ (ψ₁ n) • L_raw i (ψ₁ n) s₁) (γ (ψ₁ n) • L_raw i (ψ₁ n) s₂) ≤ |s₁ - s₂| := by
      intro i n s₁ s₂
      dsimp only [L_raw]
      rw [(hiso (γ (ψ₁ n))).dist_eq, (zpowIsomEquiv a (k_seq i (ψ₁ n))).isometry.dist_eq,
        (α i (r_seq i (ψ₁ n))).dist_eq, Real.coe_toNNReal _ (le_max_left 0 _),
        Real.coe_toNNReal _ (le_max_left 0 _)]
      have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
        rw [abs_le]
        rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
        · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
        · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
        · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [max_eq_left ha, max_eq_left hb, sub_self]
          exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      have h := hmax (t_exit i (r_seq i (ψ₁ n)) + s₁) (t_exit i (r_seq i (ψ₁ n)) + s₂)
      have hsub : (t_exit i (r_seq i (ψ₁ n)) + s₁) - (t_exit i (r_seq i (ψ₁ n)) + s₂) = s₁ - s₂ := by ring
      rwa [hsub] at h
    have hL_bdd : ∀ (i : Fin (N + 1)) (n : ℕ),
        dist (γ (ψ₁ n) • L_raw i (ψ₁ n) 0) oH ≤ R_K + A + τ := by
      intro i n
      have hL0 : L_raw i (ψ₁ n) 0 = x_seq i (ψ₁ n) := by
        dsimp only [L_raw, x_seq]
        congr 2; rw [add_zero, max_eq_right (ht_exit i (r_seq i (ψ₁ n)) (hr_mem i (ψ₁ n))).1.le]
      rw [hL0]
      have h1 : dist (γ (ψ₁ n) • x_seq i (ψ₁ n)) (γ (ψ₁ n) • H (base_H (ψ₁ n))) ≤ A + τ := by
        rw [(hiso (γ (ψ₁ n))).dist_eq]
        exact hdist_x_H0h i (ψ₁ n)
      have h2 := hγ_base_bdd (ψ₁ n)
      linarith [dist_triangle (γ (ψ₁ n) • x_seq i (ψ₁ n)) (γ (ψ₁ n) • H (base_H (ψ₁ n))) oH]
    obtain ⟨ψ₂, ℓ_lim, hψ₂, hℓ_lim⟩ := extract_fin_1lip_limit oH
      (fun i n s => γ (ψ₁ n) • L_raw i (ψ₁ n) s) hL_lip (R_K + A + τ) hL_bdd
    have hK_u : IsCompact {u : Fin (N + 1) → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) τ} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    obtain ⟨u_lim, hu_lim_mem, ψ₃, hψ₃, hu_lim⟩ :=
      hK_u.tendsto_subseq (x := fun n i => u_seq i (ψ₁ (ψ₂ n))) (fun n i => hu_mem i (ψ₁ (ψ₂ n)))
    let ψ : ℕ → ℕ := fun n => ψ₁ (ψ₂ (ψ₃ n))
    have hψ_mono : StrictMono ψ := hψ₁.comp (hψ₂.comp hψ₃)
    have hF'_lim' : ∀ u, Filter.Tendsto (fun n => F_seq (ψ n) u) Filter.atTop (nhds (F' u)) :=
      fun u => (hF'_lim u).comp (hψ₂.comp hψ₃).tendsto_atTop
    have hℓ_lim' : ∀ i s, Filter.Tendsto (fun n => γ (ψ n) • L_raw i (ψ n) s) Filter.atTop (nhds (ℓ_lim i s)) :=
      fun i s => (hℓ_lim i s).comp hψ₃.tendsto_atTop
    have hu_lim' : ∀ i, Filter.Tendsto (fun n => u_seq i (ψ n)) Filter.atTop (nhds (u_lim i)) :=
      fun i => (tendsto_pi_nhds.mp hu_lim) i
    -- Verify `F'` is a 2-flat
    have hF'_flat : IsFlat 2 F' := by
      rw [IsFlat, isometry_iff_dist_eq]
      intro u v
      obtain ⟨M, hM⟩ := exists_nat_gt (max (-u 1) (-v 1))
      have hev : (fun n => dist (F_seq (ψ n) u) (F_seq (ψ n) v)) =ᶠ[Filter.atTop] fun _ => dist u v := by
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨M, fun n hn => ?_⟩
        have hψn : (M : ℝ) ≤ (ψ n : ℝ) := by exact_mod_cast le_trans hn (hψ_mono.id_le n)
        have hu1 : 0 ≤ u 1 + h_seq (ψ n) := by
          dsimp only [h_seq]; linarith [le_max_left (-u 1) (-v 1), hH₀_pos]
        have hv1 : 0 ≤ v 1 + h_seq (ψ n) := by
          dsimp only [h_seq]; linarith [le_max_right (-u 1) (-v 1), hH₀_pos]
        dsimp only [F_seq]
        rw [(hiso (γ (ψ n))).dist_eq, hH.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        have hsq : ‖((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, max 0 (u 1 + h_seq (ψ n))]) -
            ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, max 0 (v 1 + h_seq (ψ n))])‖ ^ 2 = ‖u - v‖ ^ 2 := by
          rw [euclid2_norm_sq, euclid2_norm_sq]
          change (u 0 - v 0) ^ 2 + (max 0 (u 1 + h_seq (ψ n)) - max 0 (v 1 + h_seq (ψ n))) ^ 2 =
            (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2
          rw [max_eq_right hu1, max_eq_right hv1]
          ring
        nlinarith [norm_nonneg (((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, max 0 (u 1 + h_seq (ψ n))]) -
          ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, max 0 (v 1 + h_seq (ψ n))])), norm_nonneg (u - v)]
      exact tendsto_nhds_unique (((hF'_lim' u).dist (hF'_lim' v)).congr' hev) tendsto_const_nhds
    have hF'_conv := isClosedConvex_range_flat hcat hF'_flat
    have hF'_ne : (Set.range F').Nonempty := ⟨F' 0, ⟨0, rfl⟩⟩
    -- Verify each `ℓ_lim i` is a geodesic line at constant distance `A` from `F'` and parallel to
    -- `v_dir i = (cos (θ i), sin (θ i))`
    let v_dir : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) := fun i =>
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (θ i), Real.sin (θ i)]
    have hv_dir_norm : ∀ i, ‖v_dir i‖ = 1 := fun i => by
      have hsq : ‖v_dir i‖ ^ 2 = 1 := by
        rw [euclid2_norm_sq]; change Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 = 1
        linarith [Real.sin_sq_add_cos_sq (θ i)]
      nlinarith [norm_nonneg (v_dir i)]
    have hℓ_line : ∀ i, IsGeodesicLine (ℓ_lim i) := by
      intro i s₁ s₂
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        (Filter.tendsto_atTop.mp ((ht_top i).comp hψ_mono.tendsto_atTop) (max (-s₁) (-s₂)))
      have hev : (fun n => dist (γ (ψ n) • L_raw i (ψ n) s₁) (γ (ψ n) • L_raw i (ψ n) s₂)) =ᶠ[Filter.atTop]
          fun _ => |s₁ - s₂| := by
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨M, fun n hn => ?_⟩
        have htM := hM n hn
        dsimp only [Function.comp_apply] at htM
        have h1 : 0 ≤ t_exit i (r_seq i (ψ n)) + s₁ := by linarith [le_max_left (-s₁) (-s₂)]
        have h2 : 0 ≤ t_exit i (r_seq i (ψ n)) + s₂ := by linarith [le_max_right (-s₁) (-s₂)]
        dsimp only [L_raw]
        rw [(hiso (γ (ψ n))).dist_eq, (zpowIsomEquiv a (k_seq i (ψ n))).isometry.dist_eq,
          (α i (r_seq i (ψ n))).dist_eq, max_eq_right h1, max_eq_right h2,
          Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
        have : (t_exit i (r_seq i (ψ n)) + s₁) - (t_exit i (r_seq i (ψ n)) + s₂) = s₁ - s₂ := by ring
        rw [this]
      exact tendsto_nhds_unique (((hℓ_lim' i s₁).dist (hℓ_lim' i s₂)).congr' hev) tendsto_const_nhds
    have hℓ_dist_F' : ∀ i s, Metric.infDist (ℓ_lim i s) (Set.range F') = A := by
      intro i s
      apply le_antisymm
      · -- Upper bound: project `L_raw i (ψ n) s` to `H`, shift to `F_seq`, extract limit in `ℝ²`
        let w_n : ℕ → HalfPlane := fun n => πH (L_raw i (ψ n) s)
        have hdist_wn : ∀ n, t_exit i (r_seq i (ψ n)) + s ≥ 0 →
            dist (L_raw i (ψ n) s) (H (w_n n)) ≤ A + r_seq i (ψ n) * |s| := by
          intro n hnn
          dsimp only [w_n]
          rw [hπH, dist_nearestProj_eq_infDist]
          dsimp only [L_raw]
          rw [ha_infDist, max_eq_right hnn]
          have hslope := convex_zero_slope_bound (hg0 i (r_seq i (ψ n)))
            (fun _ _ => Metric.infDist_nonneg) (hg_conv i (r_seq i (ψ n)))
            (hg_lin i (r_seq i (ψ n)) ⟨(hr_mem i (ψ n)).1.le, (hr_mem i (ψ n)).2⟩)
            hnn (ht_exit i (r_seq i (ψ n)) (hr_mem i (ψ n))).1.le
          have hsub : (t_exit i (r_seq i (ψ n)) + s) - t_exit i (r_seq i (ψ n)) = s := by ring
          rw [(ht_exit i (r_seq i (ψ n)) (hr_mem i (ψ n))).2.1, hsub] at hslope
          have h1 := (abs_le.mp hslope).2
          exact by dsimp only [g] at h1; linarith
        -- `w_n n - (0, h_seq (ψ n))` stays in a bounded ball of `ℝ²`
        let p_n : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(w_n n).1 0, (w_n n).1 1 - h_seq (ψ n)]
        have hp_bdd : ∀ n, ‖p_n n‖ ≤ τ + |s| + 2 * A + 1 := by
          intro n
          have h1 : ‖p_n n‖ = dist (w_n n) (base_H (ψ n)) := by
            change ‖p_n n‖ = dist (w_n n).1 (base_H (ψ n)).1
            rw [dist_eq_norm]
            congr 1; ext j; fin_cases j
            · change (w_n n).1 0 = (w_n n).1 0 - 0; ring
            · rfl
          rw [h1, ← hH.dist_eq, hπH]
          have h2 : dist (nearestProj hH_conv.1 hH_ne (L_raw i (ψ n) s))
              (nearestProj hH_conv.1 hH_ne (x_seq i (ψ n))) ≤ |s| := by
            have hL0 : L_raw i (ψ n) 0 = x_seq i (ψ n) := by
              dsimp only [L_raw, x_seq]; congr 2
              rw [add_zero, max_eq_right (ht_exit i (r_seq i (ψ n)) (hr_mem i (ψ n))).1.le]
            have hdist_L : dist (L_raw i (ψ n) s) (L_raw i (ψ n) 0) ≤ |s| := by
              have h := hL_lip i (ψ₂ (ψ₃ n)) s 0
              rw [(hiso (γ (ψ n))).dist_eq, sub_zero] at h
              exact h
            calc dist (nearestProj hH_conv.1 hH_ne (L_raw i (ψ n) s))
                  (nearestProj hH_conv.1 hH_ne (x_seq i (ψ n)))
                ≤ dist (L_raw i (ψ n) s) (x_seq i (ψ n)) := nearestProj_lipschitz hcat hH_conv hH_ne _ _
              _ = dist (L_raw i (ψ n) s) (L_raw i (ψ n) 0) := by rw [hL0]
              _ ≤ |s| := hdist_L
          have h3 : dist (nearestProj hH_conv.1 hH_ne (x_seq i (ψ n))) (H (base_H (ψ n))) ≤ τ + 2 * A := by
            have ha := dist_triangle (nearestProj hH_conv.1 hH_ne (x_seq i (ψ n))) (x_seq i (ψ n))
              (H (base_H (ψ n)))
            rw [dist_comm (nearestProj hH_conv.1 hH_ne (x_seq i (ψ n))) (x_seq i (ψ n)),
              dist_nearestProj_eq_infDist] at ha
            have hb : Metric.infDist (x_seq i (ψ n)) (Set.range H) = A := by
              dsimp only [x_seq]; rw [ha_infDist]
              exact (ht_exit i (r_seq i (ψ n)) (hr_mem i (ψ n))).2.1
            have hc := hdist_x_H0h i (ψ n)
            linarith
          have ht := dist_triangle (nearestProj hH_conv.1 hH_ne (L_raw i (ψ n) s))
            (nearestProj hH_conv.1 hH_ne (x_seq i (ψ n))) (H (base_H (ψ n)))
          linarith
        obtain ⟨p_lim, _, φ, hφ_mono, hp_lim⟩ :=
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (τ + |s| + 2 * A + 1)).tendsto_subseq
            (x := p_n) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact hp_bdd n)
        have hF_p_lim : Filter.Tendsto (fun n => F_seq (ψ (φ n)) (p_n (φ n))) Filter.atTop (nhds (F' p_lim)) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hp_lim (δ / 2) (by linarith)
          obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp ((hF'_lim' p_lim).comp hφ_mono.tendsto_atTop)
            (δ / 2) (by linarith)
          refine ⟨max M₁ M₂, fun n hn => ?_⟩
          have h1 : dist (F_seq (ψ (φ n)) (p_n (φ n))) (F_seq (ψ (φ n)) p_lim) < δ / 2 :=
            (hF_lip (ψ (φ n)) (p_n (φ n)) p_lim).trans_lt (hM₁ n (le_trans (le_max_left _ _) hn))
          have h2 : dist (F_seq (ψ (φ n)) p_lim) (F' p_lim) < δ / 2 :=
            hM₂ n (le_trans (le_max_right _ _) hn)
          linarith [dist_triangle (F_seq (ψ (φ n)) (p_n (φ n))) (F_seq (ψ (φ n)) p_lim) (F' p_lim)]
        have hF_p_eq : ∀ n, F_seq (ψ n) (p_n n) = γ (ψ n) • H (w_n n) := fun n => by
          dsimp only [F_seq, p_n]
          congr 2; apply Subtype.ext; ext j; fin_cases j
          · rfl
          · change max 0 ((w_n n).1 1 - h_seq (ψ n) + h_seq (ψ n)) = (w_n n).1 1
            rw [sub_add_cancel, max_eq_right (w_n n).2]
        have hdist_lim : dist (ℓ_lim i s) (F' p_lim) ≤ A := by
          have hl := ((hℓ_lim' i s).comp hφ_mono.tendsto_atTop).dist hF_p_lim
          have hr : Filter.Tendsto (fun n => A + r_seq i (ψ (φ n)) * |s|) Filter.atTop (nhds A) := by
            have h0 : Filter.Tendsto (fun n => r_seq i (ψ (φ n)) * |s|) Filter.atTop (nhds 0) := by
              simpa using ((hr_tendsto i).comp (hψ_mono.comp hφ_mono).tendsto_atTop).mul tendsto_const_nhds
            simpa using tendsto_const_nhds.add h0
          refine le_of_tendsto_of_tendsto hl hr ?_
          obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
            (Filter.tendsto_atTop.mp ((ht_top i).comp (hψ_mono.comp hφ_mono).tendsto_atTop) (-s))
          rw [Filter.EventuallyLE, Filter.eventually_atTop]
          refine ⟨M, fun n hn => ?_⟩
          dsimp only [Function.comp_apply]
          rw [hF_p_eq (φ n), (hiso (γ (ψ (φ n)))).dist_eq]
          have hM_n := hM n hn
          dsimp only [Function.comp_apply] at hM_n
          exact hdist_wn (φ n) (by linarith)
        exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self p_lim)).trans hdist_lim
      · -- Lower bound: for every `u ∈ ℝ²`, `A ≤ dist (ℓ_lim i s) (F' u)`
        refine (Metric.le_infDist hF'_ne).mpr ?_
        rintro _ ⟨u, rfl⟩
        have hl := (hℓ_lim' i s).dist (hF'_lim' u)
        have hlo : Filter.Tendsto (fun n => A - r_seq i (ψ n) * |s|) Filter.atTop (nhds A) := by
          have h0 : Filter.Tendsto (fun n => r_seq i (ψ n) * |s|) Filter.atTop (nhds 0) := by
            simpa using ((hr_tendsto i).comp hψ_mono.tendsto_atTop).mul tendsto_const_nhds
          simpa using tendsto_const_nhds.sub h0
        refine le_of_tendsto_of_tendsto hlo hl ?_
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
          (Filter.tendsto_atTop.mp ((ht_top i).comp hψ_mono.tendsto_atTop) (-s))
        rw [Filter.EventuallyLE, Filter.eventually_atTop]
        refine ⟨M, fun n hn => ?_⟩
        have hM_n := hM n hn
        dsimp only [Function.comp_apply] at hM_n
        have hnn : 0 ≤ t_exit i (r_seq i (ψ n)) + s := by linarith
        dsimp only [F_seq]
        rw [(hiso (γ (ψ n))).dist_eq]
        have hge1 : Metric.infDist (L_raw i (ψ n) s) (Set.range H) ≤
            dist (L_raw i (ψ n) s) (H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u 0, max 0 (u 1 + h_seq (ψ n))],
              le_max_left 0 _⟩) := Metric.infDist_le_dist_of_mem ⟨_, rfl⟩
        have hge2 : A - r_seq i (ψ n) * |s| ≤ Metric.infDist (L_raw i (ψ n) s) (Set.range H) := by
          dsimp only [L_raw]
          rw [ha_infDist, max_eq_right hnn]
          have hslope := convex_zero_slope_bound (hg0 i (r_seq i (ψ n)))
            (fun _ _ => Metric.infDist_nonneg) (hg_conv i (r_seq i (ψ n)))
            (hg_lin i (r_seq i (ψ n)) ⟨(hr_mem i (ψ n)).1.le, (hr_mem i (ψ n)).2⟩)
            hnn (ht_exit i (r_seq i (ψ n)) (hr_mem i (ψ n))).1.le
          have hsub : (t_exit i (r_seq i (ψ n)) + s) - t_exit i (r_seq i (ψ n)) = s := by ring
          rw [(ht_exit i (r_seq i (ψ n)) (hr_mem i (ψ n))).2.1, hsub] at hslope
          have h1 := (abs_le.mp hslope).1
          dsimp only [g] at h1; linarith
        linarith
    -- Identify the direction of `ℓ_lim i` as `v_dir i`
    have hℓ_par_dir : ∀ i, ∃ C : ℝ, ∀ s : ℝ, dist (ℓ_lim i s) (F' (s • v_dir i)) ≤ C := by
      intro i
      -- Step A: for `s ≥ 0`, `dist (ℓ_lim i s) (F' (u_lim i • e₀ + s • v_dir i)) ≤ A`
      have hpos_est : ∀ s : ℝ, 0 ≤ s →
          dist (ℓ_lim i s) (F' ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![u_lim i + s * Real.cos (θ i), s * Real.sin (θ i)])) ≤ A := by
        intro s hs
        let target : EuclideanSpace ℝ (Fin 2) :=
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u_lim i + s * Real.cos (θ i), s * Real.sin (θ i)]
        let seq_pt : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u_seq i (ψ n) + s * Real.cos (θ i), s * Real.sin (θ i)]
        have hseq_lim : Filter.Tendsto seq_pt Filter.atTop (nhds target) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hu_lim' i) δ hδ
          refine ⟨M, fun n hn => ?_⟩
          rw [dist_eq_norm]
          have hsq : ‖seq_pt n - target‖ ^ 2 = (u_seq i (ψ n) - u_lim i) ^ 2 := by
            rw [euclid2_norm_sq]
            change ((u_seq i (ψ n) + s * Real.cos (θ i)) - (u_lim i + s * Real.cos (θ i))) ^ 2 +
              (s * Real.sin (θ i) - s * Real.sin (θ i)) ^ 2 = _
            ring
          have hd := hM n hn
          rw [Real.dist_eq] at hd
          have hnorm_eq : ‖seq_pt n - target‖ = |u_seq i (ψ n) - u_lim i| := by
            rw [← Real.sqrt_sq (norm_nonneg (seq_pt n - target)), hsq, Real.sqrt_sq_eq_abs]
          linarith
        have hF_seq_lim : Filter.Tendsto (fun n => F_seq (ψ n) (seq_pt n)) Filter.atTop (nhds (F' target)) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hseq_lim (δ / 2) (by linarith)
          obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp (hF'_lim' target) (δ / 2) (by linarith)
          refine ⟨max M₁ M₂, fun n hn => ?_⟩
          have h1 : dist (F_seq (ψ n) (seq_pt n)) (F_seq (ψ n) target) < δ / 2 :=
            (hF_lip (ψ n) (seq_pt n) target).trans_lt (hM₁ n (le_trans (le_max_left _ _) hn))
          have h2 : dist (F_seq (ψ n) target) (F' target) < δ / 2 :=
            hM₂ n (le_trans (le_max_right _ _) hn)
          linarith [dist_triangle (F_seq (ψ n) (seq_pt n)) (F_seq (ψ n) target) (F' target)]
        have hl := (hℓ_lim' i s).dist hF_seq_lim
        have hr : Filter.Tendsto (fun n => A + r_seq i (ψ n) * s) Filter.atTop (nhds A) := by
          have h0 : Filter.Tendsto (fun n => r_seq i (ψ n) * s) Filter.atTop (nhds 0) := by
            simpa using ((hr_tendsto i).comp hψ_mono.tendsto_atTop).mul tendsto_const_nhds
          simpa using tendsto_const_nhds.add h0
        refine le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall fun n => ?_)
        have hF_eq : F_seq (ψ n) (seq_pt n) =
            γ (ψ n) • H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm
              ![u_seq i (ψ n) + s * Real.cos (θ i), h_seq (ψ n) + s * Real.sin (θ i)], by
              change 0 ≤ h_seq (ψ n) + s * Real.sin (θ i)
              have hsin_nn : 0 ≤ Real.sin (θ i) := Real.sin_nonneg_of_nonneg_of_le_pi (hθ0 i).le (hθpi i).le
              have hh_nn : 0 ≤ h_seq (ψ n) := by dsimp only [h_seq]; positivity
              positivity⟩ := by
          dsimp only [F_seq, seq_pt]
          congr 2; apply Subtype.ext; ext j; fin_cases j
          · rfl
          · change max 0 (s * Real.sin (θ i) + h_seq (ψ n)) = h_seq (ψ n) + s * Real.sin (θ i)
            have hsin_nn : 0 ≤ Real.sin (θ i) := Real.sin_nonneg_of_nonneg_of_le_pi (hθ0 i).le (hθpi i).le
            have hh_nn : 0 ≤ h_seq (ψ n) := by dsimp only [h_seq]; positivity
            rw [max_eq_right (by positivity), add_comm]
        dsimp only
        rw [hF_eq, (hiso (γ (ψ n))).dist_eq]
        exact hL_dir_est i (ψ n) s hs
      -- Step B: Project `ℓ_lim i` to `F'` (a geodesic line in `ℝ²`!), identify its direction as `v_dir i`
      obtain ⟨_, hproj_line⟩ := proj_line_of_bdd_dist hcat hF'_conv hF'_ne (hℓ_line i)
        (B := A) (fun s => (hℓ_dist_F' i s).le)
      have hex_coord : ∀ s : ℝ, ∃ w : EuclideanSpace ℝ (Fin 2),
          F' w = nearestProj hF'_conv.1 hF'_ne (ℓ_lim i s) := fun s =>
        nearestProj_mem hF'_conv.1 hF'_ne (ℓ_lim i s)
      choose coord hcoord using hex_coord
      have hcoord_line : IsGeodesicLine coord := fun s₁ s₂ => by
        rw [← hF'_flat.dist_eq, hcoord s₁, hcoord s₂]
        exact hproj_line s₁ s₂
      obtain ⟨w, hw_norm, hw_aff⟩ := euclid2_line_affine hcoord_line
      have hw_eq : w = v_dir i := by
        -- For all `s ≥ 0`, `‖(coord 0 + s • w) - (u_lim i • e₀ + s • v_dir i)‖ ≤ 2 A`
        let u₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u_lim i, 0]
        have hdiff_bdd : ∀ s : ℝ, 0 ≤ s → ‖s • (w - v_dir i)‖ ≤ 2 * A + ‖coord 0 - u₀‖ := by
          intro s hs
          have h1 : dist (coord s) (u₀ + s • v_dir i) ≤ 2 * A := by
            rw [← hF'_flat.dist_eq, hcoord s]
            have hu_eq : u₀ + s • v_dir i = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
                ![u_lim i + s * Real.cos (θ i), s * Real.sin (θ i)] := by
              ext j; fin_cases j
              · change u_lim i + s * Real.cos (θ i) = u_lim i + s * Real.cos (θ i); rfl
              · change 0 + s * Real.sin (θ i) = s * Real.sin (θ i); ring
            rw [hu_eq]
            have ha := hpos_est s hs
            have hb : dist (nearestProj hF'_conv.1 hF'_ne (ℓ_lim i s)) (ℓ_lim i s) = A := by
              rw [dist_comm, dist_nearestProj_eq_infDist, hℓ_dist_F' i s]
            linarith [dist_triangle (nearestProj hF'_conv.1 hF'_ne (ℓ_lim i s)) (ℓ_lim i s)
              (F' ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u_lim i + s * Real.cos (θ i), s * Real.sin (θ i)]))]
          rw [hw_aff s, dist_eq_norm] at h1
          have heq : s • (w - v_dir i) = ((coord 0 + s • w) - (u₀ + s • v_dir i)) - (coord 0 - u₀) := by
            module
          rw [heq]
          exact (norm_sub_le _ _).trans (by linarith)
        by_contra hne
        have hpos : 0 < ‖w - v_dir i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        obtain ⟨S, hS⟩ := exists_nat_gt ((2 * A + ‖coord 0 - u₀‖ + 1) / ‖w - v_dir i‖)
        have h1 := hdiff_bdd (S : ℝ) (Nat.cast_nonneg S)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg S)] at h1
        have h2 := (div_lt_iff₀ hpos).mp hS
        linarith
      refine ⟨A + ‖coord 0‖, fun s => ?_⟩
      have h1 : dist (ℓ_lim i s) (F' (coord s)) = A := by
        rw [hcoord s, dist_nearestProj_eq_infDist, hℓ_dist_F' i s]
      have h2 : dist (F' (coord s)) (F' (s • v_dir i)) = ‖coord 0‖ := by
        rw [hF'_flat.dist_eq, hw_aff s, hw_eq, dist_eq_norm]
        have : (coord 0 + s • v_dir i) - s • v_dir i = coord 0 := by abel
        rw [this]
      linarith [dist_triangle (ℓ_lim i s) (F' (coord s)) (F' (s • v_dir i))]
    -- Non-parallelism of `v_dir i` and `v_dir j` for `i ≠ j`
    have hv_np : ∀ i j : Fin (N + 1), i ≠ j → ¬ ∃ c : ℝ, v_dir i = c • v_dir j := by
      intro i j hij ⟨c, hc⟩
      have hc_abs : |c| = 1 := by
        have h := congrArg (‖·‖) hc
        rw [hv_dir_norm i, norm_smul, Real.norm_eq_abs, hv_dir_norm j, mul_one] at h
        exact h.symm
      have hsin_eq : Real.sin (θ i) = c * Real.sin (θ j) := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
        exact h
      have hc_pos : 0 < c := by
        have hsi : 0 < Real.sin (θ i) := Real.sin_pos_of_pos_of_lt_pi (hθ0 i) (hθpi i)
        have hsj : 0 < Real.sin (θ j) := Real.sin_pos_of_pos_of_lt_pi (hθ0 j) (hθpi j)
        nlinarith
      have hc1 : c = 1 := by rw [abs_of_pos hc_pos] at hc_abs; exact hc_abs
      have hcos_eq : Real.cos (θ i) = Real.cos (θ j) := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc
        change Real.cos (θ i) = c * Real.cos (θ j) at h
        rw [hc1, one_mul] at h
        exact h
      have hθ_eq : θ i = θ j :=
        Real.injOn_cos ⟨(hθ0 i).le, (hθpi i).le⟩ ⟨(hθ0 j).le, (hθpi j).le⟩ hcos_eq
      apply hij
      apply hp_inj
      rw [hpeq i, hpeq j]
      ext t; simp [halfPlaneOriginRay, halfPlanePolar, hθ_eq]
    -- Apply `lemma_rt_separation` to `ℓ_lim i 0` and `ℓ_lim j 0` for `i ≠ j`
    have hsep : ∀ i j : Fin (N + 1), i ≠ j → 2 ≤ dist (ℓ_lim i 0) (ℓ_lim j 0) := fun i j hij =>
      lemma_rt_separation hcat hIn hΛ F' hF'_flat (v_dir i) (v_dir j)
        (hv_dir_norm i) (hv_dir_norm j) (hv_np i j hij)
        (ℓ_lim i 0) (ℓ_lim j 0) (hℓ_dist_F' i 0) (hℓ_dist_F' j 0)
        (ℓ_lim i) (hℓ_line i) rfl (hℓ_par_dir i)
        (ℓ_lim j) (hℓ_line j) rfl (hℓ_par_dir j)
    -- All `ℓ_lim i 0` lie in `closedBall oH (R_K + τ + A + 1)`
    have hin_ball : ∀ i : Fin (N + 1), ℓ_lim i 0 ∈ Metric.closedBall oH (R_K + τ + A + 1) := by
      intro i
      rw [Metric.mem_closedBall]
      have hlim := (hℓ_lim' i 0).dist (tendsto_const_nhds (x := oH))
      have hle : dist (ℓ_lim i 0) oH ≤ R_K + A + τ :=
        le_of_tendsto hlim (Filter.Eventually.of_forall fun n => hL_bdd i (ψ₂ (ψ₃ n)))
      linarith
    have hℓ0_inj : Function.Injective (fun i : Fin (N + 1) => ℓ_lim i 0) := by
      intro i j heq
      by_contra hne
      have h2 := hsep i j hne
      dsimp only at heq
      rw [heq, dist_self] at h2
      linarith
    let S : Finset X := Finset.univ.image (fun i : Fin (N + 1) => ℓ_lim i 0)
    have hS_card : S.card = N + 1 := by
      rw [Finset.card_image_of_injective _ hℓ0_inj, Finset.card_univ, Fintype.card_fin]
    have hS_le : S.card ≤ N_max := by
      refine hN_max S ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hin_ball i
      · intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hsep i j (fun h => hxy (congrArg (fun k => ℓ_lim k 0) h))
    omega
  -- Conclude finiteness of the set of branch points
  have hfin_br : {p : GeodesicRay oH | IsHalfPlaneBranchPoint oH H p}.Finite := by
    by_contra hinf
    have hinf' : Set.Infinite {p : GeodesicRay oH | IsHalfPlaneBranchPoint oH H p} := hinf
    obtain ⟨S, hS_sub, hS_card⟩ := hinf'.exists_subset_card_eq (N_max + 1)
    let e := S.equivFinOfCardEq hS_card
    have hle := hbound_card N_max (fun i => (e.symm i).1)
      (fun i j hij => e.symm.injective (Subtype.ext hij))
      (fun i => hS_sub (e.symm i).2)
    omega
  exact hfin_br

/-- Part 2 of Proposition `prop:rt_period` at basepoint `oH = H 0`: once branch points are
finite, every non-branch interior point of `∂H` is regular. -/
private theorem proposition_rt_period_origin_regular {X : Type} [MetricSpace X]
    [ProperSpace X] (hcat : IsCAT0 X) (hIn : RankTwoPublishedInputs)
    (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    (hfin_br : let oH := H ⟨0, le_rfl⟩
      {p : GeodesicRay oH | IsHalfPlaneBranchPoint oH H p}.Finite) :
    let oH := H ⟨0, le_rfl⟩
    ∀ p ∈ halfPlaneBoundary oH H, p ∉ halfPlaneBoundaryEnds oH H →
      ¬ IsHalfPlaneBranchPoint oH H p → IsHalfPlaneRegularPoint oH H p := by
  intro oH
  have hcat1 := hIn.bh99_cat1_tits oH hcat
  -- Step 2: Every non-branch interior point of `∂H` is regular
  intro p hp_mem hp_not_end hp_not_br
  by_contra hnot_reg
  have hex_q : ∀ k : ℕ, ∃ q : GeodesicRay oH,
      titsAngle p q < min (1 / ((k : ℝ) + 1)) (Real.pi / 2) ∧ q ∉ halfPlaneBoundary oH H := by
    intro k
    by_contra hall; push Not at hall
    exact hnot_reg ⟨hp_mem, min (1 / ((k : ℝ) + 1)) (Real.pi / 2),
      lt_min (by positivity) (by positivity), hall⟩
  choose q hq_ang hq_out using hex_q
  -- For each `k`, take the unique geodesic `γ k` from `p` to `q k` and let `p_k` be its last point in `∂H`
  have hex_pk : ∀ k : ℕ, ∃ pk : GeodesicRay oH,
      pk ∈ halfPlaneBoundary oH H ∧
      titsAngle p pk < 1 / ((k : ℝ) + 1) ∧
      ∃ (ε : ℝ) (α : ℝ → GeodesicRay oH),
        0 < ε ∧ IsTitsGeodesic pk (α ε) ε α ∧
        ∀ r ∈ Set.Ioc (0 : ℝ) ε, α r ∉ halfPlaneBoundary oH H := by
    intro k
    have hlt_pi : titsAngle p (q k) < Real.pi :=
      lt_of_lt_of_le (lt_of_lt_of_le (hq_ang k) (min_le_right _ _)) (by linarith [Real.pi_pos])
    obtain ⟨γ, hγ, _⟩ := hcat1.2.2.2.2.2.2.2.1 p (q k) hlt_pi
    let L : ℝ := titsAngle p (q k)
    let Sk : Set ℝ := {t ∈ Set.Icc (0 : ℝ) L | γ t ∈ halfPlaneBoundary oH H}
    have h0_Sk : 0 ∈ Sk := ⟨⟨le_rfl, Boundary.titsAngle_nonneg p (q k)⟩, by rw [hγ.2.1]; exact hp_mem⟩
    have hSk_bdd : BddAbove Sk := ⟨L, fun t ht => ht.1.2⟩
    let tk : ℝ := sSup Sk
    have htk_mem : tk ∈ Set.Icc (0 : ℝ) L :=
      ⟨le_csSup hSk_bdd h0_Sk, csSup_le ⟨0, h0_Sk⟩ fun t ht => ht.1.2⟩
    -- Show `γ tk ∈ halfPlaneBoundary oH H` using `isClosed_halfPlaneBoundary_tits`
    have htk_in : γ tk ∈ halfPlaneBoundary oH H := by
      have hex_seq : ∀ n : ℕ, ∃ t ∈ Sk, tk - 1 / ((n : ℝ) + 1) < t := fun n =>
        exists_lt_of_lt_csSup ⟨0, h0_Sk⟩ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose t_seq ht_Sk ht_gt using hex_seq
      refine isClosed_halfPlaneBoundary_tits hcat oH H hH (ξ := fun n => γ (t_seq n))
        (fun n => (ht_Sk n).2) ?_
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      refine ⟨M, fun n hn => ?_⟩
      have hd := hγ.2.2.2 (t_seq n) (ht_Sk n).1 tk htk_mem
      have habs_lt : |t_seq n - tk| < Real.pi := by
        have hle1 : t_seq n ≤ tk := le_csSup hSk_bdd (ht_Sk n)
        have hge0 : 0 ≤ t_seq n := (ht_Sk n).1.1
        have : |t_seq n - tk| ≤ L := abs_le.mpr ⟨by linarith [htk_mem.2], by linarith [htk_mem.1, htk_mem.2]⟩
        linarith
      have hd_lt : titsDist (γ (t_seq n)) (γ tk) < ENNReal.ofReal Real.pi := by
        rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr habs_lt
      have hang_eq : titsAngle (γ (t_seq n)) (γ tk) = |t_seq n - tk| := by
        have h := (hcat1.2.2.2.2.1 (γ (t_seq n)) (γ tk)).1 hd_lt
        rw [hd] at h
        exact ((ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (Boundary.titsAngle_nonneg _ _)).mp h).symm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Boundary.titsAngle_nonneg _ _), hang_eq]
      have hle1 : t_seq n ≤ tk := le_csSup hSk_bdd (ht_Sk n)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
      have hlt1 : tk - t_seq n < 1 / ((n : ℝ) + 1) := by linarith [ht_gt n]
      have hn_ge : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 1 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ hδ).mp hM
        nlinarith
      linarith
    have htk_lt : tk < L := by
      rcases eq_or_lt_of_le htk_mem.2 with heq | hlt
      · rw [heq, hγ.2.2.1] at htk_in
        exact absurd htk_in (hq_out k)
      · exact hlt
    have hang_p_pk : titsAngle p (γ tk) < 1 / ((k : ℝ) + 1) := by
      have hd := hγ.2.2.2 0 ⟨le_rfl, Boundary.titsAngle_nonneg _ _⟩ tk htk_mem
      rw [hγ.2.1, zero_sub, abs_neg, abs_of_nonneg htk_mem.1] at hd
      have hd_lt : titsDist p (γ tk) < ENNReal.ofReal Real.pi := by
        rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr (by linarith)
      have h := (hcat1.2.2.2.2.1 p (γ tk)).1 hd_lt
      rw [hd] at h
      have heq : titsAngle p (γ tk) = tk :=
        ((ENNReal.ofReal_eq_ofReal_iff htk_mem.1 (Boundary.titsAngle_nonneg _ _)).mp h).symm
      rw [heq]
      exact lt_of_lt_of_le htk_lt (le_trans (hq_ang k).le (min_le_left _ _))
    refine ⟨γ tk, htk_in, hang_p_pk, L - tk, fun r => γ (tk + r), by linarith, ?_, ?_⟩
    · refine ⟨by linarith, by simp, by simp, fun s hs t ht => ?_⟩
      have h := hγ.2.2.2 (tk + s) ⟨by linarith [htk_mem.1, hs.1], by linarith [hs.2]⟩
        (tk + t) ⟨by linarith [htk_mem.1, ht.1], by linarith [ht.2]⟩
      have hsub : (tk + s) - (tk + t) = s - t := by ring
      rwa [hsub] at h
    · intro r hr hmem_r
      have hmem_Sk : tk + r ∈ Sk := ⟨⟨by linarith [htk_mem.1, hr.1], by linarith [hr.2]⟩, hmem_r⟩
      have hle := le_csSup hSk_bdd hmem_Sk
      linarith [hr.1]
  choose pk hpk_mem hpk_ang hpk_exit using hex_pk
  -- For large `k`, `pk k ∉ halfPlaneBoundaryEnds oH H`, hence `pk k` is a branch point!
  obtain ⟨θp, hθp0, hθppi, hp_eq⟩ := (mem_halfPlaneBoundary_iff hcat oH H hH p).mp hp_mem
  have hθp0_lt : 0 < θp := by
    rcases eq_or_lt_of_le hθp0 with rfl | hlt
    · exact absurd ((mem_halfPlaneBoundaryEnds_iff hcat oH H hH p).mpr (Or.inl hp_eq)) hp_not_end
    · exact hlt
  have hθppi_lt : θp < Real.pi := by
    rcases eq_or_lt_of_le hθppi with rfl | hlt
    · exact absurd ((mem_halfPlaneBoundaryEnds_iff hcat oH H hH p).mpr (Or.inr hp_eq)) hp_not_end
    · exact hlt
  let margin : ℝ := min θp (Real.pi - θp)
  have hmargin_pos : 0 < margin := lt_min hθp0_lt (by linarith)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / margin)
  have hpk_br : ∀ k ≥ K₀, pk k ∈ {x : GeodesicRay oH | IsHalfPlaneBranchPoint oH H x} := by
    intro k hk
    refine ⟨hpk_mem k, ?_, hpk_exit k⟩
    intro hend
    have hlt_m : titsAngle p (pk k) < margin := by
      have h1 := hpk_ang k
      have hk_ge : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 : 1 / ((k : ℝ) + 1) < margin := by
        rw [div_lt_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ hmargin_pos).mp hK₀
        nlinarith
      linarith
    rcases (mem_halfPlaneBoundaryEnds_iff hcat oH H hH (pk k)).mp hend with heq | heq
    · rw [hp_eq, heq, titsAngle_halfPlaneRay, sub_zero, abs_of_pos hθp0_lt] at hlt_m
      linarith [min_le_left θp (Real.pi - θp)]
    · rw [hp_eq, heq, titsAngle_halfPlaneRay, abs_sub_comm,
        abs_of_pos (show 0 < Real.pi - θp by linarith)] at hlt_m
      linarith [min_le_right θp (Real.pi - θp)]
  -- By finiteness of branch points, some `b` equals `pk k` infinitely often; then `titsAngle p b = 0`, so `p = b`!
  have : Finite {x : GeodesicRay oH | IsHalfPlaneBranchPoint oH H x} := hfin_br.to_subtype
  obtain ⟨b, hb_inf⟩ := Finite.exists_infinite_fiber
    (fun m : ℕ => (⟨pk (m + K₀), hpk_br (m + K₀) (Nat.le_add_left K₀ m)⟩ :
      {x : GeodesicRay oH | IsHalfPlaneBranchPoint oH H x}))
  have hp_eq_b : p = b.1 := by
    have hang0 : titsAngle p b.1 = 0 := by
      apply le_antisymm _ (Boundary.titsAngle_nonneg p b.1)
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      rw [zero_add]
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      have hfreq : ∃ᶠ m in Filter.atTop, pk (m + K₀) = b.1 := by
        have := Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb_inf)
        exact this.mono fun m hm => congrArg Subtype.val hm
      obtain ⟨m, hm_ge, hm_eq⟩ := (Filter.frequently_atTop.mp hfreq) M
      have h1 := hpk_ang (m + K₀)
      rw [hm_eq] at h1
      have h2 : 1 / (((m + K₀ : ℕ) : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ hδ).mp hM
        have hm' : (M : ℝ) ≤ ((m + K₀ : ℕ) : ℝ) := by exact_mod_cast le_trans hm_ge (Nat.le_add_right m K₀)
        nlinarith
      linarith
    have hd0 : titsDist p b.1 = 0 := by
      have hlt : titsDist p b.1 < ENNReal.ofReal Real.pi := by
        by_contra hge; push Not at hge
        have hpi := (hcat1.2.2.2.2.1 p b.1).2 hge
        linarith [Real.pi_pos]
      rw [(hcat1.2.2.2.2.1 p b.1).1 hlt, hang0, ENNReal.ofReal_zero]
    exact (hcat1.2.2.2.1 p b.1).mp hd0
  rw [hp_eq_b] at hp_not_br
  exact hp_not_br b.2

/-- Proposition `prop:rt_period`: Let `H` be a flat half-plane in a cocompact proper CAT(0) space
of flat rank `≤ 2`, and let `a : X ≃ᵢ X` preserve `H` and act on it as a nontrivial translation
`(x, y) ↦ (x + τ, y)` (`τ > 0`). Then `∂H` has only finitely many branch points, and every
other point of `∂H` except possibly the two ends of the boundary line is regular. -/
theorem proposition_rt_period {Γ X : Type} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hcat : IsCAT0 X) (hcoc : IsCocompactAction Γ X) (hrank : HasFlatRankLE X 2)
    (hIn : RankTwoPublishedInputs)
    (o : X) (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    (a : X ≃ᵢ X) (τ : ℝ) (hτ : 0 < τ)
    (ha_trans : ∀ z : HalfPlane,
      a (H z) = H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.1 0 + τ, z.1 1], z.2⟩) :
    {p : GeodesicRay o | IsHalfPlaneBranchPoint o H p}.Finite ∧
    ∀ p ∈ halfPlaneBoundary o H, p ∉ halfPlaneBoundaryEnds o H →
      ¬ IsHalfPlaneBranchPoint o H p → IsHalfPlaneRegularPoint o H p := by
  let oH := H ⟨0, le_rfl⟩
  let e := rayChangeBase hcat o oH
  have hfin0 := proposition_rt_period_origin_finite_branch hcat hcoc hrank hIn H hH a τ hτ ha_trans
  have hreg0 := proposition_rt_period_origin_regular hcat hIn H hH hfin0
  refine ⟨?_, ?_⟩
  · have hpre : {p : GeodesicRay o | IsHalfPlaneBranchPoint o H p} =
        e ⁻¹' {q : GeodesicRay oH | IsHalfPlaneBranchPoint oH H q} := by
      ext p; exact (rayChangeBase_isBranchPoint hcat o oH H p).symm
    rw [hpre]
    exact hfin0.preimage e.injective.injOn
  · intro p hp_mem hp_not_end hp_not_br
    exact (rayChangeBase_isRegularPoint hcat o oH H p).mp
      (hreg0 (e p)
        ((rayChangeBase_mem_halfPlaneBoundary hcat o oH H p).mpr hp_mem)
        (fun h => hp_not_end ((rayChangeBase_mem_halfPlaneBoundaryEnds hcat o oH H p).mp h))
        (fun h => hp_not_br ((rayChangeBase_isBranchPoint hcat o oH H p).mp h)))

/-- Corollary `cor:rt_finite` (taking the conclusion of `lem:rt_two` as a hypothesis):
if `M ⊆ GeodesicRay o` meets every Tits-open subset isometric to an open interval of length
`< π / 2` in at most `2` points, then `M ∩ ∂H` is finite for every periodic flat half-plane `H`. -/
theorem cor_rt_finite_of_two {Γ X : Type} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hcat : IsCAT0 X) (hcoc : IsCocompactAction Γ X) (hrank : HasFlatRankLE X 2)
    (hIn : RankTwoPublishedInputs)
    (o : X) (H : HalfPlane → X) (hH : IsFlatHalfPlane H)
    (a : X ≃ᵢ X) (τ : ℝ) (hτ : 0 < τ)
    (ha_trans : ∀ z : HalfPlane,
      a (H z) = H ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.1 0 + τ, z.1 1], z.2⟩)
    (M : Set (GeodesicRay o))
    (hM_two : ∀ (J : Set (GeodesicRay o)) (lam : ℝ) (φ : ℝ → GeodesicRay o),
      IsTitsOpen J → 0 < lam → lam < Real.pi / 2 →
      J = φ '' Set.Ioo (0 : ℝ) lam →
      (∀ s ∈ Set.Ioo (0 : ℝ) lam, ∀ t ∈ Set.Ioo (0 : ℝ) lam,
        titsDist (φ s) (φ t) = ENNReal.ofReal |s - t|) →
      ∀ p₁ ∈ M ∩ J, ∀ p₂ ∈ M ∩ J, ∀ p₃ ∈ M ∩ J, p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃) :
    (M ∩ halfPlaneBoundary o H).Finite := by
  classical
  obtain ⟨hfin_br, hreg_all⟩ := proposition_rt_period hcat hcoc hrank hIn o H hH a τ hτ ha_trans
  have hcat1 := hIn.bh99_cat1_tits o hcat
  -- Parametrize `∂H` on `[0, π]`
  let ray_of : ℝ → GeodesicRay o := fun θ =>
    if h : 0 ≤ θ ∧ θ ≤ Real.pi then halfPlaneRay hcat o H hH θ h.1 h.2
    else halfPlaneRay hcat o H hH 0 le_rfl Real.pi_pos.le
  have hray_eq : ∀ (θ : ℝ) (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi),
      ray_of θ = halfPlaneRay hcat o H hH θ h0 hpi := fun θ h0 hpi => by
    simp [ray_of, h0, hpi]
  have hray_ang : ∀ θ₁ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ θ₂ ∈ Set.Icc (0 : ℝ) Real.pi,
      titsAngle (ray_of θ₁) (ray_of θ₂) = |θ₁ - θ₂| := fun θ₁ h₁ θ₂ h₂ => by
    rw [hray_eq θ₁ h₁.1 h₁.2, hray_eq θ₂ h₂.1 h₂.2, titsAngle_halfPlaneRay]
  have hray_inj : Set.InjOn ray_of (Set.Icc (0 : ℝ) Real.pi) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have h0 : |θ₁ - θ₂| = 0 := by
      rw [← hray_ang θ₁ h₁ θ₂ h₂, heq, Boundary.titsAngle_self]
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  -- Collect the finite set `S ⊆ [0, π]` consisting of `{0, π/3, 2π/3, π}` and all branch angles
  let B_ang : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) Real.pi | IsHalfPlaneBranchPoint o H (ray_of θ)}
  have hB_fin : B_ang.Finite := by
    refine Set.Finite.of_finite_image (f := ray_of) ?_ (hray_inj.mono fun _ h => h.1)
    exact hfin_br.subset (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ.2)
  let S : Finset ℝ := hB_fin.toFinset ∪ ({0, Real.pi / 3, 2 * Real.pi / 3, Real.pi} : Finset ℝ)
  have hS_sub : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro s hs
    rcases Finset.mem_union.mp hs with h1 | h2
    · exact (hB_fin.mem_toFinset.mp h1).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
  -- Define good pairs `(a, b) ∈ S × S` with `a < b` and `(a, b) ∩ S = ∅`
  let GoodPairs : Finset (ℝ × ℝ) :=
    (S ×ˢ S).filter (fun ab => ab.1 < ab.2 ∧ ∀ s ∈ S, s ∉ Set.Ioo ab.1 ab.2)
  -- Each good pair `(a, b)` gives a Tits-open interval of length `< π / 2` meeting `M` in ≤ 2 points
  have hpair_fin : ∀ ab ∈ GoodPairs, (M ∩ (ray_of '' Set.Ioo ab.1 ab.2)).Finite := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨hprod, hlt, hdisj⟩
    rcases Finset.mem_product.mp hprod with ⟨haS, hbS⟩
    have ha_icc := hS_sub ab.1 haS
    have hb_icc := hS_sub ab.2 hbS
    have hlen_lt : ab.2 - ab.1 < Real.pi / 2 := by
      have h13 : Real.pi / 3 ∉ Set.Ioo ab.1 ab.2 :=
        hdisj (Real.pi / 3) (Finset.mem_union_right _ (by simp))
      have h23 : 2 * Real.pi / 3 ∉ Set.Ioo ab.1 ab.2 :=
        hdisj (2 * Real.pi / 3) (Finset.mem_union_right _ (by simp))
      simp only [Set.mem_Ioo, not_and, not_lt] at h13 h23
      by_cases h1 : ab.1 < Real.pi / 3
      · linarith [h13 h1, ha_icc.1, Real.pi_pos]
      · by_cases h2 : ab.1 < 2 * Real.pi / 3
        · linarith [h23 h2, Real.pi_pos]
        · linarith [hb_icc.2, Real.pi_pos]
    let J : Set (GeodesicRay o) := ray_of '' Set.Ioo ab.1 ab.2
    have hJ_open : IsTitsOpen J := by
      rintro p ⟨θ, hθ_ioo, rfl⟩
      have hθ_icc : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_trans ha_icc.1 hθ_ioo.1.le, le_trans hθ_ioo.2.le hb_icc.2⟩
      have hθ_mem : ray_of θ ∈ halfPlaneBoundary o H :=
        (mem_halfPlaneBoundary_iff hcat o H hH _).mpr ⟨θ, hθ_icc.1, hθ_icc.2, hray_eq θ hθ_icc.1 hθ_icc.2⟩
      have hθ_not_end : ray_of θ ∉ halfPlaneBoundaryEnds o H := by
        intro hend
        rcases (mem_halfPlaneBoundaryEnds_iff hcat o H hH _).mp hend with heq | heq
        · have h0 : θ = 0 := hray_inj hθ_icc ⟨le_rfl, Real.pi_pos.le⟩
            (by rw [heq, hray_eq 0 le_rfl Real.pi_pos.le])
          linarith [hθ_ioo.1, ha_icc.1]
        · have hpi : θ = Real.pi := hray_inj hθ_icc ⟨Real.pi_pos.le, le_rfl⟩
            (by rw [heq, hray_eq Real.pi Real.pi_pos.le le_rfl])
          linarith [hθ_ioo.2, hb_icc.2]
      have hθ_not_br : ¬ IsHalfPlaneBranchPoint o H (ray_of θ) := fun hbr =>
        hdisj θ (Finset.mem_union_left _ (hB_fin.mem_toFinset.mpr ⟨hθ_icc, hbr⟩)) hθ_ioo
      obtain ⟨_, r₁, hr₁, hnbhd⟩ := hreg_all (ray_of θ) hθ_mem hθ_not_end hθ_not_br
      refine ⟨min r₁ (min (θ - ab.1) (ab.2 - θ)), lt_min hr₁ (lt_min (by linarith [hθ_ioo.1]) (by linarith [hθ_ioo.2])),
        fun q hq => ?_⟩
      have hq_mem : q ∈ halfPlaneBoundary o H := hnbhd q (lt_of_lt_of_le hq (min_le_left _ _))
      obtain ⟨θ', hθ'0, hθ'pi, hq_eq⟩ := (mem_halfPlaneBoundary_iff hcat o H hH q).mp hq_mem
      have hq_eq' : q = ray_of θ' := by rw [hq_eq, hray_eq θ' hθ'0 hθ'pi]
      rw [hq_eq', hray_ang θ hθ_icc θ' ⟨hθ'0, hθ'pi⟩] at hq
      have hlt_a : |θ - θ'| < θ - ab.1 := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
      have hlt_b : |θ - θ'| < ab.2 - θ := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
      have habs := abs_lt.mp hlt_a
      have habs' := abs_lt.mp hlt_b
      exact ⟨θ', ⟨by linarith, by linarith⟩, hq_eq'.symm⟩
    let φ : ℝ → GeodesicRay o := fun s => ray_of (ab.1 + s)
    have hJ_eq : J = φ '' Set.Ioo (0 : ℝ) (ab.2 - ab.1) := by
      ext q; constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨θ - ab.1, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by simp [φ]⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨ab.1 + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    have hφ_iso : ∀ s ∈ Set.Ioo (0 : ℝ) (ab.2 - ab.1), ∀ t ∈ Set.Ioo (0 : ℝ) (ab.2 - ab.1),
        titsDist (φ s) (φ t) = ENNReal.ofReal |s - t| := by
      intro s hs t ht
      have hs_icc : ab.1 + s ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [ha_icc.1, hs.1], by linarith [hb_icc.2, hs.2]⟩
      have ht_icc : ab.1 + t ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [ha_icc.1, ht.1], by linarith [hb_icc.2, ht.2]⟩
      have hang : titsAngle (φ s) (φ t) = |s - t| := by
        dsimp only [φ]
        rw [hray_ang _ hs_icc _ ht_icc]
        have : (ab.1 + s) - (ab.1 + t) = s - t := by ring
        rw [this]
      have hlt_pi : titsAngle (φ s) (φ t) < Real.pi := by
        rw [hang]
        have : |s - t| ≤ ab.2 - ab.1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
        linarith [Real.pi_pos]
      have hd_lt : titsDist (φ s) (φ t) < ENNReal.ofReal Real.pi := by
        by_contra hge; push Not at hge
        linarith [(hcat1.2.2.2.2.1 (φ s) (φ t)).2 hge]
      rw [(hcat1.2.2.2.2.1 (φ s) (φ t)).1 hd_lt, hang]
    have htwo := hM_two J (ab.2 - ab.1) φ hJ_open (by linarith) hlen_lt hJ_eq hφ_iso
    -- A set in which any 3 elements have a repetition has at most 2 elements, hence is finite
    by_cases hne : (M ∩ J).Nonempty
    · obtain ⟨p₁, hp₁⟩ := hne
      by_cases hne2 : ((M ∩ J) \ {p₁}).Nonempty
      · obtain ⟨p₂, hp₂⟩ := hne2
        refine (Set.finite_singleton p₁ |>.union (Set.finite_singleton p₂)).subset ?_
        intro q hq
        rcases htwo p₁ hp₁ p₂ hp₂.1 q hq with h12 | h1q | h2q
        · exact absurd h12.symm hp₂.2
        · exact Or.inl h1q.symm
        · exact Or.inr h2q.symm
      · rw [Set.not_nonempty_iff_eq_empty] at hne2
        refine (Set.finite_singleton p₁).subset fun q hq => ?_
        by_contra hne_q
        have : q ∈ (M ∩ J) \ {p₁} := ⟨hq, hne_q⟩
        rw [hne2] at this; exact this
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]; exact Set.finite_empty
  -- Cover `M ∩ ∂H` by `ray_of '' S` and the finite union over `GoodPairs`
  have hcov : M ∩ halfPlaneBoundary o H ⊆
      (ray_of '' (S : Set ℝ)) ∪ ⋃ ab ∈ GoodPairs, (M ∩ (ray_of '' Set.Ioo ab.1 ab.2)) := by
    intro p ⟨hpM, hpH⟩
    obtain ⟨θ, hθ0, hθpi, hp_eq⟩ := (mem_halfPlaneBoundary_iff hcat o H hH p).mp hpH
    have hp_eq' : p = ray_of θ := by rw [hp_eq, hray_eq θ hθ0 hθpi]
    by_cases hθS : θ ∈ S
    · exact Or.inl ⟨θ, hθS, hp_eq'.symm⟩
    · right
      have hθ0_lt : 0 < θ := by
        rcases eq_or_lt_of_le hθ0 with rfl | hlt
        · exact absurd (Finset.mem_union_right _ (by simp)) hθS
        · exact hlt
      have hθpi_lt : θ < Real.pi := by
        rcases eq_or_lt_of_le hθpi with rfl | hlt
        · exact absurd (Finset.mem_union_right _ (by simp)) hθS
        · exact hlt
      let S_lo : Finset ℝ := S.filter (· < θ)
      let S_hi : Finset ℝ := S.filter (θ < ·)
      have hlo_ne : S_lo.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp), hθ0_lt⟩⟩
      have hhi_ne : S_hi.Nonempty :=
        ⟨Real.pi, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp), hθpi_lt⟩⟩
      let a' : ℝ := S_lo.max' hlo_ne
      let b' : ℝ := S_hi.min' hhi_ne
      have ha'_mem : a' ∈ S_lo := Finset.max'_mem S_lo hlo_ne
      have hb'_mem : b' ∈ S_hi := Finset.min'_mem S_hi hhi_ne
      have ha'_S : a' ∈ S := (Finset.mem_filter.mp ha'_mem).1
      have ha'_lt : a' < θ := (Finset.mem_filter.mp ha'_mem).2
      have hb'_S : b' ∈ S := (Finset.mem_filter.mp hb'_mem).1
      have hb'_gt : θ < b' := (Finset.mem_filter.mp hb'_mem).2
      have hgood : (a', b') ∈ GoodPairs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha'_S, hb'_S⟩, lt_trans ha'_lt hb'_gt, ?_⟩
        intro s hs ⟨hs1, hs2⟩
        rcases lt_trichotomy s θ with hst | rfl | hst
        · linarith [Finset.le_max' S_lo s (Finset.mem_filter.mpr ⟨hs, hst⟩)]
        · exact hθS hs
        · linarith [Finset.min'_le S_hi s (Finset.mem_filter.mpr ⟨hs, hst⟩)]
      exact Set.mem_iUnion₂.mpr ⟨(a', b'), hgood, hpM, ⟨θ, ⟨ha'_lt, hb'_gt⟩, hp_eq'.symm⟩⟩
  refine ((S.finite_toSet.image ray_of).union ?_).subset hcov
  exact GoodPairs.finite_toSet.biUnion fun ab hab => hpair_fin ab hab

/-! ### Section 5: No Accumulation Lemma (`lem:rt_no_accum`) -/

/-- Antipodal symmetry of Tits angles between two lines in a 2-flat `F`:
if `(η₁, η₁')` are endpoints of `t ↦ F (p₁ + t • v)` and `(η₂, η₂')` are endpoints of
`t ↦ F (p₂ + t • w)`, then `∠_T(η₁, η₂) = ∠_T(η₁', η₂')` and `∠_T(η₁, η₂') = ∠_T(η₁', η₂)`. -/
private lemma titsAngle_flat_antipodes {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X)
    (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F)
    (p₁ p₂ v w : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (η₁ η₁' η₂ η₂' : GeodesicRay o)
    (h₁ : LineHasEndpoints (fun t => F (p₁ + t • v)) η₁ η₁')
    (h₂ : LineHasEndpoints (fun t => F (p₂ + t • w)) η₂ η₂') :
    titsAngle η₁ η₂ = titsAngle η₁' η₂' ∧ titsAngle η₁ η₂' = titsAngle η₁' η₂ := by
  let oF := F 0
  let mkRay : EuclideanSpace ℝ (Fin 2) → (u : EuclideanSpace ℝ (Fin 2)) → ‖u‖ = 1 → GeodesicRay oF :=
    fun _ u hu => ⟨fun t => F ((t : ℝ) • u), by simp [oF], fun s t => by
      rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]⟩
  have hneg : ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1),
      titsAngle (mkRay 0 u₁ hu₁) (mkRay 0 u₂ hu₂) =
        titsAngle (mkRay 0 (-u₁) (by rwa [norm_neg])) (mkRay 0 (-u₂) (by rwa [norm_neg])) := by
    intro u₁ u₂ hu₁ hu₂
    unfold titsAngle
    congr 2
    refine iSup_congr fun t => ?_
    congr 1
    change dist (F (t.1 • u₁)) (F (t.1 • u₂)) = dist (F (t.1 • (-u₁))) (F (t.1 • (-u₂)))
    rw [hF.dist_eq, hF.dist_eq, dist_eq_norm, dist_eq_norm]
    have : t.1 • (-u₁) - t.1 • (-u₂) = -(t.1 • u₁ - t.1 • u₂) := by module
    rw [this, norm_neg]
  have hrc : ∀ (q : GeodesicRay o) (p u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1),
      (∃ C : ℝ, ∀ t : NNReal, dist (F (p + (t : ℝ) • u)) (q t) ≤ C) →
      rayChangeBase hcat o oF q = mkRay 0 u hu := by
    intro q p u hu ⟨C, hC⟩
    symm
    refine rayChangeBaseFun_unique hcat ⟨C + ‖p‖, fun t => ?_⟩
    have h1 : dist (F ((t : ℝ) • u)) (F (p + (t : ℝ) • u)) = ‖p‖ := by
      rw [hF.dist_eq, dist_eq_norm]
      have : (t : ℝ) • u - (p + (t : ℝ) • u) = -p := by abel
      rw [this, norm_neg]
    linarith [dist_triangle (F ((t : ℝ) • u)) (F (p + (t : ℝ) • u)) (q t), hC t]
  have hv' : ‖-v‖ = 1 := by rwa [norm_neg]
  have hw' : ‖-w‖ = 1 := by rwa [norm_neg]
  have he1 : rayChangeBase hcat o oF η₁ = mkRay 0 v hv := hrc η₁ p₁ v hv h₁.1
  have he1' : rayChangeBase hcat o oF η₁' = mkRay 0 (-v) hv' := by
    refine hrc η₁' p₁ (-v) hv' ?_
    rcases h₁.2 with ⟨C, hC⟩
    exact ⟨C, fun t => by simpa [smul_neg, neg_smul] using hC t⟩
  have he2 : rayChangeBase hcat o oF η₂ = mkRay 0 w hw := hrc η₂ p₂ w hw h₂.1
  have he2' : rayChangeBase hcat o oF η₂' = mkRay 0 (-w) hw' := by
    refine hrc η₂' p₂ (-w) hw' ?_
    rcases h₂.2 with ⟨C, hC⟩
    exact ⟨C, fun t => by simpa [smul_neg, neg_smul] using hC t⟩
  constructor
  · rw [← titsAngle_rayChangeBase hcat o oF η₁ η₂, ← titsAngle_rayChangeBase hcat o oF η₁' η₂',
      he1, he2, he1', he2']
    exact hneg v w hv hw
  · rw [← titsAngle_rayChangeBase hcat o oF η₁ η₂', ← titsAngle_rayChangeBase hcat o oF η₁' η₂,
      he1, he2', he1', he2]
    have h := hneg v (-w) hv hw'
    simpa [neg_neg] using h

/-- Lemma `lem:rt_no_accum`: Let `X` be a proper CAT(0) space of flat rank `≤ 2` with a cocompact
isometry group, and let `g : X ≃ᵢ X` be a hyperbolic isometry with axis `c` and ideal endpoints
`g_pos, g_neg`. Suppose there exist `a > 0`, flat planes `F_k` with `c ⊆ N_a(F_k)`, and flat
half-planes `H_k` with boundary lines `h_k ⊆ F_k` such that `∂H_k ∩ ∂F_k ⊆ ∂h_k` and
`∂h_k ≠ {g_pos, g_neg}` for every `k`. Then the Tits angle distance from `∂h_k` to `{g_pos, g_neg}`
cannot converge to `0` as `k → ∞`. -/
theorem lemma_rt_no_accum {Γ X : Type} [Group Γ] [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hcat : IsCAT0 X) (hcoc : IsCocompactAction Γ X) (hrank : HasFlatRankLE X 2)
    (hIn : RankTwoPublishedInputs)
    (o : X) (g : X ≃ᵢ X) (c : ℝ → X) (τ : ℝ) (g_pos g_neg : GeodesicRay o)
    (hc : IsGeodesicLine c) (hτ : 0 < τ) (hg : ∀ t : ℝ, g (c t) = c (t + τ))
    (hc_end : LineHasEndpoints c g_pos g_neg)
    (a : ℝ) (_ha : 0 < a)
    (F_k : ℕ → EuclideanSpace ℝ (Fin 2) → X) (hF_k : ∀ k, IsFlat 2 (F_k k))
    (hc_near : ∀ k t, Metric.infDist (c t) (Set.range (F_k k)) ≤ a)
    (H_k : ℕ → HalfPlane → X) (hH_k : ∀ k, IsFlatHalfPlane (H_k k))
    (hh_in : ∀ k (t : ℝ),
      H_k k ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0], le_rfl⟩ ∈ Set.range (F_k k))
    (hinter : ∀ k, halfPlaneBoundary o (H_k k) ∩ flatBoundary o (F_k k) ⊆
      halfPlaneBoundaryEnds o (H_k k))
    (ξ_pos ξ_neg : ℕ → GeodesicRay o)
    (hξ_end : ∀ k, LineHasEndpoints
      (fun t => H_k k ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0], le_rfl⟩) (ξ_pos k) (ξ_neg k))
    (hξ_ne : ∀ k, ξ_pos k ≠ g_pos ∧ ξ_pos k ≠ g_neg) :
    ¬ Filter.Tendsto (fun k => min (titsAngle (ξ_pos k) g_pos) (titsAngle (ξ_pos k) g_neg))
      Filter.atTop (nhds 0) := by
  intro hlim_zero
  obtain ⟨Λ, hΛ_pos, hΛ⟩ := exists_uniform_parallel_flat_bound_cocompact hcat hcoc hrank hIn
  let A : ℝ := Λ + 2
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  -- Translation formula for `zpowIsomEquiv g n` along the axis `c`
  have hg_zpow : ∀ (n : ℤ) (t : ℝ), zpowIsomEquiv g n (c t) = c (t + (n : ℝ) * τ) := by
    have hg_symm : ∀ t : ℝ, g.symm (c t) = c (t - τ) := fun t => by
      have h1 := hg (t - τ)
      rw [sub_add_cancel] at h1
      rw [← h1, g.symm_apply_apply]
    have hnpow : ∀ (b : X ≃ᵢ X) (s : ℝ), (∀ t, b (c t) = c (t + s)) →
        ∀ (m : ℕ) (t : ℝ), npowIsomEquiv b m (c t) = c (t + (m : ℝ) * s) := by
      intro b s hb m
      induction m with
      | zero => intro t; change c t = _; simp
      | succ m ih =>
        intro t; change b (npowIsomEquiv b m (c t)) = _
        rw [ih t, hb]; congr 1; push_cast; ring
    intro n t
    cases n with
    | ofNat m => simpa [zpowIsomEquiv] using hnpow g τ hg m t
    | negSucc m =>
      have h := hnpow g.symm (-τ) (fun r => by rw [hg_symm r]; ring_nf) (m + 1) t
      change npowIsomEquiv g.symm (m + 1) (c t) = _
      rw [h]; congr 1; rw [Int.cast_negSucc]; push_cast; ring
  -- For each `k`, construct an oriented line `ℓ_k` through `x_k` separated by `≥ 2` from all lines parallel to `c`
  have hex_k : ∀ k : ℕ, ∃ (x_k : X) (r_k : ℝ) (ℓ_k : ℝ → X) (ζ_pos ζ_neg : GeodesicRay o),
      IsGeodesicLine ℓ_k ∧ ℓ_k 0 = x_k ∧
      dist x_k (c r_k) ≤ A + a ∧
      LineHasEndpoints ℓ_k ζ_pos ζ_neg ∧
      titsAngle ζ_pos g_pos = min (titsAngle (ξ_pos k) g_pos) (titsAngle (ξ_pos k) g_neg) ∧
      titsAngle ζ_neg g_neg = min (titsAngle (ξ_pos k) g_pos) (titsAngle (ξ_pos k) g_neg) ∧
      (∀ (σ : ℝ → X), IsGeodesicLine σ → LineHasEndpoints σ g_pos g_neg → ∀ s : ℝ, 2 ≤ dist x_k (σ s)) := by
    intro k
    have hFk_conv := isClosedConvex_range_flat hcat (hF_k k)
    have hFk_ne : (Set.range (F_k k)).Nonempty := ⟨F_k k 0, ⟨0, rfl⟩⟩
    let hk : ℝ → X := fun t => H_k k ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0], le_rfl⟩
    have hhk_line : IsGeodesicLine hk := fun s₁ s₂ => by
      dsimp only [hk]; rw [(hH_k k).dist_eq, Subtype.dist_eq, dist_eq_norm]
      have hsq : ‖((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s₁, 0]) -
          ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s₂, 0])‖ ^ 2 = |s₁ - s₂| ^ 2 := by
        rw [euclid2_norm_sq, sq_abs]
        change (s₁ - s₂) ^ 2 + (0 - 0) ^ 2 = _; ring
      nlinarith [norm_nonneg (((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s₁, 0]) -
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s₂, 0])), abs_nonneg (s₁ - s₂)]
    -- Coordinates of `h_k` inside `F_k k`
    choose uh huh using hh_in k
    have huh_line : IsGeodesicLine uh := fun s₁ s₂ => by
      rw [← (hF_k k).dist_eq, huh s₁, huh s₂]; exact hhk_line s₁ s₂
    obtain ⟨v_k, hv_k, hvh_aff⟩ := euclid2_line_affine huh_line
    have hhk_eq : ∀ t : ℝ, hk t = F_k k (uh 0 + t • v_k) := fun t => by
      rw [← hvh_aff t, huh t]
    -- Project `c` to `F_k k` → line `c_k` inside `F_k k` parallel to `c` at distance `≤ a`
    obtain ⟨hc_const, hck_line⟩ := proj_line_of_bdd_dist hcat hFk_conv hFk_ne hc (hc_near k)
    let ck : ℝ → X := fun t => nearestProj hFk_conv.1 hFk_ne (c t)
    have hck_dist : ∀ t : ℝ, dist (c t) (ck t) ≤ a := fun t => by
      rw [dist_nearestProj_eq_infDist]; exact hc_near k t
    have hex_uc : ∀ t : ℝ, ∃ u, F_k k u = ck t := fun t => nearestProj_mem hFk_conv.1 hFk_ne (c t)
    choose uc huc using hex_uc
    have huc_line : IsGeodesicLine uc := fun s₁ s₂ => by
      rw [← (hF_k k).dist_eq, huc s₁, huc s₂]; exact hck_line s₁ s₂
    obtain ⟨w_k, hw_k, hwc_aff⟩ := euclid2_line_affine huc_line
    have hck_eq : ∀ t : ℝ, ck t = F_k k (uc 0 + t • w_k) := fun t => by
      rw [← hwc_aff t, huc t]
    have hck_end : LineHasEndpoints (fun t => F_k k (uc 0 + t • w_k)) g_pos g_neg := by
      rcases hc_end with ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
      refine ⟨⟨C₁ + a, fun t => ?_⟩, ⟨C₂ + a, fun t => ?_⟩⟩
      · dsimp only
        rw [← hck_eq (t : ℝ)]
        have h1 := hck_dist (t : ℝ); rw [dist_comm] at h1
        linarith [dist_triangle (ck (t : ℝ)) (c (t : ℝ)) (g_pos t), hC₁ t]
      · dsimp only
        rw [← hck_eq (-(t : ℝ))]
        have h1 := hck_dist (-(t : ℝ)); rw [dist_comm] at h1
        linarith [dist_triangle (ck (-(t : ℝ))) (c (-(t : ℝ))) (g_neg t), hC₂ t]
    -- `v_k` and `w_k` are non-parallel because `ξ_pos k ∉ {g_pos, g_neg}`
    have hvw_np : ¬ ∃ r : ℝ, v_k = r • w_k := by
      rintro ⟨r, hr⟩
      have hr_abs : |r| = 1 := by
        have h := congrArg (‖·‖) hr
        rw [hv_k, norm_smul, Real.norm_eq_abs, hw_k, mul_one] at h; exact h.symm
      rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp hr_abs with rfl | rfl
      · rw [one_smul] at hr
        apply (hξ_ne k).1
        rcases (hξ_end k).1 with ⟨C₁, hC₁⟩
        rcases hck_end.1 with ⟨C₂, hC₂⟩
        refine Boundary.ray_eq_of_bdd_dist hcat ⟨C₁ + C₂ + ‖uh 0 - uc 0‖, fun t => ?_⟩
        have h1 := hC₁ t; rw [dist_comm] at h1
        have h2 : dist (hk (t : ℝ)) (F_k k (uc 0 + (t : ℝ) • w_k)) = ‖uh 0 - uc 0‖ := by
          rw [hhk_eq, hr, (hF_k k).dist_eq, dist_eq_norm]
          have : (uh 0 + (t : ℝ) • w_k) - (uc 0 + (t : ℝ) • w_k) = uh 0 - uc 0 := by abel
          rw [this]
        have ht1 := dist_triangle (ξ_pos k t) (hk (t : ℝ)) (g_pos t)
        have ht2 := dist_triangle (hk (t : ℝ)) (F_k k (uc 0 + (t : ℝ) • w_k)) (g_pos t)
        linarith [hC₂ t]
      · rw [neg_one_smul] at hr
        apply (hξ_ne k).2
        rcases (hξ_end k).1 with ⟨C₁, hC₁⟩
        rcases hck_end.2 with ⟨C₂, hC₂⟩
        refine Boundary.ray_eq_of_bdd_dist hcat ⟨C₁ + C₂ + ‖uh 0 - uc 0‖, fun t => ?_⟩
        have h1 := hC₁ t; rw [dist_comm] at h1
        have h2 : dist (hk (t : ℝ)) (F_k k (uc 0 + (-(t : ℝ)) • w_k)) = ‖uh 0 - uc 0‖ := by
          rw [hhk_eq, hr, (hF_k k).dist_eq, dist_eq_norm]
          have : (uh 0 + (t : ℝ) • (-w_k)) - (uc 0 + (-(t : ℝ)) • w_k) = uh 0 - uc 0 := by module
          rw [this]
        have ht1 := dist_triangle (ξ_pos k t) (hk (t : ℝ)) (g_neg t)
        have ht2 := dist_triangle (hk (t : ℝ)) (F_k k (uc 0 + (-(t : ℝ)) • w_k)) (g_neg t)
        linarith [hC₂ t]
    -- Orthogonal ray `ρ_k` in `H_k k` hits distance `A` from `F_k k` at some `t_k > 0`
    let ρk : GeodesicRay (H_k k ⟨0, le_rfl⟩) :=
      halfPlaneOriginRay (H_k k) (hH_k k) (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
    let fk : ℝ → ℝ := fun t => Metric.infDist (ρk (Real.toNNReal t)) (Set.range (F_k k))
    have hfk0 : fk 0 = 0 := by
      dsimp only [fk]; rw [Real.toNNReal_zero, ρk.map_zero']
      have h0_mem : H_k k ⟨0, le_rfl⟩ ∈ Set.range (F_k k) := by
        have h := hh_in k 0
        have heq : (⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ), 0], le_rfl⟩ : HalfPlane) = ⟨0, le_rfl⟩ := by
          apply Subtype.ext; ext j; fin_cases j <;> rfl
        rwa [heq] at h
      exact Metric.infDist_zero_of_mem h0_mem
    have hfk_conv : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        fk ((1 - u) * t₁ + u * t₂) ≤ (1 - u) * fk t₁ + u * fk t₂ := by
      intro t₁ ht₁ t₂ ht₂ u hu
      let γ : ℝ → X := fun s => ρk (Real.toNNReal ((1 - s) * t₁ + s * t₂))
      have hγ : IsGeodesicSegment (ρk (Real.toNNReal t₁)) (ρk (Real.toNNReal t₂)) γ := by
        refine ⟨by simp [γ], by simp [γ], fun s₁ hs₁ s₂ hs₂ => ?_⟩
        dsimp only [γ]
        rw [ρk.dist_eq, ρk.dist_eq]
        have hnn1 : 0 ≤ (1 - s₁) * t₁ + s₁ * t₂ :=
          add_nonneg (mul_nonneg (by linarith [hs₁.2]) ht₁) (mul_nonneg hs₁.1 ht₂)
        have hnn2 : 0 ≤ (1 - s₂) * t₁ + s₂ * t₂ :=
          add_nonneg (mul_nonneg (by linarith [hs₂.2]) ht₁) (mul_nonneg hs₂.1 ht₂)
        rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2,
          Real.coe_toNNReal _ ht₁, Real.coe_toNNReal _ ht₂]
        have hsub : ((1 - s₁) * t₁ + s₁ * t₂) - ((1 - s₂) * t₁ + s₂ * t₂) = (s₁ - s₂) * (t₂ - t₁) := by ring
        rw [hsub, abs_mul, abs_sub_comm t₂ t₁]
      exact infDist_geodesic_convex hcat hFk_conv hFk_ne hγ hu
    have hfk_cont : ContinuousOn fk (Set.Ici 0) := by
      intro t ht
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      refine ⟨δ, hδ, fun s hs hst => ?_⟩
      rw [Real.dist_eq] at hst ⊢
      have h1 : fk s - fk t ≤ dist (ρk (Real.toNNReal s)) (ρk (Real.toNNReal t)) := by
        linarith [Metric.infDist_le_infDist_add_dist (x := ρk (Real.toNNReal s))
          (y := ρk (Real.toNNReal t)) (s := Set.range (F_k k))]
      have h2 : fk t - fk s ≤ dist (ρk (Real.toNNReal t)) (ρk (Real.toNNReal s)) := by
        linarith [Metric.infDist_le_infDist_add_dist (x := ρk (Real.toNNReal t))
          (y := ρk (Real.toNNReal s)) (s := Set.range (F_k k))]
      rw [ρk.dist_eq, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht] at h1
      rw [ρk.dist_eq, Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hs, abs_sub_comm] at h2
      exact (abs_le.mpr ⟨by linarith, h1⟩).trans_lt hst
    have hfk_unbdd : ∀ M : ℝ, ∃ t ≥ 0, M < fk t := by
      intro M
      by_contra hall; push Not at hall
      let qk : GeodesicRay o := halfPlaneRay hcat o (H_k k) (hH_k k) (Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos])
      have hqk_H : qk ∈ halfPlaneBoundary o (H_k k) :=
        (mem_halfPlaneBoundary_iff hcat o (H_k k) (hH_k k) qk).mpr
          ⟨Real.pi / 2, by positivity, by linarith [Real.pi_pos], rfl⟩
      have hqk_F : qk ∈ flatBoundary o (F_k k) := by
        refine ⟨M + dist o (H_k k ⟨0, le_rfl⟩), fun t => ?_⟩
        have h1 : Metric.infDist (qk t) (Set.range (F_k k)) ≤
            Metric.infDist (ρk t) (Set.range (F_k k)) + dist (qk t) (ρk t) :=
          Metric.infDist_le_infDist_add_dist
        have h2 : Metric.infDist (ρk t) (Set.range (F_k k)) ≤ M := by
          simpa [fk, Real.toNNReal_coe] using hall (t : ℝ) t.coe_nonneg
        have h3 := dist_rayChangeBase_le hcat (H_k k ⟨0, le_rfl⟩) o ρk t
        dsimp only [qk, halfPlaneRay] at h1
        change Metric.infDist (rayChangeBase hcat (H_k k ⟨0, le_rfl⟩) o ρk t) (Set.range (F_k k)) ≤ _
        linarith
      have hqk_end : qk ∈ halfPlaneBoundaryEnds o (H_k k) := hinter k ⟨hqk_H, hqk_F⟩
      rcases (mem_halfPlaneBoundaryEnds_iff hcat o (H_k k) (hH_k k) qk).mp hqk_end with heq | heq
      · have h0 : Real.pi / 2 = 0 := by
          have h := titsAngle_halfPlaneRay hcat o (H_k k) (hH_k k)
            (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) 0 le_rfl Real.pi_pos.le
          change titsAngle qk _ = _ at h
          rw [heq, Boundary.titsAngle_self, sub_zero, abs_of_pos (by positivity)] at h
          exact h.symm
        linarith [Real.pi_pos]
      · have h0 : Real.pi / 2 = 0 := by
          have h := titsAngle_halfPlaneRay hcat o (H_k k) (hH_k k)
            (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) Real.pi Real.pi_pos.le le_rfl
          change titsAngle qk _ = _ at h
          rw [heq, Boundary.titsAngle_self] at h
          have : |Real.pi / 2 - Real.pi| = Real.pi / 2 := by
            rw [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, abs_neg, abs_of_pos (by positivity)]
          linarith
        linarith [Real.pi_pos]
    obtain ⟨tk, htk_pos, htk_eq, _, _⟩ :=
      convex_zero_unbounded_unique_hit hA_pos hfk0 (fun _ _ => Metric.infDist_nonneg)
        hfk_cont hfk_conv hfk_unbdd
    -- Line `ℓ_raw` in `H_k k` through `ρk tk` parallel to `h_k`
    let ℓ_raw : ℝ → X := fun s => H_k k ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, tk], htk_pos.le⟩
    have hℓ_raw_line : IsGeodesicLine ℓ_raw := fun s₁ s₂ => by
      dsimp only [ℓ_raw]; rw [(hH_k k).dist_eq, Subtype.dist_eq, dist_eq_norm]
      have hsq : ‖((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s₁, tk]) -
          ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s₂, tk])‖ ^ 2 = |s₁ - s₂| ^ 2 := by
        rw [euclid2_norm_sq, sq_abs]
        change (s₁ - s₂) ^ 2 + (tk - tk) ^ 2 = _; ring
      nlinarith [norm_nonneg (((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s₁, tk]) -
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s₂, tk])), abs_nonneg (s₁ - s₂)]
    have hℓ_raw_dist_hk : ∀ s : ℝ, dist (ℓ_raw s) (hk s) = tk := fun s => by
      dsimp only [ℓ_raw, hk]; rw [(hH_k k).dist_eq, Subtype.dist_eq, dist_eq_norm]
      have hsq : ‖((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, tk]) -
          ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, 0])‖ ^ 2 = tk ^ 2 := by
        rw [euclid2_norm_sq]
        change (s - s) ^ 2 + (tk - 0) ^ 2 = _; ring
      nlinarith [norm_nonneg (((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, tk]) -
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, 0]))]
    have hℓ_raw_0 : ℓ_raw 0 = ρk (Real.toNNReal tk) := by
      dsimp only [ℓ_raw, ρk, halfPlaneOriginRay, halfPlanePolar]
      congr 1; apply Subtype.ext; ext j; fin_cases j
      · change 0 = (Real.toNNReal tk : ℝ) * Real.cos (Real.pi / 2)
        rw [Real.cos_pi_div_two, mul_zero]
      · change tk = (Real.toNNReal tk : ℝ) * Real.sin (Real.pi / 2)
        rw [Real.sin_pi_div_two, mul_one, Real.coe_toNNReal tk htk_pos.le]
    have hℓ_raw_bdd : ∀ s : ℝ, Metric.infDist (ℓ_raw s) (Set.range (F_k k)) ≤ tk := fun s =>
      (Metric.infDist_le_dist_of_mem (hh_in k s)).trans (hℓ_raw_dist_hk s).le
    obtain ⟨hℓ_const, hℓ_proj_line⟩ := proj_line_of_bdd_dist hcat hFk_conv hFk_ne hℓ_raw_line hℓ_raw_bdd
    have hℓ_dist_A : ∀ s : ℝ, Metric.infDist (ℓ_raw s) (Set.range (F_k k)) = A := fun s => by
      rw [hℓ_const s, hℓ_raw_0]; exact htk_eq
    -- Coordinates of `ℓ_proj` inside `F_k k` have the same direction `v_k`
    have hex_uℓ : ∀ s : ℝ, ∃ u, F_k k u = nearestProj hFk_conv.1 hFk_ne (ℓ_raw s) :=
      fun s => nearestProj_mem hFk_conv.1 hFk_ne (ℓ_raw s)
    choose uℓ huℓ using hex_uℓ
    have huℓ_line : IsGeodesicLine uℓ := fun s₁ s₂ => by
      rw [← (hF_k k).dist_eq, huℓ s₁, huℓ s₂]; exact hℓ_proj_line s₁ s₂
    obtain ⟨v'_k, _, huℓ_aff⟩ := euclid2_line_affine huℓ_line
    have hv'_eq : v'_k = v_k := by
      by_contra hne
      have hpos : 0 < ‖v'_k - v_k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      obtain ⟨S, hS⟩ := exists_nat_gt ((A + tk + ‖uℓ 0 - uh 0‖ + 1) / ‖v'_k - v_k‖)
      have h1 : dist (uℓ (S : ℝ)) (uh (S : ℝ)) ≤ A + tk := by
        rw [← (hF_k k).dist_eq, huℓ (S : ℝ), huh (S : ℝ)]
        have ha : dist (nearestProj hFk_conv.1 hFk_ne (ℓ_raw (S : ℝ))) (ℓ_raw (S : ℝ)) = A := by
          rw [dist_comm, dist_nearestProj_eq_infDist, hℓ_dist_A]
        linarith [dist_triangle (nearestProj hFk_conv.1 hFk_ne (ℓ_raw (S : ℝ))) (ℓ_raw (S : ℝ)) (hk (S : ℝ)),
          hℓ_raw_dist_hk (S : ℝ)]
      rw [huℓ_aff (S : ℝ), hvh_aff (S : ℝ), dist_eq_norm] at h1
      have h2 : (S : ℝ) * ‖v'_k - v_k‖ ≤ ‖(uℓ 0 + (S : ℝ) • v'_k) - (uh 0 + (S : ℝ) • v_k)‖ + ‖uℓ 0 - uh 0‖ := by
        have heq : (S : ℝ) • (v'_k - v_k) =
            ((uℓ 0 + (S : ℝ) • v'_k) - (uh 0 + (S : ℝ) • v_k)) - (uℓ 0 - uh 0) := by module
        have := norm_sub_le ((uℓ 0 + (S : ℝ) • v'_k) - (uh 0 + (S : ℝ) • v_k)) (uℓ 0 - uh 0)
        rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg S)] at this
        exact this
      have h3 := (div_lt_iff₀ hpos).mp hS
      linarith
    -- Intersection of `uℓ s = uℓ 0 + s • v_k` and `uc r = uc 0 + r • w_k` in `ℝ²`
    let b_perp : ℝ := inner ℝ v_k (orthoUnit2 w_k)
    have hb_perp_ne : b_perp ≠ 0 := euclid2_nonparallel_inner_ortho_ne_zero hw_k hvw_np
    let s₀ : ℝ := inner ℝ (uc 0 - uℓ 0) (orthoUnit2 w_k) / b_perp
    let r₀ : ℝ := inner ℝ (uℓ 0 + s₀ • v_k - uc 0) w_k
    have hinter_eq : uℓ s₀ = uc r₀ := by
      rw [huℓ_aff s₀, hv'_eq, hwc_aff r₀]
      apply sub_eq_zero.mp
      have hd := euclid2_orthonormal_decomp hw_k ((uℓ 0 + s₀ • v_k) - (uc 0 + r₀ • w_k))
      have h1 : inner ℝ ((uℓ 0 + s₀ • v_k) - (uc 0 + r₀ • w_k)) w_k = 0 := by
        have heq : (uℓ 0 + s₀ • v_k) - (uc 0 + r₀ • w_k) = (uℓ 0 + s₀ • v_k - uc 0) - r₀ • w_k := by abel
        rw [heq, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hw_k, one_pow,
          mul_one, RCLike.conj_to_real]
        dsimp only [r₀]; ring
      have h2 : inner ℝ ((uℓ 0 + s₀ • v_k) - (uc 0 + r₀ • w_k)) (orthoUnit2 w_k) = 0 := by
        have heq : (uℓ 0 + s₀ • v_k) - (uc 0 + r₀ • w_k) = s₀ • v_k - (uc 0 - uℓ 0) - r₀ • w_k := by abel
        rw [heq, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, orthoUnit2_inner,
          mul_zero, sub_zero, RCLike.conj_to_real]
        change s₀ * b_perp - inner ℝ (uc 0 - uℓ 0) (orthoUnit2 w_k) = 0
        dsimp only [s₀]
        rw [div_mul_cancel₀ _ hb_perp_ne, sub_self]
      rw [h1, h2, zero_smul, zero_smul, add_zero] at hd
      exact hd
    let x_k : X := ℓ_raw s₀
    let y_k : X := ck r₀
    have hy_eq_proj : y_k = nearestProj hFk_conv.1 hFk_ne x_k := by
      dsimp only [y_k, x_k]; rw [← huc r₀, ← hinter_eq, huℓ s₀]
    have hdist_xk_cr : dist x_k (c r₀) ≤ A + a := by
      have h1 : dist x_k y_k = A := by
        rw [hy_eq_proj, dist_nearestProj_eq_infDist, hℓ_dist_A s₀]
      have h2 := hck_dist r₀; rw [dist_comm] at h2
      linarith [dist_triangle x_k y_k (c r₀)]
    -- Separation of `x_k` from every line `σ` parallel to `c`
    have hsep_c : ∀ (σ : ℝ → X), IsGeodesicLine σ → LineHasEndpoints σ g_pos g_neg →
        ∀ s : ℝ, 2 ≤ dist x_k (σ s) := by
      intro σ hσ hσ_end s
      let ℓ_sh : ℝ → X := fun t => ℓ_raw (s₀ + t)
      have hℓ_sh_line : IsGeodesicLine ℓ_sh := fun t₁ t₂ => by
        dsimp only [ℓ_sh]; rw [hℓ_raw_line]; congr 1; ring
      have hℓ_sh_par : ∃ C : ℝ, ∀ t : ℝ, dist (ℓ_sh t) (F_k k (t • v_k)) ≤ C := by
        refine ⟨tk + ‖uh 0 + s₀ • v_k‖, fun t => ?_⟩
        have h1 := hℓ_raw_dist_hk (s₀ + t)
        have h2 : dist (hk (s₀ + t)) (F_k k (t • v_k)) = ‖uh 0 + s₀ • v_k‖ := by
          rw [hhk_eq, (hF_k k).dist_eq, dist_eq_norm]
          have : (uh 0 + (s₀ + t) • v_k) - t • v_k = uh 0 + s₀ • v_k := by module
          rw [this]
        linarith [dist_triangle (ℓ_raw (s₀ + t)) (hk (s₀ + t)) (F_k k (t • v_k))]
      let σ_sh : ℝ → X := fun t => σ (s + t)
      have hσ_sh_line : IsGeodesicLine σ_sh := fun t₁ t₂ => by
        dsimp only [σ_sh]; rw [hσ]; congr 1; ring
      have hσ_sh_par : ∃ C : ℝ, ∀ t : ℝ, dist (σ_sh t) (F_k k (t • w_k)) ≤ C := by
        rcases hσ_end with ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
        rcases hck_end with ⟨⟨C₃, hC₃⟩, ⟨C₄, hC₄⟩⟩
        refine ⟨max C₁ C₂ + max C₃ C₄ + |s| + ‖uc 0‖, fun t => ?_⟩
        by_cases ht : 0 ≤ t
        · let t_nn : NNReal := ⟨t, ht⟩
          have h1 : dist (σ (s + t)) (σ t) = |s| := by rw [hσ]; congr 1; ring
          have h2 : dist (σ t) (g_pos t_nn) ≤ C₁ := hC₁ t_nn
          have h3 : dist (F_k k (uc 0 + t • w_k)) (g_pos t_nn) ≤ C₃ := hC₃ t_nn
          have h4 : dist (F_k k (uc 0 + t • w_k)) (F_k k (t • w_k)) = ‖uc 0‖ := by
            rw [(hF_k k).dist_eq, dist_eq_norm]
            have : (uc 0 + t • w_k) - t • w_k = uc 0 := by abel
            rw [this]
          rw [dist_comm (F_k k (uc 0 + t • w_k)) (g_pos t_nn)] at h3
          have ht1 := dist_triangle (σ (s + t)) (σ t) (F_k k (t • w_k))
          have ht2 := dist_triangle (σ t) (g_pos t_nn) (F_k k (t • w_k))
          have ht3 := dist_triangle (g_pos t_nn) (F_k k (uc 0 + t • w_k)) (F_k k (t • w_k))
          linarith [le_max_left C₁ C₂, le_max_left C₃ C₄]
        · push Not at ht
          let t_nn : NNReal := ⟨-t, by linarith⟩
          have ht_eq : -(t_nn : ℝ) = t := by change -(-t) = t; ring
          have h1 : dist (σ (s + t)) (σ t) = |s| := by rw [hσ]; congr 1; ring
          have h2 : dist (σ t) (g_neg t_nn) ≤ C₂ := by rw [← ht_eq]; exact hC₂ t_nn
          have h3 : dist (F_k k (uc 0 + t • w_k)) (g_neg t_nn) ≤ C₄ := by rw [← ht_eq]; exact hC₄ t_nn
          have h4 : dist (F_k k (uc 0 + t • w_k)) (F_k k (t • w_k)) = ‖uc 0‖ := by
            rw [(hF_k k).dist_eq, dist_eq_norm]
            have : (uc 0 + t • w_k) - t • w_k = uc 0 := by abel
            rw [this]
          rw [dist_comm (F_k k (uc 0 + t • w_k)) (g_neg t_nn)] at h3
          have ht1 := dist_triangle (σ (s + t)) (σ t) (F_k k (t • w_k))
          have ht2 := dist_triangle (σ t) (g_neg t_nn) (F_k k (t • w_k))
          have ht3 := dist_triangle (g_neg t_nn) (F_k k (uc 0 + t • w_k)) (F_k k (t • w_k))
          linarith [le_max_right C₁ C₂, le_max_right C₃ C₄]
      exact lemma_rt_separation_general hcat hIn hΛ (F_k k) (hF_k k) v_k w_k hv_k hw_k hvw_np
        x_k (σ s) (hℓ_dist_A s₀).ge ℓ_sh hℓ_sh_line (by simp [ℓ_sh, x_k]) hℓ_sh_par
        σ_sh hσ_sh_line (by simp [σ_sh]) hσ_sh_par
    -- Antipodal angle symmetry in `F_k k`
    have hanti := titsAngle_flat_antipodes hcat o (F_k k) (hF_k k) (uh 0) (uc 0) v_k w_k hv_k hw_k
      (ξ_pos k) (ξ_neg k) g_pos g_neg
      (by have heq : (fun t => F_k k (uh 0 + t • v_k)) = hk := funext fun t => (hhk_eq t).symm
          rw [heq]; exact hξ_end k) hck_end
    have hℓ_raw_end : LineHasEndpoints (fun t => ℓ_raw (s₀ + t)) (ξ_pos k) (ξ_neg k) := by
      rcases hξ_end k with ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
      refine ⟨⟨C₁ + tk + |s₀|, fun t => ?_⟩, ⟨C₂ + tk + |s₀|, fun t => ?_⟩⟩
      · have h1 : dist (ℓ_raw (s₀ + (t : ℝ))) (ℓ_raw (t : ℝ)) = |s₀| := by rw [hℓ_raw_line]; congr 1; ring
        have h2 := hℓ_raw_dist_hk (t : ℝ)
        have ht1 := dist_triangle (ℓ_raw (s₀ + (t : ℝ))) (ℓ_raw (t : ℝ)) (ξ_pos k t)
        have ht2 := dist_triangle (ℓ_raw (t : ℝ)) (hk (t : ℝ)) (ξ_pos k t)
        linarith [hC₁ t]
      · have h1 : dist (ℓ_raw (s₀ + (-(t : ℝ)))) (ℓ_raw (-(t : ℝ))) = |s₀| := by rw [hℓ_raw_line]; congr 1; ring
        have h2 := hℓ_raw_dist_hk (-(t : ℝ))
        have ht1 := dist_triangle (ℓ_raw (s₀ + (-(t : ℝ)))) (ℓ_raw (-(t : ℝ))) (ξ_neg k t)
        have ht2 := dist_triangle (ℓ_raw (-(t : ℝ))) (hk (-(t : ℝ))) (ξ_neg k t)
        linarith [hC₂ t]
    -- Orient `ℓ_k` so its positive end is close to `g_pos` and negative end is close to `g_neg`
    by_cases hle_ang : titsAngle (ξ_pos k) g_pos ≤ titsAngle (ξ_pos k) g_neg
    · refine ⟨x_k, r₀, fun t => ℓ_raw (s₀ + t), ξ_pos k, ξ_neg k,
        fun t₁ t₂ => by rw [hℓ_raw_line]; congr 1; ring, by simp [x_k], hdist_xk_cr,
        hℓ_raw_end, (min_eq_left hle_ang).symm, by rw [← hanti.1, min_eq_left hle_ang], hsep_c⟩
    · push Not at hle_ang
      have hrev_end : LineHasEndpoints (fun t => ℓ_raw (s₀ - t)) (ξ_neg k) (ξ_pos k) :=
        ⟨by simpa [sub_eq_add_neg] using hℓ_raw_end.2, by simpa [sub_neg_eq_add] using hℓ_raw_end.1⟩
      refine ⟨x_k, r₀, fun t => ℓ_raw (s₀ - t), ξ_neg k, ξ_pos k,
        fun t₁ t₂ => by
          have hsub : (s₀ - t₁) - (s₀ - t₂) = -(t₁ - t₂) := by ring
          rw [hℓ_raw_line, hsub, abs_neg],
        by simp [x_k], hdist_xk_cr, hrev_end,
        by rw [← hanti.2, min_eq_right hle_ang.le], (min_eq_right hle_ang.le).symm, hsep_c⟩
  choose x_k r_k ℓ_k ζ_pos ζ_neg hℓ_line hℓ_0 hdist_xr hℓ_end hζp_ang hζn_ang hsep_c using hex_k
  -- Shift by `n_k := -⌊r_k k / τ⌋` so `g^{n_k} (x_k)` stays in `closedBall (c 0) (A + a + τ)`
  let n_k : ℕ → ℤ := fun k => -⌊r_k k / τ⌋
  let L_shift : ℕ → ℝ → X := fun k s => zpowIsomEquiv g (n_k k) (ℓ_k k s)
  have hL_lip : ∀ k s₁ s₂, dist (L_shift k s₁) (L_shift k s₂) ≤ dist s₁ s₂ := fun k s₁ s₂ => by
    dsimp only [L_shift]
    rw [(zpowIsomEquiv g (n_k k)).isometry.dist_eq, hℓ_line k s₁ s₂, Real.dist_eq]
  have hL_bdd : ∀ k, dist (L_shift k 0) (c 0) ≤ A + a + τ := by
    intro k
    dsimp only [L_shift]
    rw [hℓ_0 k]
    have h1 : dist (zpowIsomEquiv g (n_k k) (x_k k)) (zpowIsomEquiv g (n_k k) (c (r_k k))) ≤ A + a := by
      rw [(zpowIsomEquiv g (n_k k)).isometry.dist_eq]; exact hdist_xr k
    have h2 : dist (zpowIsomEquiv g (n_k k) (c (r_k k))) (c 0) ≤ τ := by
      rw [hg_zpow, hc, sub_zero]
      dsimp only [n_k]; rw [Int.cast_neg]
      have hfl := (le_div_iff₀ hτ).mp (Int.floor_le (r_k k / τ))
      have hlt := (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (r_k k / τ))
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith [dist_triangle (zpowIsomEquiv g (n_k k) (x_k k))
      (zpowIsomEquiv g (n_k k) (c (r_k k))) (c 0)]
  -- Extract a locally uniformly convergent subsequence `L_shift (ψ m) → ℓ_inf`
  obtain ⟨ψ, ℓ_inf, hψ_mono, hℓ_inf_lim, _⟩ :=
    extract_1lip_limit_sep (0 : ℝ) (c 0) L_shift hL_lip (A + a + τ) hL_bdd
  have hℓ_inf_line : IsGeodesicLine ℓ_inf := fun s₁ s₂ => by
    have hd := (hℓ_inf_lim s₁).dist (hℓ_inf_lim s₂)
    have hconst : ∀ m, dist (L_shift (ψ m) s₁) (L_shift (ψ m) s₂) = |s₁ - s₂| := fun m => by
      dsimp only [L_shift]; rw [(zpowIsomEquiv g (n_k (ψ m))).isometry.dist_eq, hℓ_line]
    exact tendsto_nhds_unique (hd.congr (fun m => hconst m)) tendsto_const_nhds
  -- Show `LineHasEndpoints ℓ_inf g_pos g_neg`
  let _ : MulAction (Multiplicative ℤ) X := mulActionOfIsomEquiv g
  have hisoZ : ∀ m : Multiplicative ℤ, Isometry (fun x : X => m • x) :=
    fun m => (zpowIsomEquiv g (Multiplicative.toAdd m)).isometry
  have hg_fix_pos : ∀ n : ℤ,
      Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd n) g_pos = g_pos := by
    intro n
    symm
    rcases hc_end.1 with ⟨C, hC⟩
    refine Boundary.boundaryAct_unique hcat hisoZ o (Multiplicative.ofAdd n) g_pos g_pos
      ⟨2 * C + |(n : ℝ) * τ|, fun t => ?_⟩
    change dist (g_pos t) (zpowIsomEquiv g n (g_pos t)) ≤ _
    have h1 := hC t; rw [dist_comm] at h1
    have h2 : dist (c (t : ℝ)) (zpowIsomEquiv g n (c (t : ℝ))) = |(n : ℝ) * τ| := by
      rw [hg_zpow, hc]; have : (t : ℝ) - ((t : ℝ) + (n : ℝ) * τ) = -((n : ℝ) * τ) := by ring
      rw [this, abs_neg]
    have h3 : dist (zpowIsomEquiv g n (c (t : ℝ))) (zpowIsomEquiv g n (g_pos t)) ≤ C := by
      rw [(zpowIsomEquiv g n).isometry.dist_eq]; exact hC t
    have ht1 := dist_triangle (g_pos t) (c (t : ℝ)) (zpowIsomEquiv g n (g_pos t))
    have ht2 := dist_triangle (c (t : ℝ)) (zpowIsomEquiv g n (c (t : ℝ))) (zpowIsomEquiv g n (g_pos t))
    linarith
  have hg_fix_neg : ∀ n : ℤ,
      Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd n) g_neg = g_neg := by
    intro n
    symm
    rcases hc_end.2 with ⟨C, hC⟩
    refine Boundary.boundaryAct_unique hcat hisoZ o (Multiplicative.ofAdd n) g_neg g_neg
      ⟨2 * C + |(n : ℝ) * τ|, fun t => ?_⟩
    change dist (g_neg t) (zpowIsomEquiv g n (g_neg t)) ≤ _
    have h1 := hC t; rw [dist_comm] at h1
    have h2 : dist (c (-(t : ℝ))) (zpowIsomEquiv g n (c (-(t : ℝ)))) = |(n : ℝ) * τ| := by
      rw [hg_zpow, hc]; have : -(t : ℝ) - (-(t : ℝ) + (n : ℝ) * τ) = -((n : ℝ) * τ) := by ring
      rw [this, abs_neg]
    have h3 : dist (zpowIsomEquiv g n (c (-(t : ℝ)))) (zpowIsomEquiv g n (g_neg t)) ≤ C := by
      rw [(zpowIsomEquiv g n).isometry.dist_eq]; exact hC t
    have ht1 := dist_triangle (g_neg t) (c (-(t : ℝ))) (zpowIsomEquiv g n (g_neg t))
    have ht2 := dist_triangle (c (-(t : ℝ))) (zpowIsomEquiv g n (c (-(t : ℝ)))) (zpowIsomEquiv g n (g_neg t))
    linarith
  let R_base : ℝ := A + a + τ + dist (c 0) o
  have hℓ_inf_end : LineHasEndpoints ℓ_inf g_pos g_neg := by
    constructor
    · refine ⟨R_base, fun t => ?_⟩
      have hdist_m : ∀ m, dist (L_shift (ψ m) (t : ℝ)) (g_pos t) ≤
          (t : ℝ) * titsAngle (ζ_pos (ψ m)) g_pos + R_base := by
        intro m
        let k := ψ m
        let x' := L_shift k 0
        let r_L : GeodesicRay x' :=
          ⟨fun s => L_shift k (s : ℝ), rfl, fun s₁ s₂ => by
            dsimp only [L_shift]; rw [(zpowIsomEquiv g (n_k k)).isometry.dist_eq, hℓ_line]⟩
        let r_g : GeodesicRay x' := rayChangeBase hcat o x' g_pos
        have hr_L_base : rayChangeBase hcat x' o r_L =
            Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_pos k) := by
          symm
          rcases (hℓ_end k).1 with ⟨C, hC⟩
          refine rayChangeBaseFun_unique hcat ⟨C + dist o (zpowIsomEquiv g (n_k k) o), fun s => ?_⟩
          have h1 := Boundary.dist_boundaryAct_le hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_pos k) s
          have h2 : dist (zpowIsomEquiv g (n_k k) (ζ_pos k s)) (L_shift k (s : ℝ)) ≤ C := by
            dsimp only [L_shift]; rw [(zpowIsomEquiv g (n_k k)).isometry.dist_eq, dist_comm]; exact hC s
          change dist (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_pos k) s)
            (L_shift k (s : ℝ)) ≤ _
          have h1' : dist (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_pos k) s)
              (zpowIsomEquiv g (n_k k) (ζ_pos k s)) ≤ dist o (zpowIsomEquiv g (n_k k) o) := h1
          linarith [dist_triangle (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_pos k) s)
            (zpowIsomEquiv g (n_k k) (ζ_pos k s)) (L_shift k (s : ℝ))]
        have hang : titsAngle r_L r_g = titsAngle (ζ_pos k) g_pos := by
          calc titsAngle r_L r_g
              = titsAngle (rayChangeBase hcat x' o r_L) (rayChangeBase hcat x' o r_g) :=
                (titsAngle_rayChangeBase hcat x' o r_L r_g).symm
            _ = titsAngle (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_pos k))
                  (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) g_pos) := by
                rw [hr_L_base, show rayChangeBase hcat x' o r_g = g_pos from
                  (rayChangeBase hcat o x').left_inv g_pos, hg_fix_pos (n_k k)]
            _ = titsAngle (ζ_pos k) g_pos := Boundary.titsAngle_boundaryAct hcat hisoZ o _ _ _
        have h1 : dist (r_L t) (r_g t) ≤ (t : ℝ) * titsAngle (ζ_pos k) g_pos := by
          rw [← hang]; exact dist_rays_le_mul_titsAngle r_L r_g t
        have h2 : dist (r_g t) (g_pos t) ≤ dist x' o := dist_rayChangeBase_le hcat o x' g_pos t
        have h3 : dist x' o ≤ R_base := by
          have := dist_triangle x' (c 0) o
          linarith [hL_bdd k]
        exact (dist_triangle (r_L t) (r_g t) (g_pos t)).trans (by linarith)
      have hl := (hℓ_inf_lim (t : ℝ)).dist (tendsto_const_nhds (x := g_pos t))
      have hr : Filter.Tendsto (fun m => (t : ℝ) * titsAngle (ζ_pos (ψ m)) g_pos + R_base)
          Filter.atTop (nhds R_base) := by
        have h0 : Filter.Tendsto (fun m => titsAngle (ζ_pos (ψ m)) g_pos) Filter.atTop (nhds 0) := by
          simp only [hζp_ang]
          exact hlim_zero.comp hψ_mono.tendsto_atTop
        simpa using (tendsto_const_nhds.mul h0).add tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall hdist_m)
    · refine ⟨R_base, fun t => ?_⟩
      have hdist_m : ∀ m, dist (L_shift (ψ m) (-(t : ℝ))) (g_neg t) ≤
          (t : ℝ) * titsAngle (ζ_neg (ψ m)) g_neg + R_base := by
        intro m
        let k := ψ m
        let x' := L_shift k 0
        let r_L : GeodesicRay x' :=
          ⟨fun s => L_shift k (-(s : ℝ)), by simp [x'], fun s₁ s₂ => by
            dsimp only [L_shift]; rw [(zpowIsomEquiv g (n_k k)).isometry.dist_eq, hℓ_line]
            have : -(s₁ : ℝ) - -(s₂ : ℝ) = -((s₁ : ℝ) - (s₂ : ℝ)) := by ring
            rw [this, abs_neg]⟩
        let r_g : GeodesicRay x' := rayChangeBase hcat o x' g_neg
        have hr_L_base : rayChangeBase hcat x' o r_L =
            Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_neg k) := by
          symm
          rcases (hℓ_end k).2 with ⟨C, hC⟩
          refine rayChangeBaseFun_unique hcat ⟨C + dist o (zpowIsomEquiv g (n_k k) o), fun s => ?_⟩
          have h1 := Boundary.dist_boundaryAct_le hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_neg k) s
          have h2 : dist (zpowIsomEquiv g (n_k k) (ζ_neg k s)) (L_shift k (-(s : ℝ))) ≤ C := by
            dsimp only [L_shift]; rw [(zpowIsomEquiv g (n_k k)).isometry.dist_eq, dist_comm]; exact hC s
          change dist (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_neg k) s)
            (L_shift k (-(s : ℝ))) ≤ _
          have h1' : dist (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_neg k) s)
              (zpowIsomEquiv g (n_k k) (ζ_neg k s)) ≤ dist o (zpowIsomEquiv g (n_k k) o) := h1
          linarith [dist_triangle (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_neg k) s)
            (zpowIsomEquiv g (n_k k) (ζ_neg k s)) (L_shift k (-(s : ℝ)))]
        have hang : titsAngle r_L r_g = titsAngle (ζ_neg k) g_neg := by
          calc titsAngle r_L r_g
              = titsAngle (rayChangeBase hcat x' o r_L) (rayChangeBase hcat x' o r_g) :=
                (titsAngle_rayChangeBase hcat x' o r_L r_g).symm
            _ = titsAngle (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) (ζ_neg k))
                  (Boundary.boundaryAct hcat hisoZ o (Multiplicative.ofAdd (n_k k)) g_neg) := by
                rw [hr_L_base, show rayChangeBase hcat x' o r_g = g_neg from
                  (rayChangeBase hcat o x').left_inv g_neg, hg_fix_neg (n_k k)]
            _ = titsAngle (ζ_neg k) g_neg := Boundary.titsAngle_boundaryAct hcat hisoZ o _ _ _
        have h1 : dist (r_L t) (r_g t) ≤ (t : ℝ) * titsAngle (ζ_neg k) g_neg := by
          rw [← hang]; exact dist_rays_le_mul_titsAngle r_L r_g t
        have h2 : dist (r_g t) (g_neg t) ≤ dist x' o := dist_rayChangeBase_le hcat o x' g_neg t
        have h3 : dist x' o ≤ R_base := by
          have := dist_triangle x' (c 0) o
          linarith [hL_bdd k]
        exact (dist_triangle (r_L t) (r_g t) (g_neg t)).trans (by linarith)
      have hl := (hℓ_inf_lim (-(t : ℝ))).dist (tendsto_const_nhds (x := g_neg t))
      have hr : Filter.Tendsto (fun m => (t : ℝ) * titsAngle (ζ_neg (ψ m)) g_neg + R_base)
          Filter.atTop (nhds R_base) := by
        have h0 : Filter.Tendsto (fun m => titsAngle (ζ_neg (ψ m)) g_neg) Filter.atTop (nhds 0) := by
          simp only [hζn_ang]
          exact hlim_zero.comp hψ_mono.tendsto_atTop
        simpa using (tendsto_const_nhds.mul h0).add tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall hdist_m)
  -- Contradiction: `2 ≤ dist (L_shift (ψ m) 0) (ℓ_inf 0) → 0`
  have hge2 : ∀ m : ℕ, 2 ≤ dist (L_shift (ψ m) 0) (ℓ_inf 0) := by
    intro m
    let k := ψ m
    let σ_m : ℝ → X := fun s => zpowIsomEquiv g (-n_k k) (ℓ_inf s)
    have hσ_m_line : IsGeodesicLine σ_m := fun s₁ s₂ => by
      dsimp only [σ_m]; rw [(zpowIsomEquiv g (-n_k k)).isometry.dist_eq, hℓ_inf_line]
    have hσ_m_end : LineHasEndpoints σ_m g_pos g_neg := by
      rcases hℓ_inf_end with ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
      constructor
      · refine ⟨C₁ + dist o (zpowIsomEquiv g (-n_k k) o), fun t => ?_⟩
        have h1 : dist (σ_m (t : ℝ)) (zpowIsomEquiv g (-n_k k) (g_pos t)) ≤ C₁ := by
          dsimp only [σ_m]; rw [(zpowIsomEquiv g (-n_k k)).isometry.dist_eq]; exact hC₁ t
        have h2 := Boundary.dist_boundaryAct_le hcat hisoZ o (Multiplicative.ofAdd (-n_k k)) g_pos t
        rw [hg_fix_pos (-n_k k)] at h2
        have h2' : dist (zpowIsomEquiv g (-n_k k) (g_pos t)) (g_pos t) ≤
            dist o (zpowIsomEquiv g (-n_k k) o) := by rw [dist_comm]; exact h2
        linarith [dist_triangle (σ_m (t : ℝ)) (zpowIsomEquiv g (-n_k k) (g_pos t)) (g_pos t)]
      · refine ⟨C₂ + dist o (zpowIsomEquiv g (-n_k k) o), fun t => ?_⟩
        have h1 : dist (σ_m (-(t : ℝ))) (zpowIsomEquiv g (-n_k k) (g_neg t)) ≤ C₂ := by
          dsimp only [σ_m]; rw [(zpowIsomEquiv g (-n_k k)).isometry.dist_eq]; exact hC₂ t
        have h2 := Boundary.dist_boundaryAct_le hcat hisoZ o (Multiplicative.ofAdd (-n_k k)) g_neg t
        rw [hg_fix_neg (-n_k k)] at h2
        have h2' : dist (zpowIsomEquiv g (-n_k k) (g_neg t)) (g_neg t) ≤
            dist o (zpowIsomEquiv g (-n_k k) o) := by rw [dist_comm]; exact h2
        linarith [dist_triangle (σ_m (-(t : ℝ))) (zpowIsomEquiv g (-n_k k) (g_neg t)) (g_neg t)]
    have h2 := hsep_c k σ_m hσ_m_line hσ_m_end 0
    have heq : dist (L_shift k 0) (ℓ_inf 0) = dist (x_k k) (σ_m 0) := by
      dsimp only [L_shift, σ_m]
      rw [hℓ_0 k, ← (zpowIsomEquiv g (n_k k)).isometry.dist_eq (x_k k), ← zpowIsomEquiv_add,
        add_neg_cancel, zpowIsomEquiv_zero]
    rwa [heq]
  have hlim0 : Filter.Tendsto (fun m => dist (L_shift (ψ m) 0) (ℓ_inf 0)) Filter.atTop (nhds 0) := by
    simpa [dist_self] using (hℓ_inf_lim 0).dist (tendsto_const_nhds (x := ℓ_inf 0))
  have hle0 : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Filter.Eventually.of_forall hge2)
  linarith

end SubgroupsCAT0Tits
