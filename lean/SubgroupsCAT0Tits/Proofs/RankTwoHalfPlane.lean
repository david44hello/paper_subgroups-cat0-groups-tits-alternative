-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Proofs.CAT0Basics
public import SubgroupsCAT0Tits.Proofs.VisualBoundary
public import SubgroupsCAT0Tits.Proofs.Busemann
public import SubgroupsCAT0Tits.Proofs.MissingDist

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Section 2.4: Hyperbolic Elements, Parallel-Set Operators, Asymptotic Cone Dimension,
# Filling Density, and Flat Half-Planes (`lem:rt_exists`, `lem:rt_operators`, `prop:rt_half_plane`)
-/
@[expose] public section
namespace SubgroupsCAT0Tits
open Filter Topology MeasureTheory Function
open scoped Pointwise
open SubgroupsCAT0Tits.Boundary
/-! ### Section 1: Existence of Hyperbolic Elements (`lem:rt_exists`) -/
section RTExists
/-- If `x_n` stays within bounded distance `C` of `ξ(t_n)` with `t_n → ∞`, then `x_n → ξ`
in `X ∪ ∂X` (`TendstoRay`). -/
lemma tendstoRay_of_bdd_dist_ray {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {o : X} {x : ℕ → X} {ξ : GeodesicRay o} {t : ℕ → ℝ} {C : ℝ}
    (ht_inf : Tendsto t atTop atTop)
    (hdist : ∀ n, dist (x n) (ξ (Real.toNNReal (t n))) ≤ C) :
    TendstoRay o x ξ := by
  rw [tendstoRay_iff_rayProj hcat]
  have hinf : Tendsto (fun n => dist o (x n)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp ht_inf (max 0 (B + C))
    refine ⟨N, fun n hn => ?_⟩
    have htn0 : 0 ≤ t n := (le_max_left 0 (B + C)).trans (hN n hn)
    have htnB : B + C ≤ t n := (le_max_right 0 (B + C)).trans (hN n hn)
    have hξt : dist o (ξ (Real.toNNReal (t n))) = t n := by
      rw [ray_dist_zero, Real.coe_toNNReal _ htn0]
    have htri := dist_triangle o (x n) (ξ (Real.toNNReal (t n)))
    linarith [hdist n]
  refine ⟨hinf, fun r => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have htn_big := ht_inf.eventually (eventually_ge_atTop (max ((r : ℝ) + 1) (4 * (r : ℝ) * max C 0 / ε + 1)))
  have hdn_big := hinf.eventually (eventually_ge_atTop ((r : ℝ) + 1))
  filter_upwards [htn_big, hdn_big] with n htn hdn
  have htn_r : (r : ℝ) + 1 ≤ t n := le_trans (le_max_left _ _) htn
  have htn_pos : 0 < t n := by linarith [r.coe_nonneg]
  have hr_tn : (r : ℝ) ≤ t n := by linarith
  let t_n : NNReal := Real.toNNReal (t n)
  have htn_coe : (t_n : ℝ) = t n := Real.coe_toNNReal _ htn_pos.le
  let d_n := dist o (x n)
  have hdn_pos : 0 < d_n := by linarith [r.coe_nonneg]
  have hr_dn : (r : ℝ) ≤ d_n := by linarith
  have hmin : min 1 ((r : ℝ) / d_n) = (r : ℝ) / d_n :=
    min_eq_right ((div_le_one hdn_pos).mpr hr_dn)
  have h1 : dist (rayProj hcat o (x n) r) (geoSeg hcat o (x n) ((r : ℝ) / t n)) ≤
      ((r : ℝ) / t n) * max C 0 := by
    rw [rayProj, hmin, (geoSeg_spec hcat o (x n)).2.2 _
      ⟨div_nonneg r.coe_nonneg hdn_pos.le, (div_le_one hdn_pos).mpr hr_dn⟩ _
      ⟨div_nonneg r.coe_nonneg htn_pos.le, (div_le_one htn_pos).mpr hr_tn⟩]
    have halg : |(r : ℝ) / d_n - (r : ℝ) / t n| * d_n = ((r : ℝ) / t n) * |t n - d_n| := by
      have heq : (r : ℝ) / d_n - (r : ℝ) / t n = ((r : ℝ) / t n) * (t n - d_n) / d_n := by
        field_simp [hdn_pos.ne', htn_pos.ne']
      rw [heq, abs_div, abs_mul, abs_of_nonneg (div_nonneg r.coe_nonneg htn_pos.le),
        abs_of_pos hdn_pos, div_mul_cancel₀ _ hdn_pos.ne']
    rw [halg]
    have hdiff : |t n - d_n| ≤ max C 0 := by
      have hξ : dist o (ξ t_n) = t n := by rw [ray_dist_zero, htn_coe]
      have ha : t n - d_n ≤ C := by
        have := dist_triangle o (x n) (ξ t_n); rw [hξ] at this; linarith [hdist n]
      have hb : d_n - t n ≤ C := by
        have := dist_triangle o (ξ t_n) (x n); rw [hξ, dist_comm (ξ t_n)] at this; linarith [hdist n]
      exact (abs_sub_le_iff.mpr ⟨ha, hb⟩).trans (le_max_left C 0)
    exact mul_le_mul_of_nonneg_left hdiff (div_nonneg r.coe_nonneg htn_pos.le)
  have h2 : dist (geoSeg hcat o (x n) ((r : ℝ) / t n)) (ξ r) ≤ ((r : ℝ) / t n) * max C 0 := by
    have hle := cat0_dist_le_mul hcat (geoSeg_spec hcat o (x n)) (seg_of_ray ξ t_n)
      ⟨div_nonneg r.coe_nonneg htn_pos.le, (div_le_one htn_pos).mpr hr_tn⟩
    have hsub : Real.toNNReal (((r : ℝ) / t n) * (t_n : ℝ)) = r := by
      rw [htn_coe, div_mul_cancel₀ _ htn_pos.ne', Real.toNNReal_coe]
    rw [hsub] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left ((hdist n).trans (le_max_left C 0))
      (div_nonneg r.coe_nonneg htn_pos.le))
  have hlt : 2 * (((r : ℝ) / t n) * max C 0) < ε := by
    have hgt : 4 * (r : ℝ) * max C 0 / ε < t n :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) htn)
    have hmul := (div_lt_iff₀ hε).mp hgt
    have hEq : 2 * (((r : ℝ) / t n) * max C 0) * t n = 2 * (r : ℝ) * max C 0 := by
      field_simp [htn_pos.ne']
    have hnn : 0 ≤ 2 * (r : ℝ) * max C 0 := by positivity
    exact lt_of_mul_lt_mul_right (by rw [hEq]; linarith) htn_pos.le
  calc dist (rayProj hcat o (x n) r) (ξ r)
      ≤ dist (rayProj hcat o (x n) r) (geoSeg hcat o (x n) ((r : ℝ) / t n)) +
          dist (geoSeg hcat o (x n) ((r : ℝ) / t n)) (ξ r) := dist_triangle _ _ _
    _ ≤ 2 * (((r : ℝ) / t n) * max C 0) := by linarith
    _ < ε := hlt
/-- **Lemma `lem:rt_exists` (duality form):** If `Γ` acts geometrically on a proper CAT(0)
space `X`, `H ≤ Γ` is a subgroup, and there exists a sequence `(a_n)` in `H` with
`a_n • o → u` and `a_n⁻¹ • o → v` for an antipodal pair `∠_T(u, v) = π`, then `H` contains
a hyperbolic element `g` (with full axis and parallel-set data from `[BH99]`). -/
theorem lemma_rt_exists_of_duality {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) (inp : RankTwoPublishedInputs)
    (H : Subgroup Γ) (o : X) {u v : GeodesicRay o} (huv : titsAngle u v = Real.pi)
    {a : ℕ → H}
    (ha : TendstoRay o (fun n => (a n : Γ) • o) u)
    (hainv : TendstoRay o (fun n => ((a n)⁻¹ : Γ) • o) v) :
    ∃ (g : H) (c : ℝ → X) (τ : ℝ) (Y_g : Set X) (o_Y : Y_g) (P_emb : ℝ → Y_g → X)
      (g_bar : Y_g → Y_g),
      IsGeodesicLine c ∧ 0 < τ ∧ (∀ t : ℝ, (g : Γ) • c t = c (t + τ)) ∧
      IsClosedConvex Y_g ∧
      (∀ y : Y_g, P_emb 0 y = y.1) ∧
      (∀ t : ℝ, P_emb t o_Y = c t) ∧
      (∀ s t : ℝ, ∀ x y : Y_g,
        dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2) ∧
      Isometry g_bar ∧ g_bar o_Y = o_Y ∧
      (∀ (t : ℝ) (y : Y_g), (g : Γ) • P_emb t y = P_emb (t + τ) (g_bar y)) ∧
      (∀ o' : X, ∀ η η' : GeodesicRay o', LineHasEndpoints c η η' →
        ∀ q : GeodesicRay o', titsAngle η q + titsAngle q η' = Real.pi →
          q = η ∨ q = η' ∨
          ∃ (y : GeodesicRay o_Y) (θ : ℝ), 0 < θ ∧ θ < Real.pi ∧
            ∃ C : ℝ, ∀ t : NNReal,
              dist (P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
                (q t) ≤ C) := by
  have hcat : IsCAT0 X := hact.1
  have hiso : ∀ g : Γ, Isometry (fun x : X => g • x) := hact.2.1
  obtain ⟨k₀, hk₀_ge, hsemi⟩ := inp.bh99_geometric_semisimple Γ X hact
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_ge
  let ε : ℝ := 1 / (64 * (k₀ : ℝ) + 8) ^ 2
  have hε_pos : 0 < ε := by positivity
  have hε_bound : 16 * (k₀ : ℝ) * Real.sqrt (2 * ε) + 4 * ε < 1 := by
    have hdenom : 0 < 64 * (k₀ : ℝ) + 8 := by positivity
    have hsqrt_le : Real.sqrt (2 * ε) ≤ 2 / (64 * (k₀ : ℝ) + 8) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      dsimp only [ε]
      have hsq : (2 / (64 * (k₀ : ℝ) + 8)) ^ 2 = 4 / (64 * (k₀ : ℝ) + 8) ^ 2 := by
        rw [div_pow]; norm_num
      rw [hsq]
      have hpos2 : (0 : ℝ) < (64 * (k₀ : ℝ) + 8) ^ 2 := by positivity
      rw [show 2 * (1 / (64 * (k₀ : ℝ) + 8) ^ 2) = 2 / (64 * (k₀ : ℝ) + 8) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hpos2.le
    have h1 : 16 * (k₀ : ℝ) * Real.sqrt (2 * ε) ≤ 32 * (k₀ : ℝ) / (64 * (k₀ : ℝ) + 8) := by
      have h := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 16 * (k₀ : ℝ))
      have hEq : 16 * (k₀ : ℝ) * (2 / (64 * (k₀ : ℝ) + 8)) = 32 * (k₀ : ℝ) / (64 * (k₀ : ℝ) + 8) := by
        ring
      linarith
    have h2 : 32 * (k₀ : ℝ) / (64 * (k₀ : ℝ) + 8) < 1 / 2 := by
      rw [div_lt_div_iff₀ hdenom (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h3 : 4 * ε < 1 / 2 := by
      dsimp only [ε]
      have hsq : (64 * (k₀ : ℝ) + 8) ^ 2 ≥ 64 := by nlinarith
      have hpos2 : (0 : ℝ) < (64 * (k₀ : ℝ) + 8) ^ 2 := by positivity
      rw [show 4 * (1 / (64 * (k₀ : ℝ) + 8) ^ 2) = 4 / (64 * (k₀ : ℝ) + 8) ^ 2 by ring]
      rw [div_lt_div_iff₀ hpos2 (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have h2ε_le1 : 2 * ε ≤ 1 := by
    have : 0 ≤ 16 * (k₀ : ℝ) * Real.sqrt (2 * ε) := by positivity
    linarith
  have hsup1 := (titsAngle_eq_pi_iff u v).mp huv
  have hex_s : ∃ s : Set.Ioi (0 : ℝ),
      1 - ε / 2 < dist (u ⟨s.1, s.2.le⟩) (v ⟨s.1, s.2.le⟩) / (2 * s.1) := by
    by_contra hall
    push Not at hall
    have hle := ciSup_le hall
    linarith
  obtain ⟨s, hs⟩ := hex_s
  have hspos : 0 < s.1 := s.2
  let s' : NNReal := ⟨s.1, hspos.le⟩
  have hs_dist : (2 - ε) * s.1 < dist (u s') (v s') := by
    have := (lt_div_iff₀ (show (0 : ℝ) < 2 * s.1 by linarith)).mp hs
    linarith
  rw [tendstoRay_iff_rayProj hcat] at ha hainv
  have hdist_conv : Tendsto (fun n => dist (rayProj hcat o ((a n : Γ) • o) s')
      (rayProj hcat o (((a n)⁻¹ : Γ) • o) s')) atTop (nhds (dist (u s') (v s'))) :=
    (ha.2 s').dist (hainv.2 s')
  have hev_dist : ∀ᶠ n in atTop,
      (2 - 2 * ε) * s.1 < dist (rayProj hcat o ((a n : Γ) • o) s')
        (rayProj hcat o (((a n)⁻¹ : Γ) • o) s') :=
    hdist_conv.eventually (lt_mem_nhds (by nlinarith))
  have hev_L : ∀ᶠ n in atTop, max (s.1 + 1) 1 ≤ dist o ((a n : Γ) • o) :=
    ha.1.eventually (eventually_ge_atTop _)
  obtain ⟨n, hn_dist, hn_L⟩ := (hev_dist.and hev_L).exists
  let g : H := a n
  let L : ℝ := dist o ((g : Γ) • o)
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hn_L)
  have hs_le_L : s.1 ≤ L := by linarith [le_max_left (s.1 + 1) 1]
  have hL_inv : dist o (((g⁻¹ : H) : Γ) • o) = L := by
    have h1 := (hiso (g : Γ)).dist_eq (((g⁻¹ : H) : Γ) • o) o
    have hmul : (g : Γ) • (((g⁻¹ : H) : Γ) • o) = o := by
      rw [← mul_smul]; simp
    rw [hmul, dist_comm (((g⁻¹ : H) : Γ) • o) o] at h1
    exact h1.symm
  have hcat_cmp := cat0_dist_le_mul hcat
    (geoSeg_spec hcat o ((g : Γ) • o))
    (geoSeg_spec hcat o (((g⁻¹ : H) : Γ) • o))
    (t := s.1 / L) ⟨div_nonneg hspos.le hL_pos.le, (div_le_one hL_pos).mpr hs_le_L⟩
  have hmin1 : min 1 (s.1 / dist o ((g : Γ) • o)) = s.1 / L :=
    min_eq_right ((div_le_one hL_pos).mpr hs_le_L)
  have hmin2 : min 1 (s.1 / dist o (((g⁻¹ : H) : Γ) • o)) = s.1 / L := by
    rw [hL_inv]; exact min_eq_right ((div_le_one hL_pos).mpr hs_le_L)
  have hdist_g2 : dist ((g : Γ) • o) (((g⁻¹ : H) : Γ) • o) = dist o (((g : Γ) ^ 2) • o) := by
    have h1 := (hiso (g : Γ)).dist_eq ((g : Γ) • o) (((g⁻¹ : H) : Γ) • o)
    have hmul1 : (g : Γ) • ((g : Γ) • o) = ((g : Γ) ^ 2) • o := by
      rw [sq, mul_smul]
    have hmul2 : (g : Γ) • (((g⁻¹ : H) : Γ) • o) = o := by
      rw [← mul_smul]; simp
    rw [hmul1, hmul2, dist_comm] at h1
    exact h1.symm
  have hproj_lt : (2 - 2 * ε) * s.1 < (s.1 / L) * dist o (((g : Γ) ^ 2) • o) := by
    have h1 : dist (rayProj hcat o ((g : Γ) • o) s')
        (rayProj hcat o (((g⁻¹ : H) : Γ) • o) s') ≤
        (s.1 / L) * dist o (((g : Γ) ^ 2) • o) := by
      change dist (geoSeg hcat o ((g : Γ) • o) (min 1 (s.1 / dist o ((g : Γ) • o))))
        (geoSeg hcat o (((g⁻¹ : H) : Γ) • o) (min 1 (s.1 / dist o (((g⁻¹ : H) : Γ) • o)))) ≤ _
      rw [hmin1, hmin2, ← hdist_g2]
      exact hcat_cmp
    exact lt_of_lt_of_le hn_dist h1
  let δ : ℝ := 2 * ε * L
  have hδ0 : 0 ≤ δ := by positivity
  have hδL : δ ≤ L := by nlinarith
  have hg2_ge : 2 * L - δ ≤ dist o (((g : Γ) ^ 2) • o) := by
    have hmul := mul_lt_mul_of_pos_right hproj_lt hL_pos
    have hLhs : (2 - 2 * ε) * s.1 * L = s.1 * (2 * L - δ) := by dsimp [δ]; ring
    have hRhs : s.1 / L * dist o (((g : Γ) ^ 2) • o) * L = s.1 * dist o (((g : Γ) ^ 2) • o) := by
      field_simp [hL_pos.ne']
    rw [hLhs, hRhs] at hmul
    exact (lt_of_mul_lt_mul_left hmul hspos.le).le
  have heps_cond : 16 * (k₀ : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ < L ^ 2 := by
    have hsqrt : Real.sqrt (L * δ) = L * Real.sqrt (2 * ε) := by
      have hEq : L * δ = L ^ 2 * (2 * ε) := by dsimp [δ]; ring
      rw [hEq, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le]
    rw [hsqrt]
    have hfac : 16 * (k₀ : ℝ) * L * (L * Real.sqrt (2 * ε)) + 2 * L * δ =
        L ^ 2 * (16 * (k₀ : ℝ) * Real.sqrt (2 * ε) + 4 * ε) := by
      dsimp [δ]; ring
    rw [hfac]
    nlinarith [sq_pos_of_pos hL_pos]
  have hpow_ne := pow_ne_one_of_near_geodesic hcat hiso (K := k₀) (u := (g : Γ)) (p := o)
    hL_pos hδ0 hδL rfl hg2_ge heps_cond
  rcases hsemi (g : Γ) with ⟨k, hk1, hkk₀, hgk⟩ | hhyp
  · exact absurd hgk (hpow_ne k hk1 hkk₀)
  · exact ⟨g, hhyp⟩
/-- **Lemma `lem:rt_exists` (random-walk hitting-measure form):** Given `RandomWalkHittingData`
for a subgroup `H ≤ Γ` of a geometric CAT(0) group `Γ`, `H` contains a hyperbolic element. -/
theorem lemma_rt_exists {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) (inp : RankTwoPublishedInputs)
    (H : Subgroup Γ) [Countable H] (o : X) (μ : CountableProb H) (ℓ : ℝ)
    (rw : RandomWalkHittingData hact.1 (fun h : H => hact.2.1 h.1) o μ ℓ) :
    ∃ (g : H) (c : ℝ → X) (τ : ℝ) (Y_g : Set X) (o_Y : Y_g) (P_emb : ℝ → Y_g → X)
      (g_bar : Y_g → Y_g),
      IsGeodesicLine c ∧ 0 < τ ∧ (∀ t : ℝ, (g : Γ) • c t = c (t + τ)) ∧
      IsClosedConvex Y_g ∧
      (∀ y : Y_g, P_emb 0 y = y.1) ∧
      (∀ t : ℝ, P_emb t o_Y = c t) ∧
      (∀ s t : ℝ, ∀ x y : Y_g,
        dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2) ∧
      Isometry g_bar ∧ g_bar o_Y = o_Y ∧
      (∀ (t : ℝ) (y : Y_g), (g : Γ) • P_emb t y = P_emb (t + τ) (g_bar y)) ∧
      (∀ o' : X, ∀ η η' : GeodesicRay o', LineHasEndpoints c η η' →
        ∀ q : GeodesicRay o', titsAngle η q + titsAngle q η' = Real.pi →
          q = η ∨ q = η' ∨
          ∃ (y : GeodesicRay o_Y) (θ : ℝ), 0 < θ ∧ θ < Real.pi ∧
            ∃ C : ℝ, ∀ t : NNReal,
              dist (P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
                (q t) ≤ C) := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hS_full : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.1 ∈ hitSupport rw.ν ∧ p.2 ∈ hitSupport rw.ν := by
    have h1 : (rw.ν.prod rw.ν) (hitSupport rw.ν ×ˢ hitSupport rw.ν)ᶜ = 0 := by
      have hmeas : MeasurableSet (hitSupport rw.ν ×ˢ hitSupport rw.ν) :=
        (isClosed_hitSupport rw.ν).measurableSet.prod (isClosed_hitSupport rw.ν).measurableSet
      rw [prob_compl_eq_zero_iff hmeas, Measure.prod_prod,
        measure_hitSupport_eq_one hact.1 rw.ν, mul_one]
    rw [ae_iff]
    exact h1
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ := (hS_full.and rw.antipodal_ae).exists
  obtain ⟨a, ha, hainv⟩ := rw.h_duality_of_support u hu v hv
  exact lemma_rt_exists_of_duality hact inp H o huv ha hainv
end RTExists
/-! ### Section 2: Parallel-Set Limit Operators `T_±` (`lem:rt_operators`) -/
section RTOperators
/-- Every geodesic line `c : ℝ → X` in a proper CAT(0) space has ideal endpoints
`c_pos, c_neg : GeodesicRay o` with `LineHasEndpoints c c_pos c_neg` and `∠_T(c_pos, c_neg) = π`. -/
lemma exists_line_endpoints {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) {c : ℝ → X} (hc : IsGeodesicLine c) :
    ∃ (c_pos c_neg : GeodesicRay o),
      LineHasEndpoints c c_pos c_neg ∧ titsAngle c_pos c_neg = Real.pi := by
  let r_pos : GeodesicRay (c 0) :=
    ⟨fun t => c (t : ℝ), rfl, fun s t => hc (s : ℝ) (t : ℝ)⟩
  let r_neg : GeodesicRay (c 0) :=
    ⟨fun t => c (-(t : ℝ)), by simp, fun s t => by
      rw [hc (-(s : ℝ)) (-(t : ℝ))]
      have : -(s : ℝ) - -(t : ℝ) = -((s : ℝ) - (t : ℝ)) := by ring
      rw [this, abs_neg]⟩
  obtain ⟨c_pos, _, _, _, _, hc_pos, _⟩ := exists_ray_from_asymptotic hcat o r_pos
  obtain ⟨c_neg, _, _, _, _, hc_neg, _⟩ := exists_ray_from_asymptotic hcat o r_neg
  refine ⟨c_pos, c_neg, ⟨⟨dist o (c 0), fun t => by rw [dist_comm]; exact hc_pos t⟩,
    ⟨dist o (c 0), fun t => by rw [dist_comm]; exact hc_neg t⟩⟩, ?_⟩
  rw [titsAngle_eq_pi_iff]
  apply le_antisymm (titsAngle_sup_le_one c_pos c_neg)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let C := dist o (c 0)
  obtain ⟨T, hT⟩ := exists_nat_gt (max 1 (C / ε))
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hT))
  have hle_sup := le_ciSup (titsAngle_ratio_bddAbove c_pos c_neg) ⟨(T : ℝ), hT_pos⟩
  let T' : NNReal := ⟨(T : ℝ), hT_pos.le⟩
  have hline : dist (c (T : ℝ)) (c (-(T : ℝ))) = 2 * (T : ℝ) := by
    rw [hc, show (T : ℝ) - -(T : ℝ) = 2 * (T : ℝ) by ring, abs_of_pos (by linarith)]
  have htri : 2 * (T : ℝ) - 2 * C ≤ dist (c_pos T') (c_neg T') := by
    have h1 : dist (c_pos T') (c (T : ℝ)) ≤ C := hc_pos T'
    have h2 : dist (c_neg T') (c (-(T : ℝ))) ≤ C := hc_neg T'
    have h4 := dist_triangle4 (c (T : ℝ)) (c_pos T') (c_neg T') (c (-(T : ℝ)))
    rw [hline, dist_comm (c (T : ℝ)) (c_pos T')] at h4
    linarith
  have hdiv : 1 - C / (T : ℝ) ≤ dist (c_pos T') (c_neg T') / (2 * (T : ℝ)) := by
    have hEq : (2 * (T : ℝ) - 2 * C) / (2 * (T : ℝ)) = 1 - C / (T : ℝ) := by
      field_simp [hT_pos.ne']
    rw [← hEq]
    exact div_le_div_of_nonneg_right htri (by linarith)
  have hCε : C / (T : ℝ) ≤ ε := by
    have h1 : C / ε < (T : ℝ) := lt_of_le_of_lt (le_max_right _ _) hT
    rw [div_le_iff₀ hT_pos]
    exact ((div_lt_iff₀ hε).mp h1).le.trans (by rw [mul_comm])
  linarith
/-- If an isometry `f : Y → Y` of a proper metric space fixes a basepoint `o_Y`, then there
exists a sequence `n_k ≥ k + 1` such that `f^[n_k] y → y` for every `y : Y`, and in particular
`f` is bijective. -/
lemma exists_iter_tendsto_id_proper {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (o_Y : Y) {f : Y → Y} (hf : Isometry f) (hfix : f o_Y = o_Y) :
    Function.Bijective f ∧
    ∃ n : ℕ → ℕ, (∀ k, k + 1 ≤ n k) ∧
      ∀ y : Y, Tendsto (fun k => f^[n k] y) atTop (nhds y) := by
  have hiter_isom : ∀ m : ℕ, Isometry (f^[m]) := fun m => by
    induction m with
    | zero => exact isometry_id
    | succ m ih => rw [Function.iterate_succ]; exact ih.comp hf
  have hiter_fix : ∀ m : ℕ, f^[m] o_Y = o_Y := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hnet : ∀ k : ℕ, ∃ F : Finset Y,
      ∀ y ∈ Metric.closedBall o_Y ((k : ℝ) + 1), ∃ z ∈ F, dist y z < 1 / ((k : ℝ) + 1) := by
    intro k
    have hcomp : IsCompact (Metric.closedBall o_Y ((k : ℝ) + 1)) :=
      isCompact_closedBall o_Y _
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨F, hFcov⟩ := hcomp.elim_finite_subcover
      (fun z : Y => Metric.ball z (1 / ((k : ℝ) + 1))) (fun _ => Metric.isOpen_ball)
      (fun y _ => Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hpos⟩)
    refine ⟨F, fun y hy => ?_⟩
    rcases Set.mem_iUnion₂.mp (hFcov hy) with ⟨z, hzF, hyz⟩
    exact ⟨z, hzF, Metric.mem_ball.mp hyz⟩
  choose F hF using hnet
  have hex_n : ∀ k : ℕ, ∃ m : ℕ, k + 1 ≤ m ∧
      ∀ z ∈ F k, dist (f^[m] z) z < 1 / ((k : ℝ) + 1) := by
    intro k
    let B : (F k) → Type _ := fun z => Metric.closedBall o_Y (dist z.1 o_Y)
    have : ∀ z : F k, CompactSpace (B z) := fun z =>
      isCompact_iff_compactSpace.mp (isCompact_closedBall o_Y _)
    let seq : ℕ → ∀ z : F k, B z := fun r z =>
      ⟨f^[r] z.1, by
        rw [Metric.mem_closedBall, ← hiter_fix r, (hiter_isom r).dist_eq, hiter_fix r]⟩
    obtain ⟨limPt, -, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (x := seq) (fun _ => Set.mem_univ _)
    have hcauchy : ∀ z : F k, CauchySeq (fun j => f^[φ j] z.1) := fun z =>
      (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) z)).cauchySeq
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hex_N : ∀ z : F k, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
        dist (f^[φ i] z.1) (f^[φ j] z.1) < 1 / ((k : ℝ) + 1) :=
      fun z => Metric.cauchySeq_iff.mp (hcauchy z) _ hpos
    choose N hN using hex_N
    let N₀ : ℕ := (Finset.univ : Finset (F k)).sup N
    let r₁ : ℕ := φ N₀
    let r₂ : ℕ := φ (N₀ + k + 1)
    have hr_le : r₁ + (k + 1) ≤ r₂ := by
      have h1 : N₀ + (k + 1) ≤ N₀ + k + 1 := by omega
      have h2 := hφ_mono.id_le
      have hstep : ∀ d : ℕ, φ N₀ + d ≤ φ (N₀ + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have hlt : φ (N₀ + d) < φ (N₀ + (d + 1)) := hφ_mono (by omega)
          omega
      have := hstep (k + 1)
      omega
    refine ⟨r₂ - r₁, by omega, fun z hz => ?_⟩
    have hN₀_ge : N ⟨z, hz⟩ ≤ N₀ := Finset.le_sup (f := N) (Finset.mem_univ (⟨z, hz⟩ : F k))
    have hlt := hN ⟨z, hz⟩ N₀ hN₀_ge (N₀ + k + 1) (by omega)
    have hcomp : f^[r₁] (f^[r₂ - r₁] z) = f^[r₂] z := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega : r₁ ≤ r₂)]
    rw [dist_comm, ← (hiter_isom r₁).dist_eq, hcomp]
    exact hlt
  choose n hn_ge hn_dist using hex_n
  have hconv : ∀ y : Y, Tendsto (fun k => f^[n k] y) atTop (nhds y) := by
    intro y
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (max (dist y o_Y) (3 / ε))
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk_R : dist y o_Y ≤ (k : ℝ) + 1 := by
      have h1 : dist y o_Y < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      have h2 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    obtain ⟨z, hzF, hyz⟩ := hF k y (Metric.mem_closedBall.mpr hk_R)
    have h1 : dist (f^[n k] y) (f^[n k] z) = dist y z := (hiter_isom (n k)).dist_eq y z
    have h2 : dist (f^[n k] z) z < 1 / ((k : ℝ) + 1) := hn_dist k z hzF
    have h3 : 3 / ((k : ℝ) + 1) < ε := by
      have hgt : 3 / ε < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkK : (K : ℝ) < (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
      rw [div_lt_iff₀ hkpos]
      have hmul := (div_lt_iff₀ hε).mp (hgt.trans hkK)
      linarith
    calc dist (f^[n k] y) y
        ≤ dist (f^[n k] y) (f^[n k] z) + dist (f^[n k] z) z + dist z y := dist_triangle4 _ _ _ _
      _ = dist y z + dist (f^[n k] z) z + dist y z := by rw [h1, dist_comm z y]
      _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by linarith
      _ = 3 / ((k : ℝ) + 1) := by ring
      _ < ε := h3
  have hsurj : Function.Surjective f := fun y => by
    have hcl : IsClosed (Set.range f) := hf.isClosedEmbedding.isClosed_range
    refine hcl.mem_of_tendsto (hconv y) (Eventually.of_forall fun k => ?_)
    have hk1 : 1 ≤ n k := le_trans (Nat.le_add_left 1 k) (hn_ge k)
    refine ⟨f^[n k - 1] y, ?_⟩
    rw [← Function.iterate_succ_apply' f (n k - 1) y]
    congr 1
    exact Nat.sub_add_cancel hk1
  exact ⟨⟨hf.injective, hsurj⟩, n, hn_ge, hconv⟩
/-- From ultrafilter convergence along `ω ≤ atTop` in a first-countable space, extract a
strictly increasing subsequence converging to the same limit. -/
lemma exists_subseq_of_ultrafilter_tendsto {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop)
    {u : ℕ → α} {y : α} (hlim : Tendsto u (ω : Filter ℕ) (nhds y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds y) := by
  obtain ⟨B, hB_bas, hB_anti⟩ := exists_antitone_basis (nhds y)
  have hmem : ∀ k M : ℕ, ∃ n > M, u n ∈ B k := by
    intro k M
    have h1 : u ⁻¹' B k ∈ (ω : Filter ℕ) := hlim (hB_bas.mem_of_mem trivial)
    have h2 : Set.Ioi M ∈ (ω : Filter ℕ) := hω (eventually_gt_atTop M)
    have hne : (u ⁻¹' B k ∩ Set.Ioi M).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem h1 h2)
    rcases hne with ⟨n, hn1, hn2⟩
    exact ⟨n, hn2, hn1⟩
  have hmem0 : ∃ n, u n ∈ B 0 := by
    rcases hmem 0 0 with ⟨n, -, hn⟩; exact ⟨n, hn⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose hmem0)
    (fun k prev => Classical.choose (hmem (k + 1) prev))
  have hφ_mem : ∀ k, u (φ k) ∈ B k := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec hmem0
    | succ k => exact (Classical.choose_spec (hmem (k + 1) (φ k))).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hmem (k + 1) (φ k))).1
  refine ⟨φ, hφ_mono, ?_⟩
  rw [hB_bas.tendsto_right_iff]
  intro k _
  filter_upwards [eventually_ge_atTop k] with j hj
  exact hB_anti hj (hφ_mem j)
/-- Two asymptotic geodesic rays starting at `o` and `o'` stay within distance `dist o o'`
for all `t ≥ 0`. -/
lemma dist_asymptotic_rays_le {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {o o' : X} (ξ : GeodesicRay o) (η : GeodesicRay o')
    (hbdd : ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) (η t) ≤ C) :
    ∀ s : NNReal, dist (ξ s) (η s) ≤ dist o o' := by
  rcases hbdd with ⟨C, hC⟩
  intro s
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (s : ℝ) ((s : ℝ) * max C 0 / ε))
  have hs_lt : (s : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt s.coe_nonneg hs_lt
  have ht : (s : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg s.coe_nonneg hNpos.le, (div_le_one hNpos).mpr hs_lt.le⟩
  have hconv := cat0_dist_convex hcat (seg_of_ray ξ (N : NNReal)) (seg_of_ray η (N : NNReal)) ht
  have hsub : Real.toNNReal (((s : ℝ) / (N : ℝ)) * ((N : NNReal) : ℝ)) = s := by
    simp [div_mul_cancel₀ _ hNpos.ne']
  rw [hsub] at hconv
  have h1 : (1 - (s : ℝ) / (N : ℝ)) * dist o o' ≤ dist o o' := by
    nlinarith [ht.1, dist_nonneg (x := o) (y := o')]
  have h2 : ((s : ℝ) / (N : ℝ)) * dist (ξ N) (η N) ≤ ε := by
    have hC' : dist (ξ N) (η N) ≤ max C 0 := (hC N).trans (le_max_left _ _)
    have hgt : (s : ℝ) * max C 0 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hmul := (div_lt_iff₀ hε).mp hgt
    calc ((s : ℝ) / (N : ℝ)) * dist (ξ N) (η N)
        ≤ ((s : ℝ) / (N : ℝ)) * max C 0 := mul_le_mul_of_nonneg_left hC' ht.1
      _ = ((s : ℝ) * max C 0) / (N : ℝ) := by ring
      _ ≤ ε := (div_le_iff₀ hNpos).mpr (by linarith)
  linarith
/-- **Lemma `lem:rt_operators`:** Given a hyperbolic isometry `g ∈ H` with axis `c`,
endpoints `g^±`, and parallel-set splitting `P(c) ≅ ℝ × Y_g` with elliptic factor `g_bar`
on `Y_g`, there exist maps `T_+, T_- : ∂X → ∂X` that are `1`-Lipschitz for `titsAngle`,
preserve every closed `H`-invariant subset of `∂X`, map into `G(g^+, g^-) = ∂P(c)`,
fix `G(g^+, g^-)` pointwise, and satisfy `∠_T(g^-, T_+ p) = ∠_T(g^-, p)` and
`∠_T(g^+, T_- p) = ∠_T(g^+, p)` for all `p ∈ ∂X`. -/
theorem lemma_rt_operators {H X : Type*} [Group H] [MetricSpace X] [ProperSpace X] [MulAction H X]
    (hcat : IsCAT0 X) (hiso : ∀ h : H, Isometry (fun x : X => h • x)) (o : X)
    (g : H) (c : ℝ → X) (τ : ℝ) (Y_g : Set X) (o_Y : Y_g) (P_emb : ℝ → Y_g → X)
    (g_bar : Y_g → Y_g)
    (hc : IsGeodesicLine c) (hτ : 0 < τ) (hg_axis : ∀ t : ℝ, g • c t = c (t + τ))
    (hY_conv : IsClosedConvex Y_g)
    (_hP0 : ∀ y : Y_g, P_emb 0 y = y.1)
    (hPc : ∀ t : ℝ, P_emb t o_Y = c t)
    (hP_dist : ∀ s t : ℝ, ∀ x y : Y_g,
      dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2)
    (hg_bar_isom : Isometry g_bar) (hg_bar_fix : g_bar o_Y = o_Y)
    (hg_prod : ∀ (t : ℝ) (y : Y_g), g • P_emb t y = P_emb (t + τ) (g_bar y))
    (g_pos g_neg : GeodesicRay o) (hends : LineHasEndpoints c g_pos g_neg)
    (hparallel_bd : ∀ q : GeodesicRay o, titsAngle g_pos q + titsAngle q g_neg = Real.pi →
      q = g_pos ∨ q = g_neg ∨
      ∃ (y : GeodesicRay o_Y) (θ : ℝ), 0 < θ ∧ θ < Real.pi ∧
        ∃ C : ℝ, ∀ t : NNReal,
          dist (P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
            (q t) ≤ C) :
    ∃ (T_pos T_neg : GeodesicRay o → GeodesicRay o),
      (∀ p q : GeodesicRay o, titsAngle (T_pos p) (T_pos q) ≤ titsAngle p q) ∧
      (∀ p q : GeodesicRay o, titsAngle (T_neg p) (T_neg q) ≤ titsAngle p q) ∧
      (∀ M : Set (GeodesicRay o), IsClosed M →
        (∀ h : H, ∀ ξ ∈ M, boundaryAct hcat hiso o h ξ ∈ M) →
        ∀ p ∈ M, T_pos p ∈ M ∧ T_neg p ∈ M) ∧
      (∀ p : GeodesicRay o,
        titsAngle g_pos (T_pos p) + titsAngle (T_pos p) g_neg = Real.pi ∧
        titsAngle g_pos (T_neg p) + titsAngle (T_neg p) g_neg = Real.pi) ∧
      (∀ q : GeodesicRay o, titsAngle g_pos q + titsAngle q g_neg = Real.pi →
        T_pos q = q ∧ T_neg q = q) ∧
      (∀ p : GeodesicRay o,
        titsAngle g_neg (T_pos p) = titsAngle g_neg p ∧
        titsAngle g_pos (T_neg p) = titsAngle g_pos p) := by
  have _ : ProperSpace Y_g := ⟨fun x r => by
    have hcomp : IsCompact (Metric.closedBall x.1 r ∩ Y_g) :=
      (isCompact_closedBall x.1 r).inter_right hY_conv.1
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hEq : (Subtype.val : Y_g → X) '' Metric.closedBall x r = Metric.closedBall x.1 r ∩ Y_g := by
      ext y
      simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨z, hz⟩, hdz, rfl⟩; exact ⟨hdz, hz⟩
      · rintro ⟨hdy, hy⟩; exact ⟨⟨y, hy⟩, hdy, rfl⟩
    rw [hEq]; exact hcomp⟩
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have _ : T2Space (GeodesicRay o) := ray_t2Space o
  have _ : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  obtain ⟨hg_bar_bij, n, hn_ge, hg_bar_lim⟩ :=
    exists_iter_tendsto_id_proper o_Y hg_bar_isom hg_bar_fix
  have hn_inf : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (Nat.le_succ k) (hn_ge k)) tendsto_id
  let e_bar : Y_g ≃ Y_g := Equiv.ofBijective g_bar hg_bar_bij
  let g_bar_inv : Y_g → Y_g := e_bar.symm
  have hg_bar_apply : ∀ y : Y_g, g_bar (g_bar_inv y) = y := fun y => e_bar.apply_symm_apply y
  have hg_bar_inv_isom : Isometry g_bar_inv := by
    intro x y
    have h1 := hg_bar_isom (g_bar_inv x) (g_bar_inv y)
    rw [hg_bar_apply, hg_bar_apply] at h1
    exact h1.symm
  have hg_bar_inv_fix : g_bar_inv o_Y = o_Y := by
    apply hg_bar_isom.injective
    rw [hg_bar_apply, hg_bar_fix]
  have hg_bar_inv_iter : ∀ (m : ℕ) (y : Y_g), g_bar^[m] (g_bar_inv^[m] y) = y := fun m => by
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply' g_bar m, Function.iterate_succ_apply g_bar_inv m]
      have : g_bar^[m] (g_bar_inv^[m] (g_bar_inv y)) = g_bar_inv y := ih (g_bar_inv y)
      rw [this]
      exact e_bar.apply_symm_apply y
  have hg_bar_inv_lim : ∀ y : Y_g, Tendsto (fun k => g_bar_inv^[n k] y) atTop (nhds y) := by
    intro y
    have hisom_iter : ∀ m : ℕ, Isometry (g_bar^[m]) := fun m => by
      induction m with
      | zero => exact isometry_id
      | succ m ih => rw [Function.iterate_succ]; exact ih.comp hg_bar_isom
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hg_bar_lim y) ε hε] with k hk
    rw [← (hisom_iter (n k)).dist_eq, hg_bar_inv_iter (n k) y, dist_comm]
    exact hk
  have hg_pow_prod : ∀ (m : ℕ) (t : ℝ) (y : Y_g),
      (g ^ m) • P_emb t y = P_emb (t + (m : ℝ) * τ) (g_bar^[m] y) := fun m => by
    induction m with
    | zero => intro t y; simp
    | succ m ih =>
      intro t y
      rw [pow_succ', mul_smul, ih, hg_prod, Function.iterate_succ_apply']
      push_cast; ring_nf
  have hg_inv_prod : ∀ (t : ℝ) (y : Y_g), g⁻¹ • P_emb t y = P_emb (t - τ) (g_bar_inv y) := by
    intro t y
    apply (hiso g).injective
    dsimp only
    rw [smul_inv_smul, hg_prod, sub_add_cancel, hg_bar_apply]
  have hg_inv_pow_prod : ∀ (m : ℕ) (t : ℝ) (y : Y_g),
      (g ^ m)⁻¹ • P_emb t y = P_emb (t - (m : ℝ) * τ) (g_bar_inv^[m] y) := fun m => by
    induction m with
    | zero => intro t y; simp
    | succ m ih =>
      intro t y
      rw [pow_succ, mul_inv_rev, mul_smul, ih, hg_inv_prod, Function.iterate_succ_apply']
      push_cast; ring_nf
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω_le : (ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hex_pos : ∀ p : GeodesicRay o, ∃ q : GeodesicRay o,
      Tendsto (fun k => boundaryAct hcat hiso o (g ^ n k) p) (ω : Filter ℕ) (nhds q) := fun p => by
    obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (ω.map (fun k => boundaryAct hcat hiso o (g ^ n k) p)) (by simp)
    exact ⟨q, hq⟩
  have hex_neg : ∀ p : GeodesicRay o, ∃ q : GeodesicRay o,
      Tendsto (fun k => boundaryAct hcat hiso o ((g ^ n k)⁻¹) p) (ω : Filter ℕ) (nhds q) := fun p => by
    obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (ω.map (fun k => boundaryAct hcat hiso o ((g ^ n k)⁻¹) p)) (by simp)
    exact ⟨q, hq⟩
  let T_pos : GeodesicRay o → GeodesicRay o := fun p => Classical.choose (hex_pos p)
  let T_neg : GeodesicRay o → GeodesicRay o := fun p => Classical.choose (hex_neg p)
  have hT_pos_lim : ∀ p, Tendsto (fun k => boundaryAct hcat hiso o (g ^ n k) p) (ω : Filter ℕ) (nhds (T_pos p)) :=
    fun p => Classical.choose_spec (hex_pos p)
  have hT_neg_lim : ∀ p, Tendsto (fun k => boundaryAct hcat hiso o ((g ^ n k)⁻¹) p) (ω : Filter ℕ) (nhds (T_neg p)) :=
    fun p => Classical.choose_spec (hex_neg p)
  have hg_fix_pos : boundaryAct hcat hiso o g g_pos = g_pos := by
    rcases hends.1 with ⟨C₁, hC₁⟩
    refine (boundaryAct_unique hcat hiso o g g_pos g_pos ⟨2 * C₁ + τ, fun t => ?_⟩).symm
    have h1 := hC₁ t
    have h2 : dist (g • c (t : ℝ)) (g • g_pos t) = dist (c (t : ℝ)) (g_pos t) := (hiso g).dist_eq _ _
    have h3 : dist (c (t : ℝ)) (c ((t : ℝ) + τ)) = τ := by
      rw [hc, show (t : ℝ) - ((t : ℝ) + τ) = -τ by ring, abs_neg, abs_of_pos hτ]
    have h4 := dist_triangle4 (g_pos t) (c (t : ℝ)) (g • c (t : ℝ)) (g • g_pos t)
    rw [dist_comm (g_pos t) (c (t : ℝ)), h2, hg_axis, h3] at h4
    linarith
  have hg_fix_neg : boundaryAct hcat hiso o g g_neg = g_neg := by
    rcases hends.2 with ⟨C₂, hC₂⟩
    refine (boundaryAct_unique hcat hiso o g g_neg g_neg ⟨2 * C₂ + τ, fun t => ?_⟩).symm
    have h1 := hC₂ t
    have h2 : dist (g • c (-(t : ℝ))) (g • g_neg t) = dist (c (-(t : ℝ))) (g_neg t) := (hiso g).dist_eq _ _
    have h3 : dist (c (-(t : ℝ))) (c (-(t : ℝ) + τ)) = τ := by
      rw [hc, show -(t : ℝ) - (-(t : ℝ) + τ) = -τ by ring, abs_neg, abs_of_pos hτ]
    have h4 := dist_triangle4 (g_neg t) (c (-(t : ℝ))) (g • c (-(t : ℝ))) (g • g_neg t)
    rw [dist_comm (g_neg t) (c (-(t : ℝ))), h2, hg_axis, h3] at h4
    linarith
  have hg_pow_fix_pos : ∀ m : ℕ, boundaryAct hcat hiso o (g ^ m) g_pos = g_pos := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact boundaryAct_one hcat hiso o g_pos
    | succ m ih => rw [pow_succ', boundaryAct_mul, ih, hg_fix_pos]
  have hg_pow_fix_neg : ∀ m : ℕ, boundaryAct hcat hiso o (g ^ m) g_neg = g_neg := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact boundaryAct_one hcat hiso o g_neg
    | succ m ih => rw [pow_succ', boundaryAct_mul, ih, hg_fix_neg]
  have hg_inv_pow_fix_pos : ∀ m : ℕ, boundaryAct hcat hiso o ((g ^ m)⁻¹) g_pos = g_pos := fun m => by
    have h := congrArg (boundaryAct hcat hiso o (g ^ m)⁻¹) (hg_pow_fix_pos m)
    rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h
    exact h.symm
  have hg_inv_pow_fix_neg : ∀ m : ℕ, boundaryAct hcat hiso o ((g ^ m)⁻¹) g_neg = g_neg := fun m => by
    have h := congrArg (boundaryAct hcat hiso o (g ^ m)⁻¹) (hg_pow_fix_neg m)
    rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h
    exact h.symm
  have hang_ends : titsAngle g_pos g_neg = Real.pi := by
    obtain ⟨c_pos, c_neg, hc_ends, hc_pi⟩ := exists_line_endpoints hcat o hc
    have hpos_eq : g_pos = c_pos := by
      rcases hends.1 with ⟨C₁, hC₁⟩; rcases hc_ends.1 with ⟨C₂, hC₂⟩
      refine ray_eq_of_bdd_dist hcat ⟨C₁ + C₂, fun t => ?_⟩
      have htri := dist_triangle (g_pos t) (c (t : ℝ)) (c_pos t)
      rw [dist_comm (g_pos t) (c (t : ℝ))] at htri
      linarith [hC₁ t, hC₂ t]
    have hneg_eq : g_neg = c_neg := by
      rcases hends.2 with ⟨C₁, hC₁⟩; rcases hc_ends.2 with ⟨C₂, hC₂⟩
      refine ray_eq_of_bdd_dist hcat ⟨C₁ + C₂, fun t => ?_⟩
      have htri := dist_triangle (g_neg t) (c (-(t : ℝ))) (c_neg t)
      rw [dist_comm (g_neg t) (c (-(t : ℝ)))] at htri
      linarith [hC₁ t, hC₂ t]
    rw [hpos_eq, hneg_eq]; exact hc_pi
  have htr_pos : ∀ {φ : ℕ → ℕ}, StrictMono φ →
      TendstoRay o (fun k => (g ^ n (φ k)) • o) g_pos := by
    intro φ hφ
    rcases hends.1 with ⟨C₁, hC₁⟩
    refine tendstoRay_of_bdd_dist_ray hcat (t := fun k => (n (φ k) : ℝ) * τ)
      (C := dist o (c 0) + C₁) ?_ (fun k => ?_)
    · exact Tendsto.atTop_mul_const hτ (tendsto_natCast_atTop_atTop.comp (hn_inf.comp hφ.tendsto_atTop))
    · have hiter_oY : ∀ m, g_bar^[m] o_Y = o_Y := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, hg_bar_fix]
      have hgc : (g ^ n (φ k)) • c 0 = c ((n (φ k) : ℝ) * τ) := by
        have h := hg_pow_prod (n (φ k)) 0 o_Y
        rw [hPc, zero_add, hiter_oY (n (φ k)), hPc] at h
        exact h
      have h1 : dist ((g ^ n (φ k)) • o) ((g ^ n (φ k)) • c 0) = dist o (c 0) :=
        (hiso (g ^ n (φ k))).dist_eq o (c 0)
      have h2 := hC₁ (Real.toNNReal ((n (φ k) : ℝ) * τ))
      rw [Real.coe_toNNReal _ (by positivity)] at h2
      have htri := dist_triangle ((g ^ n (φ k)) • o) ((g ^ n (φ k)) • c 0)
        (g_pos (Real.toNNReal ((n (φ k) : ℝ) * τ)))
      rw [h1, hgc] at htri
      linarith
  have htr_neg : ∀ {φ : ℕ → ℕ}, StrictMono φ →
      TendstoRay o (fun k => ((g ^ n (φ k))⁻¹) • o) g_neg := by
    intro φ hφ
    rcases hends.2 with ⟨C₂, hC₂⟩
    refine tendstoRay_of_bdd_dist_ray hcat (t := fun k => (n (φ k) : ℝ) * τ)
      (C := dist o (c 0) + C₂) ?_ (fun k => ?_)
    · exact Tendsto.atTop_mul_const hτ (tendsto_natCast_atTop_atTop.comp (hn_inf.comp hφ.tendsto_atTop))
    · have hiter_oY : ∀ m, g_bar_inv^[m] o_Y = o_Y := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, hg_bar_inv_fix]
      have hgc : ((g ^ n (φ k))⁻¹) • c 0 = c (-((n (φ k) : ℝ) * τ)) := by
        have h := hg_inv_pow_prod (n (φ k)) 0 o_Y
        rw [hPc, zero_sub, hiter_oY (n (φ k)), hPc] at h
        exact h
      have h1 : dist (((g ^ n (φ k))⁻¹) • o) (((g ^ n (φ k))⁻¹) • c 0) = dist o (c 0) :=
        (hiso ((g ^ n (φ k))⁻¹)).dist_eq o (c 0)
      have h2 := hC₂ (Real.toNNReal ((n (φ k) : ℝ) * τ))
      rw [Real.coe_toNNReal _ (by positivity)] at h2
      have htri := dist_triangle (((g ^ n (φ k))⁻¹) • o) (((g ^ n (φ k))⁻¹) • c 0)
        (g_neg (Real.toNNReal ((n (φ k) : ℝ) * τ)))
      rw [h1, hgc] at htri
      linarith
  refine ⟨T_pos, T_neg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `T_pos` is 1-Lipschitz for `titsAngle`.
    intro p q
    have hpair : Tendsto (fun k => (boundaryAct hcat hiso o (g ^ n k) p,
        boundaryAct hcat hiso o (g ^ n k) q)) (ω : Filter ℕ) (nhds (T_pos p, T_pos q)) :=
      (hT_pos_lim p).prodMk_nhds (hT_pos_lim q)
    obtain ⟨φ, -, hφ⟩ := exists_subseq_of_ultrafilter_tendsto hω_le hpair
    exact titsAngle_le_of_tendsto (continuous_fst.continuousAt.tendsto.comp hφ)
      (continuous_snd.continuousAt.tendsto.comp hφ)
      (fun k => (titsAngle_boundaryAct hcat hiso o (g ^ n (φ k)) p q).le)
  · -- `T_neg` is 1-Lipschitz for `titsAngle`.
    intro p q
    have hpair : Tendsto (fun k => (boundaryAct hcat hiso o ((g ^ n k)⁻¹) p,
        boundaryAct hcat hiso o ((g ^ n k)⁻¹) q)) (ω : Filter ℕ) (nhds (T_neg p, T_neg q)) :=
      (hT_neg_lim p).prodMk_nhds (hT_neg_lim q)
    obtain ⟨φ, -, hφ⟩ := exists_subseq_of_ultrafilter_tendsto hω_le hpair
    exact titsAngle_le_of_tendsto (continuous_fst.continuousAt.tendsto.comp hφ)
      (continuous_snd.continuousAt.tendsto.comp hφ)
      (fun k => (titsAngle_boundaryAct hcat hiso o ((g ^ n (φ k))⁻¹) p q).le)
  · -- `T_pos` and `T_neg` preserve every closed `H`-invariant subset `M`.
    intro M hM_cl hM_inv p hp
    exact ⟨hM_cl.mem_of_tendsto (hT_pos_lim p) (Eventually.of_forall fun k => hM_inv (g ^ n k) p hp),
      hM_cl.mem_of_tendsto (hT_neg_lim p) (Eventually.of_forall fun k => hM_inv ((g ^ n k)⁻¹) p hp)⟩
  · -- `T_pos p, T_neg p ∈ G(g_pos, g_neg)`.
    intro p
    constructor
    · obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_of_ultrafilter_tendsto hω_le (hT_pos_lim p)
      have hpi := lemma_pi_conv hcat hiso (htr_pos hφ_mono) (htr_neg hφ_mono)
        (p := fun _ => p) tendsto_const_nhds hφ_lim
      have hlsc : titsAngle g_neg (T_pos p) ≤ titsAngle g_neg p := by
        refine titsAngle_le_of_tendsto tendsto_const_nhds hφ_lim fun k => ?_
        have h := titsAngle_boundaryAct hcat hiso o (g ^ n (φ k)) g_neg p
        rw [hg_pow_fix_neg] at h
        exact h.le
      have htri := pi_le_titsAngle_add_of_eq_pi hcat hang_ends (p := T_pos p)
      rw [titsAngle_symm g_neg (T_pos p)] at hlsc
      linarith
    · obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_of_ultrafilter_tendsto hω_le (hT_neg_lim p)
      have hpi := lemma_pi_conv hcat hiso (htr_neg hφ_mono)
        (by simpa using htr_pos hφ_mono) (p := fun _ => p) tendsto_const_nhds hφ_lim
      have hlsc : titsAngle g_pos (T_neg p) ≤ titsAngle g_pos p := by
        refine titsAngle_le_of_tendsto tendsto_const_nhds hφ_lim fun k => ?_
        have h := titsAngle_boundaryAct hcat hiso o ((g ^ n (φ k))⁻¹) g_pos p
        rw [hg_inv_pow_fix_pos] at h
        exact h.le
      have htri := pi_le_titsAngle_add_of_eq_pi hcat hang_ends (p := T_neg p)
      rw [titsAngle_symm g_neg (T_neg p)] at hpi
      linarith
  · -- `T_pos` and `T_neg` fix `G(g_pos, g_neg)` pointwise.
    intro q hq
    rcases hparallel_bd q hq with hq_pos | hq_neg | ⟨y, θ, hθ0, hθpi, C, hC⟩
    · rw [hq_pos]
      refine ⟨?_, ?_⟩
      · have hconst : (fun k => boundaryAct hcat hiso o (g ^ n k) g_pos) = fun _ => g_pos :=
          funext fun k => hg_pow_fix_pos (n k)
        exact tendsto_nhds_unique (hT_pos_lim g_pos) (by rw [hconst]; exact tendsto_const_nhds)
      · have hconst : (fun k => boundaryAct hcat hiso o ((g ^ n k)⁻¹) g_pos) = fun _ => g_pos :=
          funext fun k => hg_inv_pow_fix_pos (n k)
        exact tendsto_nhds_unique (hT_neg_lim g_pos) (by rw [hconst]; exact tendsto_const_nhds)
    · rw [hq_neg]
      refine ⟨?_, ?_⟩
      · have hconst : (fun k => boundaryAct hcat hiso o (g ^ n k) g_neg) = fun _ => g_neg :=
          funext fun k => hg_pow_fix_neg (n k)
        exact tendsto_nhds_unique (hT_pos_lim g_neg) (by rw [hconst]; exact tendsto_const_nhds)
      · have hconst : (fun k => boundaryAct hcat hiso o ((g ^ n k)⁻¹) g_neg) = fun _ => g_neg :=
          funext fun k => hg_inv_pow_fix_neg (n k)
        exact tendsto_nhds_unique (hT_neg_lim g_neg) (by rw [hconst]; exact tendsto_const_nhds)
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hθpi.le
    let mk_ray : ∀ (f : Y_g → Y_g), Isometry f → f o_Y = o_Y →
        GeodesicRay (c 0) := fun f hf hffix =>
      { toFun := fun t => P_emb ((t : ℝ) * Real.cos θ) (f (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
        map_zero' := by simp [y.map_zero', hffix, hPc]
        dist_eq := fun s t => by
          have hsq := hP_dist ((s : ℝ) * Real.cos θ) ((t : ℝ) * Real.cos θ)
            (f (y (Real.toNNReal ((s : ℝ) * Real.sin θ))))
            (f (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
          have hfdist : dist (f (y (Real.toNNReal ((s : ℝ) * Real.sin θ)))).1
              (f (y (Real.toNNReal ((t : ℝ) * Real.sin θ)))).1 =
              |(s : ℝ) - (t : ℝ)| * Real.sin θ := by
            change dist (f (y (Real.toNNReal ((s : ℝ) * Real.sin θ))))
              (f (y (Real.toNNReal ((t : ℝ) * Real.sin θ)))) = _
            rw [hf.dist_eq, y.dist_eq,
              Real.coe_toNNReal _ (mul_nonneg s.coe_nonneg hsin_nn),
              Real.coe_toNNReal _ (mul_nonneg t.coe_nonneg hsin_nn),
              ← sub_mul, abs_mul, abs_of_nonneg hsin_nn]
          rw [hfdist] at hsq
          have hid : ((s : ℝ) * Real.cos θ - (t : ℝ) * Real.cos θ) ^ 2 +
              (|(s : ℝ) - (t : ℝ)| * Real.sin θ) ^ 2 = |(s : ℝ) - (t : ℝ)| ^ 2 := by
            have h1 : ((s : ℝ) * Real.cos θ - (t : ℝ) * Real.cos θ) ^ 2 =
                ((s : ℝ) - (t : ℝ)) ^ 2 * Real.cos θ ^ 2 := by ring
            have h2 : (|(s : ℝ) - (t : ℝ)| * Real.sin θ) ^ 2 =
                ((s : ℝ) - (t : ℝ)) ^ 2 * Real.sin θ ^ 2 := by rw [mul_pow, sq_abs]
            rw [h1, h2, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, sq_abs]
          rw [hid] at hsq
          nlinarith [dist_nonneg (x := P_emb ((s : ℝ) * Real.cos θ) (f (y (Real.toNNReal ((s : ℝ) * Real.sin θ)))))
            (y := P_emb ((t : ℝ) * Real.cos θ) (f (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))),
            abs_nonneg ((s : ℝ) - (t : ℝ))] }
    let ρ₀ : GeodesicRay (c 0) := mk_ray id isometry_id rfl
    have hq_ρ₀ : ∀ s : NNReal, dist (q s) (ρ₀ s) ≤ dist o (c 0) :=
      dist_asymptotic_rays_le hcat q ρ₀ ⟨C, fun t => by rw [dist_comm]; exact hC t⟩
    have hpos_conv : Tendsto (fun k => boundaryAct hcat hiso o (g ^ n k) q) atTop (nhds q) := by
      rw [ray_tendsto_iff_pointwise]
      intro s
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨R, hR⟩ := exists_nat_gt (max (s : ℝ) ((s : ℝ) * (2 * dist o (c 0) + 1) / ε))
      have hs_lt : (s : ℝ) < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_le_of_lt s.coe_nonneg hs_lt
      let R' : NNReal := (R : NNReal)
      let yR : Y_g := y (Real.toNNReal ((R : ℝ) * Real.sin θ))
      have hev := Metric.tendsto_nhds.mp (hg_bar_lim yR) 1 zero_lt_one
      filter_upwards [hev] with k hk
      have hiter_isom : Isometry (g_bar^[n k]) := by
        induction (n k) with
        | zero => exact isometry_id
        | succ m ih => rw [Function.iterate_succ]; exact ih.comp hg_bar_isom
      have hiter_fix : g_bar^[n k] o_Y = o_Y := by
        induction (n k) with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, hg_bar_fix]
      let ρ_k : GeodesicRay (c 0) := mk_ray (g_bar^[n k]) hiter_isom hiter_fix
      have hqk_ρk : ∀ t : NNReal, dist (boundaryAct hcat hiso o (g ^ n k) q t) (ρ_k t) ≤ dist o (c 0) := by
        refine dist_asymptotic_rays_le hcat (boundaryAct hcat hiso o (g ^ n k) q) ρ_k
          ⟨dist o ((g ^ n k) • o) + C + (n k : ℝ) * τ, fun t => ?_⟩
        have h1 := dist_boundaryAct_le hcat hiso o (g ^ n k) q t
        have h2 : dist ((g ^ n k) • q t) ((g ^ n k) • ρ₀ t) ≤ C := by
          rw [(hiso (g ^ n k)).dist_eq, dist_comm]; exact hC t
        have h3 : dist ((g ^ n k) • ρ₀ t) (ρ_k t) = (n k : ℝ) * τ := by
          change dist ((g ^ n k) • P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
            (P_emb ((t : ℝ) * Real.cos θ) (g_bar^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))) = _
          rw [hg_pow_prod]
          have hsq := hP_dist ((t : ℝ) * Real.cos θ + (n k : ℝ) * τ) ((t : ℝ) * Real.cos θ)
            (g_bar^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
            (g_bar^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
          rw [dist_self, zero_pow (by norm_num), add_zero, add_sub_cancel_left] at hsq
          nlinarith [dist_nonneg (x := P_emb ((t : ℝ) * Real.cos θ + (n k : ℝ) * τ)
            (g_bar^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ)))))
            (y := P_emb ((t : ℝ) * Real.cos θ) (g_bar^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))),
            mul_nonneg (Nat.cast_nonneg (n k)) hτ.le]
        have := dist_triangle4 (boundaryAct hcat hiso o (g ^ n k) q t) ((g ^ n k) • q t)
          ((g ^ n k) • ρ₀ t) (ρ_k t)
        linarith
      have hρk_ρ0 : dist (ρ_k R') (ρ₀ R') < 1 := by
        have hsq := hP_dist ((R' : ℝ) * Real.cos θ) ((R' : ℝ) * Real.cos θ)
          (g_bar^[n k] yR) yR
        rw [sub_self, zero_pow (by norm_num), zero_add] at hsq
        have hsq' : dist (P_emb ((R' : ℝ) * Real.cos θ) (g_bar^[n k] yR))
            (P_emb ((R' : ℝ) * Real.cos θ) yR) ^ 2 = dist (g_bar^[n k] yR) yR ^ 2 := hsq
        have heq : dist (ρ_k R') (ρ₀ R') = dist (g_bar^[n k] yR) yR := by
          change dist (P_emb ((R' : ℝ) * Real.cos θ) (g_bar^[n k] yR))
            (P_emb ((R' : ℝ) * Real.cos θ) yR) = _
          nlinarith [dist_nonneg (x := P_emb ((R' : ℝ) * Real.cos θ) (g_bar^[n k] yR))
            (y := P_emb ((R' : ℝ) * Real.cos θ) yR), dist_nonneg (x := g_bar^[n k] yR) (y := yR)]
        rw [heq]; exact hk
      have hdist_R : dist (boundaryAct hcat hiso o (g ^ n k) q R') (q R') < 2 * dist o (c 0) + 1 := by
        have h4 := dist_triangle4 (boundaryAct hcat hiso o (g ^ n k) q R') (ρ_k R') (ρ₀ R') (q R')
        rw [dist_comm (ρ₀ R') (q R')] at h4
        linarith [hqk_ρk R', hq_ρ₀ R']
      have hmul_le := ray_dist_le_mul hcat (boundaryAct hcat hiso o (g ^ n k) q) q
        (s := s) (t := R') hs_lt.le hR_pos
      have hgt : (s : ℝ) * (2 * dist o (c 0) + 1) / ε < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR
      have hmul_ε := (div_lt_iff₀ hε).mp hgt
      calc dist (boundaryAct hcat hiso o (g ^ n k) q s) (q s)
          ≤ ((s : ℝ) / (R : ℝ)) * dist (boundaryAct hcat hiso o (g ^ n k) q R') (q R') := hmul_le
        _ ≤ ((s : ℝ) / (R : ℝ)) * (2 * dist o (c 0) + 1) :=
            mul_le_mul_of_nonneg_left hdist_R.le (div_nonneg s.coe_nonneg hR_pos.le)
        _ = ((s : ℝ) * (2 * dist o (c 0) + 1)) / (R : ℝ) := by ring
        _ < ε := (div_lt_iff₀ hR_pos).mpr (by linarith)
    have hneg_conv : Tendsto (fun k => boundaryAct hcat hiso o ((g ^ n k)⁻¹) q) atTop (nhds q) := by
      rw [ray_tendsto_iff_pointwise]
      intro s
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨R, hR⟩ := exists_nat_gt (max (s : ℝ) ((s : ℝ) * (2 * dist o (c 0) + 1) / ε))
      have hs_lt : (s : ℝ) < (R : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_le_of_lt s.coe_nonneg hs_lt
      let R' : NNReal := (R : NNReal)
      let yR : Y_g := y (Real.toNNReal ((R : ℝ) * Real.sin θ))
      have hev := Metric.tendsto_nhds.mp (hg_bar_inv_lim yR) 1 zero_lt_one
      filter_upwards [hev] with k hk
      have hiter_isom : Isometry (g_bar_inv^[n k]) := by
        induction (n k) with
        | zero => exact isometry_id
        | succ m ih => rw [Function.iterate_succ]; exact ih.comp hg_bar_inv_isom
      have hiter_fix : g_bar_inv^[n k] o_Y = o_Y := by
        induction (n k) with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, hg_bar_inv_fix]
      let ρ_k : GeodesicRay (c 0) := mk_ray (g_bar_inv^[n k]) hiter_isom hiter_fix
      have hqk_ρk : ∀ t : NNReal, dist (boundaryAct hcat hiso o ((g ^ n k)⁻¹) q t) (ρ_k t) ≤ dist o (c 0) := by
        refine dist_asymptotic_rays_le hcat (boundaryAct hcat hiso o ((g ^ n k)⁻¹) q) ρ_k
          ⟨dist o (((g ^ n k)⁻¹) • o) + C + (n k : ℝ) * τ, fun t => ?_⟩
        have h1 := dist_boundaryAct_le hcat hiso o ((g ^ n k)⁻¹) q t
        have h2 : dist (((g ^ n k)⁻¹) • q t) (((g ^ n k)⁻¹) • ρ₀ t) ≤ C := by
          rw [(hiso ((g ^ n k)⁻¹)).dist_eq, dist_comm]; exact hC t
        have h3 : dist (((g ^ n k)⁻¹) • ρ₀ t) (ρ_k t) = (n k : ℝ) * τ := by
          change dist (((g ^ n k)⁻¹) • P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
            (P_emb ((t : ℝ) * Real.cos θ) (g_bar_inv^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))) = _
          rw [hg_inv_pow_prod]
          have hsq := hP_dist ((t : ℝ) * Real.cos θ - (n k : ℝ) * τ) ((t : ℝ) * Real.cos θ)
            (g_bar_inv^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
            (g_bar_inv^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
          rw [dist_self, zero_pow (by norm_num), add_zero] at hsq
          have hsub : ((t : ℝ) * Real.cos θ - (n k : ℝ) * τ - (t : ℝ) * Real.cos θ) ^ 2 =
              ((n k : ℝ) * τ) ^ 2 := by ring
          rw [hsub] at hsq
          nlinarith [dist_nonneg (x := P_emb ((t : ℝ) * Real.cos θ - (n k : ℝ) * τ)
            (g_bar_inv^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ)))))
            (y := P_emb ((t : ℝ) * Real.cos θ) (g_bar_inv^[n k] (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))),
            mul_nonneg (Nat.cast_nonneg (n k)) hτ.le]
        have := dist_triangle4 (boundaryAct hcat hiso o ((g ^ n k)⁻¹) q t) (((g ^ n k)⁻¹) • q t)
          (((g ^ n k)⁻¹) • ρ₀ t) (ρ_k t)
        linarith
      have hρk_ρ0 : dist (ρ_k R') (ρ₀ R') < 1 := by
        have hsq := hP_dist ((R' : ℝ) * Real.cos θ) ((R' : ℝ) * Real.cos θ)
          (g_bar_inv^[n k] yR) yR
        rw [sub_self, zero_pow (by norm_num), zero_add] at hsq
        have hsq' : dist (P_emb ((R' : ℝ) * Real.cos θ) (g_bar_inv^[n k] yR))
            (P_emb ((R' : ℝ) * Real.cos θ) yR) ^ 2 = dist (g_bar_inv^[n k] yR) yR ^ 2 := hsq
        have heq : dist (ρ_k R') (ρ₀ R') = dist (g_bar_inv^[n k] yR) yR := by
          change dist (P_emb ((R' : ℝ) * Real.cos θ) (g_bar_inv^[n k] yR))
            (P_emb ((R' : ℝ) * Real.cos θ) yR) = _
          nlinarith [dist_nonneg (x := P_emb ((R' : ℝ) * Real.cos θ) (g_bar_inv^[n k] yR))
            (y := P_emb ((R' : ℝ) * Real.cos θ) yR), dist_nonneg (x := g_bar_inv^[n k] yR) (y := yR)]
        rw [heq]; exact hk
      have hdist_R : dist (boundaryAct hcat hiso o ((g ^ n k)⁻¹) q R') (q R') < 2 * dist o (c 0) + 1 := by
        have h4 := dist_triangle4 (boundaryAct hcat hiso o ((g ^ n k)⁻¹) q R') (ρ_k R') (ρ₀ R') (q R')
        rw [dist_comm (ρ₀ R') (q R')] at h4
        linarith [hqk_ρk R', hq_ρ₀ R']
      have hmul_le := ray_dist_le_mul hcat (boundaryAct hcat hiso o ((g ^ n k)⁻¹) q) q
        (s := s) (t := R') hs_lt.le hR_pos
      have hgt : (s : ℝ) * (2 * dist o (c 0) + 1) / ε < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR
      have hmul_ε := (div_lt_iff₀ hε).mp hgt
      calc dist (boundaryAct hcat hiso o ((g ^ n k)⁻¹) q s) (q s)
          ≤ ((s : ℝ) / (R : ℝ)) * dist (boundaryAct hcat hiso o ((g ^ n k)⁻¹) q R') (q R') := hmul_le
        _ ≤ ((s : ℝ) / (R : ℝ)) * (2 * dist o (c 0) + 1) :=
            mul_le_mul_of_nonneg_left hdist_R.le (div_nonneg s.coe_nonneg hR_pos.le)
        _ = ((s : ℝ) * (2 * dist o (c 0) + 1)) / (R : ℝ) := by ring
        _ < ε := (div_lt_iff₀ hR_pos).mpr (by linarith)
    exact ⟨tendsto_nhds_unique (hT_pos_lim q) (hpos_conv.mono_left hω_le),
      tendsto_nhds_unique (hT_neg_lim q) (hneg_conv.mono_left hω_le)⟩
  · -- `∠_T(g_neg, T_pos p) = ∠_T(g_neg, p)` and `∠_T(g_pos, T_neg p) = ∠_T(g_pos, p)`.
    intro p
    constructor
    · obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_of_ultrafilter_tendsto hω_le (hT_pos_lim p)
      have hpi := lemma_pi_conv hcat hiso (htr_pos hφ_mono) (htr_neg hφ_mono)
        (p := fun _ => p) tendsto_const_nhds hφ_lim
      have hlsc : titsAngle g_neg (T_pos p) ≤ titsAngle g_neg p := by
        refine titsAngle_le_of_tendsto tendsto_const_nhds hφ_lim fun k => ?_
        have h := titsAngle_boundaryAct hcat hiso o (g ^ n (φ k)) g_neg p
        rw [hg_pow_fix_neg] at h
        exact h.le
      have htri := pi_le_titsAngle_add_of_eq_pi hcat hang_ends (p := T_pos p)
      rw [titsAngle_symm g_neg (T_pos p)] at hlsc ⊢
      linarith
    · obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_of_ultrafilter_tendsto hω_le (hT_neg_lim p)
      have hpi := lemma_pi_conv hcat hiso (htr_neg hφ_mono)
        (by simpa using htr_pos hφ_mono) (p := fun _ => p) tendsto_const_nhds hφ_lim
      have hlsc : titsAngle g_pos (T_neg p) ≤ titsAngle g_pos p := by
        refine titsAngle_le_of_tendsto tendsto_const_nhds hφ_lim fun k => ?_
        have h := titsAngle_boundaryAct hcat hiso o ((g ^ n (φ k))⁻¹) g_pos p
        rw [hg_inv_pow_fix_pos] at h
        exact h.le
      have htri := pi_le_titsAngle_add_of_eq_pi hcat hang_ends (p := T_neg p)
      rw [titsAngle_symm g_neg (T_neg p)] at hpi
      linarith
end RTOperators
/-! ### Section 3: Asymptotic Cone Compact Dimension of the Reshetnyak Double -/
section DoubleAsymptoticCone
/-- Covering dimension `≤ d` is preserved under homeomorphisms. -/
lemma hasCoveringDimLE_of_homeomorph {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    (e : K₁ ≃ₜ K₂) {d : ℕ} (hdim : HasCoveringDimLE K₁ d) : HasCoveringDimLE K₂ d := by
  let _ := Classical.propDecidable
  intro m U hU_open hU_cov
  have hU'_open : ∀ i, IsOpen (e ⁻¹' U i) := fun i => (hU_open i).preimage e.continuous
  have hU'_cov : ∀ x : K₁, ∃ i, x ∈ e ⁻¹' U i := fun x => hU_cov (e x)
  obtain ⟨n, V, hV_open, hV_cov, hV_ref, hV_ord⟩ := hdim m (fun i => e ⁻¹' U i) hU'_open hU'_cov
  refine ⟨n, fun j => e.symm ⁻¹' V j, fun j => (hV_open j).preimage e.symm.continuous,
    fun y => ?_, fun j => ?_, fun y => ?_⟩
  · obtain ⟨j, hj⟩ := hV_cov (e.symm y)
    exact ⟨j, hj⟩
  · obtain ⟨i, hi⟩ := hV_ref j
    refine ⟨i, fun y hy => ?_⟩
    have h1 : e.symm y ∈ e ⁻¹' U i := hi hy
    simpa [Set.mem_preimage] using h1
  · simpa [Set.mem_preimage] using hV_ord (e.symm y)
/-- **Asymptotic cone compact dimension of the Reshetnyak double `X̂ = X⁻ ∪_F X⁺`:**
If `X` is a proper cocompact CAT(0) space of flat rank `≤ 2` and `D : FlatDoubleData F` is the
Reshetnyak double of `X` along a 2-flat `F`, then every asymptotic cone of `X̂` has compact
covering dimension `≤ 2`. -/
theorem double_asymptotic_cone_dim_le_two {X : Type} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X)
    (hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X)
    (hrank : HasFlatRankLE X 2)
    (F : EuclideanSpace ℝ (Fin 2) → X) (D : FlatDoubleData F)
    (inp : RankTwoPublishedInputs) :
    letI := D.instMetric
    HasAsymptoticConeCompactDimLE (Set.univ : Set D.Xhat) 2 := by
  let _ := D.instMetric
  have hX_dim : HasAsymptoticConeCompactDimLE (Set.univ : Set X) 2 :=
    (inp.kleiner_rank_two_dim X (F 0) hcat hcoc hrank).2
  have hsum := inp.topology_dim_theory.2
  intro ω hω_nonpr r star Z _ cls hcone K hK
  rcases hcone with ⟨hr_pos, hr_inf, hcls_dist, hcls_surj⟩
  have hω_Ici : ∀ k : ℕ, Set.Ici k ∈ (ω : Filter ℕ) := by
    intro k
    have hfin : (Set.Ici k)ᶜ.Finite := by
      have : (Set.Ici k)ᶜ = Set.Iio k := Set.compl_Ici
      rw [this]; exact Set.finite_lt_nat k
    have hnot : (Set.Ici k)ᶜ ∉ (ω : Filter ℕ) := hω_nonpr _ hfin
    have hmem : (Set.Ici k)ᶜᶜ ∈ (ω : Filter ℕ) := Ultrafilter.compl_mem_iff_notMem.mpr hnot
    rwa [compl_compl] at hmem
  have hcls_eq_of_ae : ∀ (x y : ℕ → (Set.univ : Set D.Xhat)),
      (∃ C : ℝ, ∀ n, dist (x n).1 (star n).1 ≤ C * r n) →
      (∃ C : ℝ, ∀ n, dist (y n).1 (star n).1 ≤ C * r n) →
      {n : ℕ | x n = y n} ∈ (ω : Filter ℕ) → cls x = cls y := by
    intro x y hx hy heq
    have hlim := hcls_dist x y hx hy
    have hzero : Tendsto (fun n => (r n)⁻¹ * dist (x n).1 (y n).1) (ω : Filter ℕ) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [heq] with n hn
      simp [hn]
    exact dist_eq_zero.mp (tendsto_nhds_unique hlim hzero)
  by_cases hbdd_F : ∃ M : ℝ, 0 ≤ M ∧
      {n : ℕ | ∃ u : EuclideanSpace ℝ (Fin 2), dist (star n).1 (D.inclPos (F u)) ≤ M * r n} ∈ (ω : Filter ℕ)
  · -- Case 1: Bounded rescaled distance to `F`. Exhibit `Z` as the union of two closed copies
    rcases hbdd_F with ⟨M, hM0, hS_mem⟩
    let S : Set ℕ :=
      {n : ℕ | ∃ u : EuclideanSpace ℝ (Fin 2), dist (star n).1 (D.inclPos (F u)) ≤ M * r n}
    classical
    let u_star : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
      if h : n ∈ S then Classical.choose h else 0
    have hu_star_pos : ∀ n ∈ S, dist (star n).1 (D.inclPos (F (u_star n))) ≤ M * r n := fun n hn => by
      simp only [u_star, hn, ↓reduceDIte]; exact Classical.choose_spec hn
    have hu_star_neg : ∀ n ∈ S, dist (star n).1 (D.inclNeg (F (u_star n))) ≤ M * r n := fun n hn => by
      have hseam : D.inclPos (F (u_star n)) = D.inclNeg (F (u_star n)) :=
        (D.seam (F (u_star n)) (F (u_star n))).mpr ⟨rfl, ⟨u_star n, rfl⟩⟩
      rw [← hseam]; exact hu_star_pos n hn
    let star_F : ℕ → (Set.univ : Set X) := fun n => ⟨F (u_star n), trivial⟩
    have build_side : ∀ (incl : X → D.Xhat),
        Isometry incl →
        (∀ n ∈ S, dist (star n).1 (incl (F (u_star n))) ≤ M * r n) →
        ∃ W : Set Z, IsClosed W ∧
          (∀ (w : ℕ → (Set.univ : Set D.Xhat)),
            (∃ C, ∀ n, dist (w n).1 (star n).1 ≤ C * r n) →
            {n : ℕ | (w n).1 ∈ Set.range incl} ∈ (ω : Filter ℕ) → cls w ∈ W) ∧
          HasCoveringDimLE (Subtype.val ⁻¹' W : Set K) 2 := by
      intro incl hincl hstar_incl
      let lift : (ℕ → (Set.univ : Set X)) → (ℕ → (Set.univ : Set D.Xhat)) :=
        fun x n => if n ∈ S then ⟨incl (x n).1, trivial⟩ else star n
      have hlift_bdd : ∀ x : ℕ → (Set.univ : Set X),
          (∃ C : ℝ, ∀ n, dist (x n).1 (star_F n).1 ≤ C * r n) →
          ∃ C' : ℝ, ∀ n, dist (lift x n).1 (star n).1 ≤ C' * r n := by
        rintro x ⟨C, hC⟩
        refine ⟨max (C + M) 0, fun n => ?_⟩
        by_cases hn : n ∈ S
        · simp only [lift, hn, ↓reduceIte]
          have h1 : dist (incl (x n).1) (incl (star_F n).1) = dist (x n).1 (star_F n).1 :=
            hincl.dist_eq _ _
          have h2 : dist (incl (star_F n).1) (star n).1 ≤ M * r n := by
            rw [dist_comm]; exact hstar_incl n hn
          have h3 := dist_triangle (incl (x n).1) (incl (star_F n).1) (star n).1
          have h4 : (C + M) * r n ≤ max (C + M) 0 * r n :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hr_pos n).le
          linarith [hC n]
        · simp only [lift, hn, ↓reduceIte, dist_self]
          exact mul_nonneg (le_max_right _ _) (hr_pos n).le
      let W : Set Z := {z : Z | ∃ x : ℕ → (Set.univ : Set X),
        (∃ C : ℝ, ∀ n, dist (x n).1 (star_F n).1 ≤ C * r n) ∧ cls (lift x) = z}
      have hW_mem_of_range : ∀ (w : ℕ → (Set.univ : Set D.Xhat)),
          (∃ C, ∀ n, dist (w n).1 (star n).1 ≤ C * r n) →
          {n : ℕ | (w n).1 ∈ Set.range incl} ∈ (ω : Filter ℕ) → cls w ∈ W := by
        rintro w ⟨C, hC⟩ hrange
        let A : Set ℕ := {n | (w n).1 ∈ Set.range incl} ∩ S
        have hA_mem : A ∈ (ω : Filter ℕ) := Filter.inter_mem hrange hS_mem
        let x : ℕ → (Set.univ : Set X) := fun n =>
          if h : n ∈ A then ⟨Classical.choose h.1, trivial⟩ else star_F n
        have hx_bdd : ∃ C', ∀ n, dist (x n).1 (star_F n).1 ≤ C' * r n := by
          refine ⟨max (C + M) 0, fun n => ?_⟩
          by_cases hn : n ∈ A
          · simp only [x, hn, ↓reduceDIte]
            have hspec : incl (Classical.choose hn.1) = (w n).1 := Classical.choose_spec hn.1
            have h1 : dist (Classical.choose hn.1) (star_F n).1 =
                dist (w n).1 (incl (F (u_star n))) := by
              rw [← hincl.dist_eq, hspec]
            have h2 := dist_triangle (w n).1 (star n).1 (incl (F (u_star n)))
            have h3 := hstar_incl n hn.2
            have h4 : (C + M) * r n ≤ max (C + M) 0 * r n :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hr_pos n).le
            linarith [hC n]
          · simp only [x, hn, ↓reduceDIte, dist_self]
            exact mul_nonneg (le_max_right _ _) (hr_pos n).le
        refine ⟨x, hx_bdd, hcls_eq_of_ae (lift x) w (hlift_bdd x hx_bdd) ⟨C, hC⟩ ?_⟩
        filter_upwards [hA_mem] with n hn
        ext
        simp only [lift, hn.2, ↓reduceIte, x, hn, ↓reduceDIte]
        exact Classical.choose_spec hn.1
      have hW_cl : IsClosed W := by
        rw [← isSeqClosed_iff_isClosed]
        intro z_seq z hz_mem hz_lim
        choose x_seq hx_bdd hx_eq using hz_mem
        obtain ⟨w, ⟨Cw, hCw⟩, hw_eq⟩ := hcls_surj z
        have hex_j : ∀ k : ℕ, ∃ j : ℕ, dist (z_seq j) z < 1 / ((k : ℝ) + 1) := by
          intro k
          have hev := Metric.tendsto_nhds.mp hz_lim (1 / ((k : ℝ) + 1)) (by positivity)
          exact hev.exists
        choose j hj using hex_j
        let T : ℕ → Set ℕ := fun k =>
          S ∩ {n : ℕ | (r n)⁻¹ * dist (lift (x_seq (j k)) n).1 (w n).1 < 2 / ((k : ℝ) + 1)}
        have hT_mem : ∀ k : ℕ, T k ∈ (ω : Filter ℕ) := by
          intro k
          have hlim_k := hcls_dist (lift (x_seq (j k))) w (hlift_bdd _ (hx_bdd (j k))) ⟨Cw, hCw⟩
          rw [hx_eq (j k), hw_eq] at hlim_k
          have hlt : dist (z_seq (j k)) z < 2 / ((k : ℝ) + 1) := by
            have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have h12 : 1 / ((k : ℝ) + 1) < 2 / ((k : ℝ) + 1) :=
              div_lt_div_of_pos_right (by norm_num) hkpos
            exact (hj k).trans h12
          exact Filter.inter_mem hS_mem (hlim_k (gt_mem_nhds hlt))
        let T' : ℕ → Set ℕ := fun k => (⋂ i ∈ Finset.range (k + 1), T i) ∩ Set.Ici k
        have hT'_mem : ∀ k : ℕ, T' k ∈ (ω : Filter ℕ) := fun k =>
          Filter.inter_mem ((Filter.biInter_finset_mem _).mpr fun i _ => hT_mem i) (hω_Ici k)
        have hT'_sub_S : ∀ k n, n ∈ T' k → n ∈ S := fun k n hn =>
          (Set.mem_iInter₂.mp hn.1 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))).1
        let k_max : ℕ → ℕ := fun n =>
          ((Finset.range (n + 1)).filter (fun k => n ∈ T' k)).sup id
        have hk_max_ge : ∀ k n, n ∈ T' k → k ≤ k_max n := by
          intro k n hnk
          have hkn : k ≤ n := hnk.2
          exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hnk⟩)
        have hk_max_mem : ∀ n, n ∈ T' 0 → n ∈ T' (k_max n) := by
          intro n hn0
          have hne : ((Finset.range (n + 1)).filter (fun k => n ∈ T' k)).Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), hn0⟩⟩
          obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup _ hne id
          rw [show k_max n = k from hk_eq]
          exact (Finset.mem_filter.mp hk_mem).2
        let y : ℕ → (Set.univ : Set X) := fun n =>
          if n ∈ T' 0 then x_seq (j (k_max n)) n else star_F n
        have hy_bdd : ∃ C', ∀ n, dist (y n).1 (star_F n).1 ≤ C' * r n := by
          refine ⟨max (2 + Cw + M) 0, fun n => ?_⟩
          by_cases hn0 : n ∈ T' 0
          · simp only [y, hn0, ↓reduceIte]
            have hnk := hk_max_mem n hn0
            have hnS : n ∈ S := hT'_sub_S _ n hnk
            have hdist_lt : (r n)⁻¹ * dist (lift (x_seq (j (k_max n))) n).1 (w n).1 <
                2 / ((k_max n : ℝ) + 1) :=
              (Set.mem_iInter₂.mp hnk.1 (k_max n) (Finset.mem_range.mpr (Nat.lt_succ_self _))).2
            have hdist_le2 : dist (incl (x_seq (j (k_max n)) n).1) (w n).1 ≤ 2 * r n := by
              simp only [lift, hnS, ↓reduceIte] at hdist_lt
              have hdiv : 2 / ((k_max n : ℝ) + 1) ≤ 2 := by
                rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k_max n : ℝ) + 1)]
                linarith [Nat.cast_nonneg (α := ℝ) (k_max n)]
              have h1 : (r n)⁻¹ * dist (incl (x_seq (j (k_max n)) n).1) (w n).1 ≤ 2 :=
                hdist_lt.le.trans hdiv
              have h2 := mul_le_mul_of_nonneg_left h1 (hr_pos n).le
              rwa [← mul_assoc, mul_inv_cancel₀ (hr_pos n).ne', one_mul, mul_comm] at h2
            have h1 : dist (x_seq (j (k_max n)) n).1 (star_F n).1 =
                dist (incl (x_seq (j (k_max n)) n).1) (incl (F (u_star n))) := by
              rw [hincl.dist_eq]
            have h4 := dist_triangle4 (incl (x_seq (j (k_max n)) n).1) (w n).1 (star n).1
              (incl (F (u_star n)))
            have h5 : (2 + Cw + M) * r n ≤ max (2 + Cw + M) 0 * r n :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hr_pos n).le
            linarith [hCw n, hstar_incl n hnS]
          · simp only [y, hn0, ↓reduceIte, dist_self]
            exact mul_nonneg (le_max_right _ _) (hr_pos n).le
        refine ⟨y, hy_bdd, ?_⟩
        rw [← hw_eq]
        apply dist_eq_zero.mp
        apply le_antisymm _ dist_nonneg
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
        have hlim := hcls_dist (lift y) w (hlift_bdd y hy_bdd) ⟨Cw, hCw⟩
        have hle_k : dist (cls (lift y)) (cls w) ≤ 2 / ((k : ℝ) + 1) := by
          refine le_of_tendsto hlim ?_
          filter_upwards [hT'_mem k] with n hnk
          have hn0 : n ∈ T' 0 :=
            ⟨Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hnk.1 i
              (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ (Nat.zero_le k)))),
              Nat.zero_le n⟩
          have hkm_ge : k ≤ k_max n := hk_max_ge k n hnk
          have hkm_mem : n ∈ T' (k_max n) := hk_max_mem n hn0
          have hnS : n ∈ S := hT'_sub_S _ n hnk
          have hlt : (r n)⁻¹ * dist (lift (x_seq (j (k_max n))) n).1 (w n).1 <
              2 / ((k_max n : ℝ) + 1) :=
            (Set.mem_iInter₂.mp hkm_mem.1 (k_max n) (Finset.mem_range.mpr (Nat.lt_succ_self _))).2
          have hy_eq : lift y n = lift (x_seq (j (k_max n))) n := by
            simp only [lift, hnS, ↓reduceIte, y, hn0]
          rw [hy_eq]
          have hdiv_le : 2 / ((k_max n : ℝ) + 1) ≤ 2 / ((k : ℝ) + 1) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have : (k : ℝ) ≤ (k_max n : ℝ) := Nat.cast_le.mpr hkm_ge
            linarith
          exact hlt.le.trans hdiv_le
        have h2k : 2 / ((k : ℝ) + 1) ≤ ε := by
          have hmul := (div_lt_iff₀ hε).mp hk
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          linarith
        exact hle_k.trans h2k
      let cls_W : (ℕ → (Set.univ : Set X)) → W := fun x =>
        if hx : ∃ C : ℝ, ∀ n, dist (x n).1 (star_F n).1 ≤ C * r n then
          ⟨cls (lift x), ⟨x, hx, rfl⟩⟩
        else ⟨cls (lift star_F), ⟨star_F, ⟨0, fun n => by simp⟩, rfl⟩⟩
      have hcone_W : IsAsymptoticCone (Set.univ : Set X) ω r star_F W cls_W := by
        refine ⟨hr_pos, hr_inf, ?_, ?_⟩
        · intro x y hx hy
          simp only [cls_W, hx, hy, ↓reduceDIte]
          have hlim := hcls_dist (lift x) (lift y) (hlift_bdd x hx) (hlift_bdd y hy)
          refine hlim.congr' ?_
          filter_upwards [hS_mem] with n hn
          have hn' : n ∈ S := hn
          simp only [lift, hn', ↓reduceIte, hincl.dist_eq]
        · rintro ⟨z, ⟨x, hx, rfl⟩⟩
          exact ⟨x, hx, by simp [cls_W, hx]⟩
      let K_W : Set W := {w : W | w.1 ∈ K}
      have hK_W_comp : IsCompact K_W := by
        have hcomp_inter : IsCompact (K ∩ W) := hK.inter_right hW_cl
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hEq : (Subtype.val : W → Z) '' K_W = K ∩ W := by
          ext z; simp [K_W, Set.mem_inter_iff]
        rw [hEq]; exact hcomp_inter
      have hdim_KW : HasCoveringDimLE K_W 2 :=
        hX_dim ω hω_nonpr r star_F W cls_W hcone_W K_W hK_W_comp
      let e : K_W ≃ₜ (Subtype.val ⁻¹' W : Set K) :=
        { toFun := fun ⟨⟨z, hzW⟩, hzK⟩ => ⟨⟨z, hzK⟩, hzW⟩
          invFun := fun ⟨⟨z, hzK⟩, hzW⟩ => ⟨⟨z, hzW⟩, hzK⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
            exact continuous_subtype_val.comp continuous_subtype_val
          continuous_invFun := by
            refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
            exact continuous_subtype_val.comp continuous_subtype_val }
      exact ⟨W, hW_cl, hW_mem_of_range, hasCoveringDimLE_of_homeomorph e hdim_KW⟩
    obtain ⟨W_pos, hW_pos_cl, hW_pos_mem, hW_pos_dim⟩ :=
      build_side D.inclPos D.inclPos_isom hu_star_pos
    obtain ⟨W_neg, hW_neg_cl, hW_neg_mem, hW_neg_dim⟩ :=
      build_side D.inclNeg D.inclNeg_isom hu_star_neg
    have hcov_Z : W_pos ∪ W_neg = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨w, hw_bdd, rfl⟩ := hcls_surj z
      have hunion : {n : ℕ | (w n).1 ∈ Set.range D.inclPos} ∪
          {n : ℕ | (w n).1 ∈ Set.range D.inclNeg} = Set.univ := by
        ext n
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have : (w n).1 ∈ Set.range D.inclPos ∪ Set.range D.inclNeg := by rw [D.cover]; trivial
        exact this
      have hmem_u : ({n : ℕ | (w n).1 ∈ Set.range D.inclPos} ∪
          {n : ℕ | (w n).1 ∈ Set.range D.inclNeg}) ∈ (ω : Filter ℕ) := by
        rw [hunion]; exact Filter.univ_mem
      rcases (Ultrafilter.union_mem_iff.mp hmem_u) with hpos | hneg
      · exact Or.inl (hW_pos_mem w hw_bdd hpos)
      · exact Or.inr (hW_neg_mem w hw_bdd hneg)
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let A : Set K := Subtype.val ⁻¹' W_pos
    let B : Set K := Subtype.val ⁻¹' W_neg
    have hA_cl : IsClosed A := hW_pos_cl.preimage continuous_subtype_val
    have hB_cl : IsClosed B := hW_neg_cl.preimage continuous_subtype_val
    have hAB : A ∪ B = Set.univ := by
      ext ⟨z, hz⟩
      simp only [A, B, Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
      have : z ∈ W_pos ∪ W_neg := by rw [hcov_Z]; trivial
      exact this
    exact hsum K A B 2 hA_cl hB_cl hAB hW_pos_dim hW_neg_dim
  · -- Case 2: Rescaled distance from `star n` to `F` tends to infinity along `ω`.
    push Not at hbdd_F
    have hfar : ∀ M : ℝ, 0 ≤ M →
        {n : ℕ | ∀ u : EuclideanSpace ℝ (Fin 2), M * r n < dist (star n).1 (D.inclPos (F u))} ∈
          (ω : Filter ℕ) := by
      intro M hM0
      have hnot := hbdd_F M hM0
      have hcompl : {n : ℕ | ∃ u : EuclideanSpace ℝ (Fin 2), dist (star n).1 (D.inclPos (F u)) ≤ M * r n}ᶜ ∈ (ω : Filter ℕ) :=
        Ultrafilter.compl_mem_iff_notMem.mpr hnot
      have hEq : {n : ℕ | ∃ u : EuclideanSpace ℝ (Fin 2), dist (star n).1 (D.inclPos (F u)) ≤ M * r n}ᶜ =
          {n : ℕ | ∀ u : EuclideanSpace ℝ (Fin 2), M * r n < dist (star n).1 (D.inclPos (F u))} := by
        ext n; simp [not_exists, not_le]
      rwa [hEq] at hcompl
    classical
    have hunion_star : {n : ℕ | (star n).1 ∈ Set.range D.inclPos} ∪
        {n : ℕ | (star n).1 ∈ Set.range D.inclNeg} = Set.univ := by
      ext n
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have : (star n).1 ∈ Set.range D.inclPos ∪ Set.range D.inclNeg := by rw [D.cover]; trivial
      exact this
    have finish_single_side : ∀ (incl other : X → D.Xhat),
        Isometry incl →
        (Set.range incl ∪ Set.range other = Set.univ) →
        (∀ x y : X, dist (incl x) (other y) =
          ⨅ u : EuclideanSpace ℝ (Fin 2), dist x (F u) + dist (F u) y) →
        (∀ u, incl (F u) = D.inclPos (F u)) →
        {n : ℕ | (star n).1 ∈ Set.range incl} ∈ (ω : Filter ℕ) →
        HasCoveringDimLE K 2 := by
      intro incl other hincl hcov hdist_across hF_eq hP_mem
      let P : Set ℕ := {n | (star n).1 ∈ Set.range incl}
      let star_X : ℕ → (Set.univ : Set X) := fun n =>
        if h : n ∈ P then ⟨Classical.choose h, trivial⟩ else ⟨F 0, trivial⟩
      have hstar_X_eq : ∀ n ∈ P, incl (star_X n).1 = (star n).1 := fun n hn => by
        simp only [star_X, hn, ↓reduceDIte]; exact Classical.choose_spec hn
      let lift : (ℕ → (Set.univ : Set X)) → (ℕ → (Set.univ : Set D.Xhat)) :=
        fun x n => if n ∈ P then ⟨incl (x n).1, trivial⟩ else star n
      have hlift_bdd : ∀ x : ℕ → (Set.univ : Set X),
          (∃ C : ℝ, ∀ n, dist (x n).1 (star_X n).1 ≤ C * r n) →
          ∃ C' : ℝ, ∀ n, dist (lift x n).1 (star n).1 ≤ C' * r n := by
        rintro x ⟨C, hC⟩
        refine ⟨max C 0, fun n => ?_⟩
        by_cases hn : n ∈ P
        · simp only [lift, hn, ↓reduceIte, ← hstar_X_eq n hn, hincl.dist_eq]
          exact (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (hr_pos n).le)
        · simp only [lift, hn, ↓reduceIte, dist_self]
          exact mul_nonneg (le_max_right C 0) (hr_pos n).le
      let cls_X : (ℕ → (Set.univ : Set X)) → Z := fun x => cls (lift x)
      have hcone_X : IsAsymptoticCone (Set.univ : Set X) ω r star_X Z cls_X := by
        refine ⟨hr_pos, hr_inf, ?_, ?_⟩
        · intro x y hx hy
          have hlim := hcls_dist (lift x) (lift y) (hlift_bdd x hx) (hlift_bdd y hy)
          refine hlim.congr' ?_
          filter_upwards [hP_mem] with n hn
          have hn' : n ∈ P := hn
          simp only [lift, hn', ↓reduceIte, hincl.dist_eq]
        · intro z
          obtain ⟨w, ⟨C, hC⟩, rfl⟩ := hcls_surj z
          let M : ℝ := max C 0 + 1
          have hM0 : 0 ≤ M := by positivity
          have hE_mem : P ∩ {n | ∀ u, M * r n < dist (star n).1 (D.inclPos (F u))} ∈ (ω : Filter ℕ) :=
            Filter.inter_mem hP_mem (hfar M hM0)
          have hw_in_incl : ∀ n, n ∈ P → (∀ u, M * r n < dist (star n).1 (D.inclPos (F u))) →
              (w n).1 ∈ Set.range incl := by
            intro n hnP hnfar
            have hcov_n : (w n).1 ∈ Set.range incl ∪ Set.range other := by rw [hcov]; trivial
            rcases hcov_n with h1 | ⟨b, hb⟩
            · exact h1
            · exfalso
              have hdist_le : dist (incl (star_X n).1) (other b) < M * r n := by
                rw [hstar_X_eq n hnP, hb, dist_comm]
                have : C * r n < M * r n := by
                  have : C < M := by dsimp [M]; linarith [le_max_left C 0]
                  exact mul_lt_mul_of_pos_right this (hr_pos n)
                exact (hC n).trans_lt this
              rw [hdist_across] at hdist_le
              obtain ⟨u, hu_lt⟩ := exists_lt_of_ciInf_lt hdist_le
              have h1 : dist (star n).1 (D.inclPos (F u)) = dist (star_X n).1 (F u) := by
                rw [← hstar_X_eq n hnP, ← hF_eq u, hincl.dist_eq]
              have h2 := hnfar u
              linarith [dist_nonneg (x := F u) (y := b)]
          let A : Set ℕ := {n | (w n).1 ∈ Set.range incl} ∩ P
          have hA_mem : A ∈ (ω : Filter ℕ) := by
            filter_upwards [hE_mem] with n ⟨hnP, hnfar⟩
            exact ⟨hw_in_incl n hnP hnfar, hnP⟩
          let x : ℕ → (Set.univ : Set X) := fun n =>
            if h : n ∈ A then ⟨Classical.choose h.1, trivial⟩ else star_X n
          have hx_bdd : ∃ C', ∀ n, dist (x n).1 (star_X n).1 ≤ C' * r n := by
            refine ⟨max C 0, fun n => ?_⟩
            by_cases hn : n ∈ A
            · simp only [x, hn, ↓reduceDIte]
              have h1 : dist (Classical.choose hn.1) (star_X n).1 = dist (w n).1 (star n).1 := by
                rw [← hincl.dist_eq, Classical.choose_spec hn.1, hstar_X_eq n hn.2]
              rw [h1]
              exact (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (hr_pos n).le)
            · simp only [x, hn, ↓reduceDIte, dist_self]
              exact mul_nonneg (le_max_right C 0) (hr_pos n).le
          refine ⟨x, hx_bdd, hcls_eq_of_ae (lift x) w (hlift_bdd x hx_bdd) ⟨C, hC⟩ ?_⟩
          filter_upwards [hA_mem] with n hn
          ext
          simp only [lift, hn.2, ↓reduceIte, x, hn, ↓reduceDIte]
          exact Classical.choose_spec hn.1
      exact hX_dim ω hω_nonpr r star_X Z cls_X hcone_X K hK
    have hmem_u : ({n : ℕ | (star n).1 ∈ Set.range D.inclPos} ∪
        {n : ℕ | (star n).1 ∈ Set.range D.inclNeg}) ∈ (ω : Filter ℕ) := by
      rw [hunion_star]; exact Filter.univ_mem
    rcases Ultrafilter.union_mem_iff.mp hmem_u with hpos | hneg
    · exact finish_single_side D.inclPos D.inclNeg D.inclPos_isom D.cover D.dist_across
        (fun _ => rfl) hpos
    · refine finish_single_side D.inclNeg D.inclPos D.inclNeg_isom
        (by rw [Set.union_comm]; exact D.cover) (fun x y => ?_) (fun u => ?_) hneg
      · rw [dist_comm, D.dist_across]
        congr 1; ext u; rw [dist_comm y (F u), dist_comm (F u) x, add_comm]
      · exact ((D.seam (F u) (F u)).mpr ⟨rfl, ⟨u, rfl⟩⟩).symm
/-- Convenience wrapper for `double_asymptotic_cone_dim_le_two` from `IsGeometricAction Γ X`. -/
theorem double_asymptotic_cone_dim_le_two_of_geometric
    {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (F : EuclideanSpace ℝ (Fin 2) → X) (D : FlatDoubleData F)
    (inp : RankTwoPublishedInputs) :
    letI := D.instMetric
    HasAsymptoticConeCompactDimLE (Set.univ : Set D.Xhat) 2 :=
  double_asymptotic_cone_dim_le_two hact.1 ⟨Γ, inferInstance, inferInstance, hact.2.1, hact.2.2.2⟩
    hrank F D inp
end DoubleAsymptoticCone
/-! ### Section 4: Filling Density and Integral Current Operations -/
section FillingDensity
/-- Existence of a compactly supported integral `3`-current filling `T` on `B_r(p)`. -/
def HasFilling {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : X) (r : ℝ) (T : MetricFunctional X 2) : Prop :=
  ∃ V : MetricFunctional X 3,
    IsIntegralCurrent 3 V ∧ CompactlySupportedCurrent V ∧
    ∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r →
      T b π = currentBoundarySucc V b π
lemma currentMass_nonneg {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (T : MetricFunctional X k) : 0 ≤ currentMass T := by
  unfold currentMass
  apply Real.sInf_nonneg
  rintro _ ⟨μ, _, _, rfl⟩
  exact ENNReal.toReal_nonneg
lemma currentMass_le_of_controls {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {T : MetricFunctional X k} {μ : Measure X}
    (hfin : IsFiniteMeasure μ) (hctrl : CurrentControls T μ) :
    currentMass T ≤ μ.real Set.univ := by
  unfold currentMass
  refine csInf_le ⟨0, by rintro _ ⟨ν, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ ⟨μ, hfin, hctrl, rfl⟩
lemma exists_measure_controls_lt {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {T : MetricFunctional X k} (hT : IsMetricCurrent T) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ CurrentControls T μ ∧ μ.real Set.univ < currentMass T + ε := by
  have hne : {r : ℝ | ∃ μ : Measure X, IsFiniteMeasure μ ∧ CurrentControls T μ ∧ r = μ.real Set.univ}.Nonempty := by
    rcases hT.finiteMass with ⟨μ, hfin, hctrl⟩
    exact ⟨μ.real Set.univ, μ, hfin, hctrl, rfl⟩
  obtain ⟨r, ⟨μ, hfin, hctrl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨μ, hfin, hctrl, hlt⟩
/-- Filling density in `ENNReal` is always nonnegative (`0 ≤ fillingDensity p r T`). -/
theorem fillingDensity_nonneg {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : X) (r : ℝ) (T : MetricFunctional X 2) :
    0 ≤ fillingDensity p r T :=
  bot_le
/-- Any compactly supported integral `3`-current `V` filling `T` on `B_r(p)` bounds
`fillingDensity p r T ≤ ENNReal.ofReal (currentMass V / r^3)`. -/
theorem fillingDensity_le_of_filling {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : X} {r : ℝ} {T : MetricFunctional X 2} {V : MetricFunctional X 3}
    (hV_int : IsIntegralCurrent 3 V) (hV_supp : CompactlySupportedCurrent V)
    (hfill : ∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r →
      T b π = currentBoundarySucc V b π) :
    fillingDensity p r T ≤ ENNReal.ofReal (currentMass V / r ^ 3) := by
  unfold fillingDensity
  exact sInf_le ⟨V, hV_int, hV_supp, hfill, rfl⟩
/-- If `fillingDensity p r T < c` in `ENNReal`, there exists a compactly supported integral
`3`-current `V` filling `T` on `B_r(p)` with `ENNReal.ofReal (currentMass V / r^3) < c`. -/
lemma exists_filling_lt {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : X} {r : ℝ} {c : ENNReal} {T : MetricFunctional X 2}
    (hlt : fillingDensity p r T < c) :
    ∃ V : MetricFunctional X 3,
      IsIntegralCurrent 3 V ∧ CompactlySupportedCurrent V ∧
      (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r →
        T b π = currentBoundarySucc V b π) ∧
      ENNReal.ofReal (currentMass V / r ^ 3) < c := by
  unfold fillingDensity at hlt
  obtain ⟨m, ⟨V, hV1, hV2, hV3, rfl⟩, hm⟩ := sInf_lt_iff.mp hlt
  exact ⟨V, hV1, hV2, hV3, hm⟩
lemma exists_filling_lt_real {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : X} {r ε : ℝ} (hε : 0 < ε) {T : MetricFunctional X 2}
    (hlt : fillingDensity p r T < ENNReal.ofReal ε) :
    ∃ V : MetricFunctional X 3,
      IsIntegralCurrent 3 V ∧ CompactlySupportedCurrent V ∧
      (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r →
        T b π = currentBoundarySucc V b π) ∧
      currentMass V / r ^ 3 < ε := by
  obtain ⟨V, hV1, hV2, hV3, hVlt⟩ := exists_filling_lt hlt
  exact ⟨V, hV1, hV2, hV3, (ENNReal.ofReal_lt_ofReal_iff hε).mp hVlt⟩
/-- Masked pushforward of a `k`-functional along `f : X → Y`, agreeing with `currentPushforward f T`
on all admissible tuples and vanishing off-domain. -/
noncomputable def currentPushforwardMasked {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {k : ℕ} (f : X → Y) (T : MetricFunctional X k) : MetricFunctional Y k :=
  letI := Classical.propDecidable
  fun b π => if AdmissibleTuple b π then T (b ∘ f) (fun i => π i ∘ f) else 0
lemma boundedLip_comp_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Isometry f) {b : Y → ℝ} (hb : BoundedLip b) :
    BoundedLip (b ∘ f) := by
  rcases hb with ⟨⟨K, hK⟩, M, hM⟩
  exact ⟨⟨K, by simpa using hK.comp hf.lipschitzWith⟩, M, fun x => hM (f x)⟩
lemma admissibleTuple_comp_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {k : ℕ} {f : X → Y} (hf : Isometry f) {b : Y → ℝ} {π : Fin k → Y → ℝ}
    (hadm : AdmissibleTuple b π) :
    AdmissibleTuple (b ∘ f) (fun i => π i ∘ f) :=
  ⟨boundedLip_comp_isometry hf hadm.1, fun i => by
    rcases hadm.2 i with ⟨K, hK⟩
    exact ⟨K, by simpa using hK.comp hf.lipschitzWith⟩⟩
lemma boundedLip_linear_comb {X : Type*} [MetricSpace X]
    {b₁ b₂ : X → ℝ} (h₁ : BoundedLip b₁) (h₂ : BoundedLip b₂) (a c : ℝ) :
    BoundedLip (fun x => a * b₁ x + c * b₂ x) := by
  rcases h₁ with ⟨⟨K₁, hK₁⟩, M₁, hM₁⟩
  rcases h₂ with ⟨⟨K₂, hK₂⟩, M₂, hM₂⟩
  refine ⟨⟨⟨|a|, abs_nonneg a⟩ * K₁ + ⟨|c|, abs_nonneg c⟩ * K₂, ?_⟩,
    |a| * max M₁ 0 + |c| * max M₂ 0, fun x => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 : |b₁ x - b₁ y| ≤ (K₁ : ℝ) * dist x y := by simpa [Real.dist_eq] using hK₁.dist_le_mul x y
    have h2 : |b₂ x - b₂ y| ≤ (K₂ : ℝ) * dist x y := by simpa [Real.dist_eq] using hK₂.dist_le_mul x y
    rw [Real.dist_eq]
    calc |(a * b₁ x + c * b₂ x) - (a * b₁ y + c * b₂ y)|
        = |a * (b₁ x - b₁ y) + c * (b₂ x - b₂ y)| := by ring_nf
      _ ≤ |a * (b₁ x - b₁ y)| + |c * (b₂ x - b₂ y)| := abs_add_le _ _
      _ = |a| * |b₁ x - b₁ y| + |c| * |b₂ x - b₂ y| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * ((K₁ : ℝ) * dist x y) + |c| * ((K₂ : ℝ) * dist x y) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg a))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg c))
      _ = ((⟨|a|, abs_nonneg a⟩ * K₁ + ⟨|c|, abs_nonneg c⟩ * K₂ : NNReal) : ℝ) * dist x y := by
          change |a| * ((K₁ : ℝ) * dist x y) + |c| * ((K₂ : ℝ) * dist x y) =
            (|a| * (K₁ : ℝ) + |c| * (K₂ : ℝ)) * dist x y
          ring
  · calc |a * b₁ x + c * b₂ x| ≤ |a * b₁ x| + |c * b₂ x| := abs_add_le _ _
      _ = |a| * |b₁ x| + |c| * |b₂ x| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * max M₁ 0 + |c| * max M₂ 0 :=
          add_le_add (mul_le_mul_of_nonneg_left ((hM₁ x).trans (le_max_left _ _)) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left ((hM₂ x).trans (le_max_left _ _)) (abs_nonneg c))
lemma lipschitzWith_linear_comb {X : Type*} [MetricSpace X]
    {f₁ f₂ : X → ℝ} {K₁ K₂ : NNReal} (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂) (a c : ℝ) :
    ∃ K : NNReal, LipschitzWith K (fun x => a * f₁ x + c * f₂ x) := by
  refine ⟨⟨|a|, abs_nonneg a⟩ * K₁ + ⟨|c|, abs_nonneg c⟩ * K₂,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 : |f₁ x - f₁ y| ≤ (K₁ : ℝ) * dist x y := by simpa [Real.dist_eq] using h₁.dist_le_mul x y
  have h2 : |f₂ x - f₂ y| ≤ (K₂ : ℝ) * dist x y := by simpa [Real.dist_eq] using h₂.dist_le_mul x y
  rw [Real.dist_eq]
  calc |(a * f₁ x + c * f₂ x) - (a * f₁ y + c * f₂ y)|
      = |a * (f₁ x - f₁ y) + c * (f₂ x - f₂ y)| := by ring_nf
    _ ≤ |a * (f₁ x - f₁ y)| + |c * (f₂ x - f₂ y)| := abs_add_le _ _
    _ = |a| * |f₁ x - f₁ y| + |c| * |f₂ x - f₂ y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * ((K₁ : ℝ) * dist x y) + |c| * ((K₂ : ℝ) * dist x y) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg a))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg c))
    _ = ((⟨|a|, abs_nonneg a⟩ * K₁ + ⟨|c|, abs_nonneg c⟩ * K₂ : NNReal) : ℝ) * dist x y := by
        change |a| * ((K₁ : ℝ) * dist x y) + |c| * ((K₂ : ℝ) * dist x y) =
          (|a| * (K₁ : ℝ) + |c| * (K₂ : ℝ)) * dist x y
        ring
lemma currentControls_pushforwardMasked {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} {f : X → Y} (hf : Isometry f) {T : MetricFunctional X k} {μ : Measure X}
    (hctrl : CurrentControls T μ) :
    CurrentControls (currentPushforwardMasked f T) (μ.map f) := by
  classical
  intro b π hb hπ
  have hadm : AdmissibleTuple b π := ⟨hb, fun i => ⟨1, hπ i⟩⟩
  simp only [currentPushforwardMasked, hadm, ↓reduceIte]
  have h1 := hctrl (b ∘ f) (fun i => π i ∘ f) (boundedLip_comp_isometry hf hb)
    (fun i => by simpa using (hπ i).comp hf.lipschitzWith)
  have hcont_b : Continuous (fun y : Y => |b y|) := by
    rcases hb.1 with ⟨K, hK⟩
    exact hK.continuous.abs
  have hint : ∫ y : Y, |b y| ∂(μ.map f) = ∫ x : X, |b (f x)| ∂μ :=
    integral_map hf.continuous.measurable.aemeasurable hcont_b.aestronglyMeasurable
  rw [hint]
  exact h1
lemma currentMass_pushforwardMasked_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} {f : X → Y} (hf : Isometry f) {T : MetricFunctional X k} (hT : IsMetricCurrent T) :
    currentMass (currentPushforwardMasked f T) ≤ currentMass T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨μ, hfin, hctrl, hlt⟩ := exists_measure_controls_lt hT hε
  have hfin_map : IsFiniteMeasure (μ.map f) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hf.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hfin.measure_univ_lt_top
  have hreal : (μ.map f).real Set.univ = μ.real Set.univ := by
    simp only [Measure.real, Measure.map_apply hf.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ]
  have hle := currentMass_le_of_controls hfin_map (currentControls_pushforwardMasked hf hctrl)
  rw [hreal] at hle
  linarith
lemma isMetricCurrent_pushforwardMasked {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} {f : X → Y} (hf : Isometry f) {T : MetricFunctional X k} (hT : IsMetricCurrent T) :
    IsMetricCurrent (currentPushforwardMasked f T) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b π hnot
    simp [currentPushforwardMasked, hnot]
  · intro b₁ b₂ π a c hb₁ hb₂ hπ
    have hadm1 : AdmissibleTuple b₁ π := ⟨hb₁, hπ⟩
    have hadm2 : AdmissibleTuple b₂ π := ⟨hb₂, hπ⟩
    have hadm12 : AdmissibleTuple (fun x => a * b₁ x + c * b₂ x) π :=
      ⟨boundedLip_linear_comb hb₁ hb₂ a c, hπ⟩
    simp only [currentPushforwardMasked, hadm1, hadm2, hadm12, ↓reduceIte]
    exact hT.linearFirst (b₁ ∘ f) (b₂ ∘ f) (fun i => π i ∘ f) a c
      (boundedLip_comp_isometry hf hb₁) (boundedLip_comp_isometry hf hb₂)
      (fun i => by rcases hπ i with ⟨K, hK⟩; exact ⟨K, by simpa using hK.comp hf.lipschitzWith⟩)
  · intro b π i g a c hadm hg
    rcases hadm.2 i with ⟨K₁, hK₁⟩
    rcases hg with ⟨K₂, hK₂⟩
    have hadm_g : AdmissibleTuple b (Function.update π i g) := by
      refine ⟨hadm.1, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simpa using ⟨K₂, hK₂⟩
      · simpa [hj] using hadm.2 j
    have hadm_lin : AdmissibleTuple b (Function.update π i (fun x => a * π i x + c * g x)) := by
      refine ⟨hadm.1, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simpa using lipschitzWith_linear_comb hK₁ hK₂ a c
      · simpa [hj] using hadm.2 j
    simp only [currentPushforwardMasked, hadm, hadm_g, hadm_lin, ↓reduceIte]
    have hupd1 : (fun j => Function.update π i (fun x => a * π i x + c * g x) j ∘ f) =
        Function.update (fun j => π j ∘ f) i (fun x => a * (π i ∘ f) x + c * (g ∘ f) x) := by
      ext j x
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hupd2 : (fun j => Function.update π i g j ∘ f) =
        Function.update (fun j => π j ∘ f) i (g ∘ f) := by
      ext j x
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hupd1, hupd2]
    exact hT.linearCoord (b ∘ f) (fun j => π j ∘ f) i (g ∘ f) a c
      (admissibleTuple_comp_isometry hf hadm)
      ⟨K₂, by simpa using hK₂.comp hf.lipschitzWith⟩
  · intro b π πs hb hlip hlim
    have hπ_lip : ∀ i, ∃ K : NNReal, LipschitzWith K (π i) := fun i => by
      rcases hlip i with ⟨K, hK⟩
      refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      exact le_of_tendsto ((hlim i x).dist (hlim i y))
        (Eventually.of_forall fun j => (hK j).dist_le_mul x y)
    have hadm : AdmissibleTuple b π := ⟨hb, hπ_lip⟩
    have hadms : ∀ j, AdmissibleTuple b (πs j) := fun j =>
      ⟨hb, fun i => by rcases hlip i with ⟨K, hK⟩; exact ⟨K, hK j⟩⟩
    have hconv := hT.sequentialContinuity (b ∘ f) (fun i => π i ∘ f) (fun j i => πs j i ∘ f)
      (boundedLip_comp_isometry hf hb)
      (fun i => by rcases hlip i with ⟨K, hK⟩; exact ⟨K, fun j => by simpa using (hK j).comp hf.lipschitzWith⟩)
      (fun i x => hlim i (f x))
    simpa [currentPushforwardMasked, hadm, hadms] using hconv
  · intro b π hadm hloc
    simp only [currentPushforwardMasked, hadm, ↓reduceIte]
    rcases hloc with ⟨i, U, c, hU_open, hsupp, hconst⟩
    refine hT.locality (b ∘ f) (fun j => π j ∘ f) (admissibleTuple_comp_isometry hf hadm)
      ⟨i, f ⁻¹' U, c, hU_open.preimage hf.continuous, fun x hx => hsupp hx, fun x hx => hconst (f x) hx⟩
  · rcases hT.finiteMass with ⟨μ, hfin, hctrl⟩
    refine ⟨μ.map f, ⟨?_⟩, currentControls_pushforwardMasked hf hctrl⟩
    rw [Measure.map_apply hf.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hfin.measure_univ_lt_top
lemma integerRectifiable_pushforwardMasked {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} {f : X → Y} (hf : Isometry f) {T : MetricFunctional X k}
    (hrect : IntegerRectifiable T) :
    IntegerRectifiable (currentPushforwardMasked f T) := by
  classical
  rcases hrect with ⟨C, hdisj, hcurr, hsum, hact⟩
  let C' : ℕ → IntegerChart Y k := fun i =>
    { domain := (C i).domain
      borel := (C i).borel
      bounded := (C i).bounded
      param := f ∘ (C i).param
      bilipschitz := by
        rcases (C i).bilipschitz with ⟨L, U, hL, hU⟩
        exact ⟨L, U, by simpa using hf.lipschitzWith.comp hL, by simpa using hf.antilipschitzWith.comp hU⟩
      multiplicity := (C i).multiplicity
      integrable := (C i).integrable }
  have haction_eq : ∀ i, (C' i).action = currentPushforwardMasked f (C i).action := by
    intro i
    ext b π
    by_cases hadm : AdmissibleTuple b π
    · have hadmf := admissibleTuple_comp_isometry hf hadm
      simp only [IntegerChart.action, currentPushforwardMasked, hadm, hadmf, ↓reduceIte]
      rfl
    · simp [IntegerChart.action, currentPushforwardMasked, hadm]
  refine ⟨C', ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hrange : ∀ m, Set.range (C' m).param = f '' Set.range (C m).param := fun m => Set.range_comp f _
    rw [hrange i, hrange j]
    exact Set.disjoint_image_of_injective hf.injective (hdisj hij)
  · intro i
    rw [haction_eq i]
    exact isMetricCurrent_pushforwardMasked hf (hcurr i)
  · refine Summable.of_nonneg_of_le (fun i => currentMass_nonneg _) (fun i => ?_) hsum
    rw [haction_eq i]
    exact currentMass_pushforwardMasked_le hf (hcurr i)
  · intro b π
    by_cases hadm : AdmissibleTuple b π
    · simp only [currentPushforwardMasked, hadm, ↓reduceIte, hact]
      congr 1; ext i
      rw [haction_eq i]; simp [currentPushforwardMasked, hadm]
    · simp only [currentPushforwardMasked, hadm, ↓reduceIte]
      have h0 : (fun i => (C' i).action b π) = fun _ => (0 : ℝ) := by
        ext i; rw [haction_eq i]; simp [currentPushforwardMasked, hadm]
      rw [h0, tsum_zero]
lemma currentBoundarySucc_pushforwardMasked {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {k : ℕ} {f : X → Y} (hf : Isometry f) (V : MetricFunctional X (k + 1)) :
    currentBoundarySucc (currentPushforwardMasked f V) =
      currentPushforwardMasked f (currentBoundarySucc V) := by
  classical
  ext b π
  by_cases hadm : AdmissibleTuple b π
  · have hadm1 : AdmissibleTuple (fun _ : Y => (1 : ℝ)) (Matrix.vecCons b π) := by
      refine ⟨⟨⟨0, LipschitzWith.const 1⟩, 1, fun _ => by norm_num⟩, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => hadm.2 j) i
      exact hadm.1.1
    have hadmf := admissibleTuple_comp_isometry hf hadm
    simp only [currentBoundarySucc, currentPushforwardMasked, hadm, hadm1, hadmf, ↓reduceIte]
    have hvec : (fun i => Matrix.vecCons b π i ∘ f) = Matrix.vecCons (b ∘ f) (fun j => π j ∘ f) := by
      ext i x; refine Fin.cases rfl (fun _ => rfl) i
    rw [hvec]; rfl
  · simp [currentBoundarySucc, currentPushforwardMasked, hadm]
lemma isIntegralCurrent_pushforwardMasked {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {k : ℕ} {f : X → Y} (hf : Isometry f) {V : MetricFunctional X (k + 1)}
    (hV : IsIntegralCurrent (k + 1) V) :
    IsIntegralCurrent (k + 1) (currentPushforwardMasked f V) := by
  rcases hV with ⟨h1, h2, h3, h4⟩
  refine ⟨isMetricCurrent_pushforwardMasked hf h1,
    integerRectifiable_pushforwardMasked hf h2, ?_, ?_⟩
  · rw [currentBoundarySucc_pushforwardMasked hf]; exact isMetricCurrent_pushforwardMasked hf h3
  · rw [currentBoundarySucc_pushforwardMasked hf]; exact integerRectifiable_pushforwardMasked hf h4
lemma compactlySupported_pushforwardMasked {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {k : ℕ} {f : X → Y} (hf : Isometry f) {V : MetricFunctional X k}
    (hsupp : CompactlySupportedCurrent V) :
    CompactlySupportedCurrent (currentPushforwardMasked f V) := by
  classical
  rcases hsupp with ⟨K, hK, hV0⟩
  refine ⟨f '' K, hK.image hf.continuous, fun b π hadm hb0 => ?_⟩
  simp only [currentPushforwardMasked, hadm, ↓reduceIte]
  exact hV0 (b ∘ f) (fun i => π i ∘ f) (admissibleTuple_comp_isometry hf hadm)
    fun x hx => hb0 (f x) ⟨x, hx, rfl⟩
/-- Pushforward of a filling along an isometry `f : X → Y` produces a filling in `Y` of no larger
mass, so `F_{f(p), r}^Y(f_# T) ≤ F_{p, r}^X(T)` unconditionally in `ENNReal`. -/
theorem fillingDensity_pushforward_isometry_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (p : X) {r : ℝ} (hr : 0 < r)
    (T : MetricFunctional X 2) :
    fillingDensity (f p) r (currentPushforward f T) ≤ fillingDensity p r T := by
  unfold fillingDensity
  refine le_sInf fun m hm => ?_
  rcases hm with ⟨V, hV_int, hV_supp, hV_fill, rfl⟩
  have hW_int := isIntegralCurrent_pushforwardMasked hf hV_int
  have hW_supp := compactlySupported_pushforwardMasked hf hV_supp
  have hW_fill : ∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball (f p) r →
      currentPushforward f T b π = currentBoundarySucc (currentPushforwardMasked f V) b π := by
    intro b π hadm hsupp
    rw [currentBoundarySucc_pushforwardMasked hf]
    classical
    simp only [currentPushforwardMasked, hadm, ↓reduceIte]
    refine hV_fill (b ∘ f) (fun i => π i ∘ f) (admissibleTuple_comp_isometry hf hadm) fun x hx => ?_
    have hfx : f x ∈ Metric.ball (f p) r := hsupp hx
    simpa [Metric.mem_ball, hf.dist_eq] using hfx
  have hle1 : fillingDensity (f p) r (currentPushforward f T) ≤
      ENNReal.ofReal (currentMass (currentPushforwardMasked f V) / r ^ 3) :=
    fillingDensity_le_of_filling hW_int hW_supp hW_fill
  have hmass := currentMass_pushforwardMasked_le hf hV_int.1
  have hdiv : currentMass (currentPushforwardMasked f V) / r ^ 3 ≤ currentMass V / r ^ 3 :=
    div_le_div_of_nonneg_right hmass (pow_nonneg hr.le 3)
  exact hle1.trans (ENNReal.ofReal_le_ofReal hdiv)
/-- Filling density is invariant under every surjective isometry `f : X → Y`. -/
theorem fillingDensity_pushforward_isometry_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (hsurj : Function.Surjective f) (p : X) {r : ℝ} (hr : 0 < r)
    (T : MetricFunctional X 2) :
    fillingDensity (f p) r (currentPushforward f T) = fillingDensity p r T := by
  let e : X ≃ Y := Equiv.ofBijective f ⟨hf.injective, hsurj⟩
  let g : Y → X := e.symm
  have hgf : ∀ x, g (f x) = x := e.symm_apply_apply
  have hfg : ∀ y, f (g y) = y := e.apply_symm_apply
  have hg : Isometry g := fun y₁ y₂ => by
    have h := hf (g y₁) (g y₂)
    rw [hfg, hfg] at h; exact h.symm
  have hback : currentPushforward g (currentPushforward f T) = T := by
    ext b π
    simp only [currentPushforward]
    have hπ : (fun i => (π i ∘ g) ∘ f) = π := by ext i x; simp [hgf]
    change T ((b ∘ g) ∘ f) (fun i => (π i ∘ g) ∘ f) = T b π
    rw [show (b ∘ g) ∘ f = b from by ext x; simp [hgf], hπ]
  have h1 := fillingDensity_pushforward_isometry_le hf p hr T
  have h2 := fillingDensity_pushforward_isometry_le hg (f p) hr (currentPushforward f T)
  rw [hgf, hback] at h2
  exact le_antisymm h1 h2
/-- Pushforward of a `2`-current along a `KΦ`-Lipschitz map `Φ : X → Y` multiplies its mass by
at most `KΦ^2`. -/
lemma currentMass_pushforward_lipschitz_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Φ : X → Y} {KΦ : NNReal} (hΦ : LipschitzWith KΦ Φ)
    {T : MetricFunctional X 2} (hT : IsMetricCurrent T) :
    currentMass (currentPushforward Φ T) ≤ (KΦ : ℝ) ^ 2 * currentMass T := by
  by_cases hK0 : (KΦ : ℝ) = 0
  · have hΦ_const : ∀ x y : X, Φ x = Φ y := fun x y => by
      have h := hΦ.dist_le_mul x y
      rw [hK0, zero_mul] at h
      exact dist_le_zero.mp h
    have hctrl0 : CurrentControls (currentPushforward Φ T) (0 : Measure Y) := by
      intro b π hb hπ
      simp only [integral_zero_measure]
      by_cases hX : Nonempty X
      · rcases hX with ⟨x₀⟩
        have hadm : AdmissibleTuple (b ∘ Φ) (fun i => π i ∘ Φ) := by
          rcases hb with ⟨⟨Kb, hKb⟩, M, hM⟩
          exact ⟨⟨⟨Kb * KΦ, hKb.comp hΦ⟩, M, fun x => hM (Φ x)⟩,
            fun i => ⟨1 * KΦ, (hπ i).comp hΦ⟩⟩
        have hloc := hT.locality (b ∘ Φ) (fun i => π i ∘ Φ) hadm
          ⟨0, Set.univ, π 0 (Φ x₀), isOpen_univ, Set.subset_univ _, fun x _ => congrArg (π 0) (hΦ_const x x₀)⟩
        change |T (b ∘ Φ) (fun i => π i ∘ Φ)| ≤ 0
        rw [hloc, abs_zero]
      · rcases hT.finiteMass with ⟨μ, _, hctrl⟩
        have : IsEmpty X := not_nonempty_iff.mp hX
        have hμ0 : μ = 0 := by ext s _; simp [Set.eq_empty_of_isEmpty s]
        subst hμ0
        have h1 := hctrl (b ∘ Φ) (fun i => π i ∘ Φ)
          (by rcases hb with ⟨⟨Kb, hKb⟩, M, hM⟩; exact ⟨⟨Kb * KΦ, hKb.comp hΦ⟩, M, fun x => hM (Φ x)⟩)
          (fun i => LipschitzWith.of_dist_le_mul fun x => (not_nonempty_iff.mp hX).elim x)
        simpa [currentPushforward] using h1
    have hle := currentMass_le_of_controls (μ := (0 : Measure Y)) inferInstance hctrl0
    simp only [Measure.real, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at hle
    rw [hK0]; linarith
  · have hKpos : 0 < (KΦ : ℝ) := lt_of_le_of_ne KΦ.coe_nonneg (Ne.symm hK0)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨μ, hμ_fin, hctrl, hlt⟩ := exists_measure_controls_lt hT
      (div_pos hε (sq_pos_of_pos hKpos))
    let ν : Measure Y := ENNReal.ofReal ((KΦ : ℝ) ^ 2) • μ.map Φ
    have hfin_map : IsFiniteMeasure (μ.map Φ) := by
      refine ⟨?_⟩
      rw [Measure.map_apply hΦ.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
      exact hμ_fin.measure_univ_lt_top
    have hfin_ν : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_map.measure_univ_lt_top
    have hctrl_ν : CurrentControls (currentPushforward Φ T) ν := by
      intro b π hb hπ
      have hbΦ : BoundedLip (b ∘ Φ) := by
        rcases hb with ⟨⟨Kb, hKb⟩, M, hM⟩
        exact ⟨⟨Kb * KΦ, hKb.comp hΦ⟩, M, fun x => hM (Φ x)⟩
      have hπΦ_1 : ∀ i : Fin 2, LipschitzWith 1 (fun x => (KΦ : ℝ)⁻¹ * π i (Φ x)) := fun i =>
        LipschitzWith.of_dist_le_mul fun x y => by
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hKpos.le),
            NNReal.coe_one, one_mul]
          have h1 : |π i (Φ x) - π i (Φ y)| ≤ (KΦ : ℝ) * dist x y := by
            have := ((hπ i).comp hΦ).dist_le_mul x y
            simpa [Real.dist_eq] using this
          calc (KΦ : ℝ)⁻¹ * |π i (Φ x) - π i (Φ y)|
              ≤ (KΦ : ℝ)⁻¹ * ((KΦ : ℝ) * dist x y) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hKpos.le)
            _ = dist x y := by field_simp [hKpos.ne']
      let π₀ : Fin 2 → X → ℝ := fun i => π i ∘ Φ
      let π₁ : Fin 2 → X → ℝ := Function.update π₀ 0 (fun x => (KΦ : ℝ)⁻¹ * π₀ 0 x)
      let π₂ : Fin 2 → X → ℝ := Function.update π₁ 1 (fun x => (KΦ : ℝ)⁻¹ * π₁ 1 x)
      have hadm0 : AdmissibleTuple (b ∘ Φ) π₀ :=
        ⟨hbΦ, fun i => ⟨1 * KΦ, (hπ i).comp hΦ⟩⟩
      have hadm1 : AdmissibleTuple (b ∘ Φ) π₁ := by
        refine ⟨hbΦ, fun i => ?_⟩
        fin_cases i
        · exact ⟨1, by simpa [π₁, π₀] using hπΦ_1 0⟩
        · exact ⟨1 * KΦ, by simpa [π₁, π₀] using (hπ 1).comp hΦ⟩
      have h1 : T (b ∘ Φ) π₁ = (KΦ : ℝ)⁻¹ * T (b ∘ Φ) π₀ := by
        have heq : π₁ = Function.update π₀ 0 (fun x => (KΦ : ℝ)⁻¹ * π₀ 0 x + 0 * (fun _ => (0 : ℝ)) x) := by
          ext i x; fin_cases i <;> simp [π₁]
        rw [heq, hT.linearCoord (b ∘ Φ) π₀ 0 (fun _ => 0) (KΦ : ℝ)⁻¹ 0 hadm0 ⟨0, LipschitzWith.const' 0⟩,
          zero_mul, add_zero]
      have h2 : T (b ∘ Φ) π₂ = (KΦ : ℝ)⁻¹ * T (b ∘ Φ) π₁ := by
        have heq : π₂ = Function.update π₁ 1 (fun x => (KΦ : ℝ)⁻¹ * π₁ 1 x + 0 * (fun _ => (0 : ℝ)) x) := by
          ext i x; fin_cases i <;> simp [π₂]
        rw [heq, hT.linearCoord (b ∘ Φ) π₁ 1 (fun _ => 0) (KΦ : ℝ)⁻¹ 0 hadm1 ⟨0, LipschitzWith.const' 0⟩,
          zero_mul, add_zero]
      have hπ₂_eq : π₂ = fun i x => (KΦ : ℝ)⁻¹ * π i (Φ x) := by
        ext i x; fin_cases i <;> simp [π₂, π₁, π₀]
      have hT_eq : T (b ∘ Φ) π₀ = (KΦ : ℝ) ^ 2 * T (b ∘ Φ) π₂ := by
        rw [h2, h1]; field_simp [hKpos.ne']
      have hbd := hctrl (b ∘ Φ) π₂ hbΦ (by rw [hπ₂_eq]; exact hπΦ_1)
      have hcont_b : Continuous (fun y => |b y|) := by rcases hb.1 with ⟨Kb, hKb⟩; exact hKb.continuous.abs
      have hint_ν : ∫ y, |b y| ∂ν = (KΦ : ℝ) ^ 2 * ∫ x, |b (Φ x)| ∂μ := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
          integral_map hΦ.continuous.measurable.aemeasurable hcont_b.aestronglyMeasurable]
      rw [hint_ν]
      change |T (b ∘ Φ) π₀| ≤ _
      rw [hT_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
    have hle := currentMass_le_of_controls hfin_ν hctrl_ν
    have hν_real : ν.real Set.univ = (KΦ : ℝ) ^ 2 * μ.real Set.univ := by
      simp only [ν, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sq_nonneg _),
        Measure.map_apply hΦ.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [hν_real] at hle
    have hmul : (KΦ : ℝ) ^ 2 * μ.real Set.univ < (KΦ : ℝ) ^ 2 * (currentMass T + ε / (KΦ : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hKpos)
    have hrhs : (KΦ : ℝ) ^ 2 * (currentMass T + ε / (KΦ : ℝ) ^ 2) = (KΦ : ℝ) ^ 2 * currentMass T + ε := by
      field_simp [hKpos.ne']
    linarith
/-- Filling density in the Reshetnyak double `X̂` is invariant under the reflection `D.refl`. -/
theorem fillingDensity_refl_eq {X : Type} [MetricSpace X] [ProperSpace X]
    {F : EuclideanSpace ℝ (Fin 2) → X} (D : FlatDoubleData F) :
    letI := D.instMetric
    letI : MeasurableSpace D.Xhat := borel D.Xhat
    haveI : BorelSpace D.Xhat := ⟨rfl⟩
    ∀ (p : D.Xhat) {r : ℝ}, 0 < r → ∀ (T : MetricFunctional D.Xhat 2),
      fillingDensity (D.refl p) r (currentPushforward D.refl T) = fillingDensity p r T := by
  let _ := D.instMetric
  let _ : MeasurableSpace D.Xhat := borel D.Xhat
  have _ : BorelSpace D.Xhat := ⟨rfl⟩
  have hsurj : Function.Surjective D.refl := fun y => by
    have hy : y ∈ Set.range D.inclPos ∪ Set.range D.inclNeg := by rw [D.cover]; trivial
    rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨D.inclNeg x, D.refl_neg x⟩
    · exact ⟨D.inclPos x, D.refl_pos x⟩
  intro p r hr T
  exact fillingDensity_pushforward_isometry_eq D.refl_isom hsurj p hr T
lemma isMetricCurrent_sub {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {T₁ T₂ : MetricFunctional X k}
    (h₁ : IsMetricCurrent T₁) (h₂ : IsMetricCurrent T₂) :
    IsMetricCurrent (currentSub T₁ T₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b π hnot
    simp [currentSub, h₁.offDomain b π hnot, h₂.offDomain b π hnot]
  · intro b₁ b₂ π a c hb₁ hb₂ hπ
    simp only [currentSub, h₁.linearFirst b₁ b₂ π a c hb₁ hb₂ hπ,
      h₂.linearFirst b₁ b₂ π a c hb₁ hb₂ hπ]
    ring
  · intro b π i f a c hadm hf
    simp only [currentSub, h₁.linearCoord b π i f a c hadm hf,
      h₂.linearCoord b π i f a c hadm hf]
    ring
  · intro b π πs hb hlip hlim
    exact (h₁.sequentialContinuity b π πs hb hlip hlim).sub
      (h₂.sequentialContinuity b π πs hb hlip hlim)
  · intro b π hadm hloc
    simp [currentSub, h₁.locality b π hadm hloc, h₂.locality b π hadm hloc]
  · rcases h₁.finiteMass with ⟨μ₁, hfin₁, hctrl₁⟩
    rcases h₂.finiteMass with ⟨μ₂, hfin₂, hctrl₂⟩
    refine ⟨μ₁ + μ₂, inferInstance, fun b π hb hπ => ?_⟩
    have hcont : Continuous (fun x => |b x|) := by
      rcases hb.1 with ⟨K, hK⟩; exact hK.continuous.abs
    have hbdd : ∃ M, ∀ x, ‖|b x|‖ ≤ M := by
      rcases hb.2 with ⟨M, hM⟩; exact ⟨M, fun x => by simpa [Real.norm_eq_abs, abs_abs] using hM x⟩
    have hint1 : Integrable (fun x => |b x|) μ₁ :=
      Integrable.of_bound hcont.aestronglyMeasurable hbdd.choose (Eventually.of_forall hbdd.choose_spec)
    have hint2 : Integrable (fun x => |b x|) μ₂ :=
      Integrable.of_bound hcont.aestronglyMeasurable hbdd.choose (Eventually.of_forall hbdd.choose_spec)
    rw [integral_add_measure hint1 hint2]
    exact (abs_sub _ _).trans (add_le_add (hctrl₁ b π hb hπ) (hctrl₂ b π hb hπ))
lemma currentMass_sub_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {T₁ T₂ : MetricFunctional X k}
    (h₁ : IsMetricCurrent T₁) (h₂ : IsMetricCurrent T₂) :
    currentMass (currentSub T₁ T₂) ≤ currentMass T₁ + currentMass T₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨μ₁, hfin₁, hctrl₁, hlt₁⟩ := exists_measure_controls_lt h₁ (half_pos hε)
  obtain ⟨μ₂, hfin₂, hctrl₂, hlt₂⟩ := exists_measure_controls_lt h₂ (half_pos hε)
  have hctrl : CurrentControls (currentSub T₁ T₂) (μ₁ + μ₂) := fun b π hb hπ => by
    have hcont : Continuous (fun x => |b x|) := by
      rcases hb.1 with ⟨K, hK⟩; exact hK.continuous.abs
    rcases hb.2 with ⟨M, hM⟩
    have hint1 : Integrable (fun x => |b x|) μ₁ :=
      Integrable.of_bound hcont.aestronglyMeasurable M (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs, abs_abs] using hM x)
    have hint2 : Integrable (fun x => |b x|) μ₂ :=
      Integrable.of_bound hcont.aestronglyMeasurable M (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs, abs_abs] using hM x)
    rw [integral_add_measure hint1 hint2]
    exact (abs_sub _ _).trans (add_le_add (hctrl₁ b π hb hπ) (hctrl₂ b π hb hπ))
  have hle := currentMass_le_of_controls (μ := μ₁ + μ₂) inferInstance hctrl
  have hadd : (μ₁ + μ₂).real Set.univ = μ₁.real Set.univ + μ₂.real Set.univ := by
    simp [Measure.real, ENNReal.toReal_add (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)]
  rw [hadd] at hle
  linarith
lemma compactlySupported_sub {X : Type*} [MetricSpace X] {k : ℕ}
    {T₁ T₂ : MetricFunctional X k}
    (h₁ : CompactlySupportedCurrent T₁) (h₂ : CompactlySupportedCurrent T₂) :
    CompactlySupportedCurrent (currentSub T₁ T₂) := by
  rcases h₁ with ⟨K₁, hK₁, h0₁⟩
  rcases h₂ with ⟨K₂, hK₂, h0₂⟩
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun b π hadm hb0 => ?_⟩
  simp [currentSub, h0₁ b π hadm (fun x hx => hb0 x (Or.inl hx)),
    h0₂ b π hadm (fun x hx => hb0 x (Or.inr hx))]
lemma currentBoundarySucc_sub {X : Type*} [MetricSpace X] {k : ℕ}
    (V₁ V₂ : MetricFunctional X (k + 1)) :
    currentBoundarySucc (currentSub V₁ V₂) =
      currentSub (currentBoundarySucc V₁) (currentBoundarySucc V₂) := by
  classical
  ext b π
  by_cases hadm : AdmissibleTuple b π
  · simp [currentBoundarySucc, currentSub, hadm]
  · simp [currentBoundarySucc, currentSub, hadm]
/-! #### Section 4b: Rademacher's Theorem, Change of Variables, and `fillingDensity_sub_triangle` -/
/-- McShane extension of a `K`-Lipschitz real-valued function from a subset `s ⊆ α` to all of `α`. -/
lemma mcshane_extend {α : Type*} [PseudoMetricSpace α] {s : Set α} {f : α → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K f s) :
    ∃ g : α → ℝ, LipschitzWith K g ∧ ∀ x ∈ s, g x = f x := by
  by_cases hs : s.Nonempty
  · have : Nonempty s := hs.to_subtype
    let g : α → ℝ := fun x => ⨅ a : s, (f a.1 + (K : ℝ) * dist x a.1)
    have hbdd : ∀ x : α, BddBelow (Set.range fun a : s => f a.1 + (K : ℝ) * dist x a.1) := by
      intro x
      rcases hs with ⟨a₀, ha₀⟩
      refine ⟨f a₀ - (K : ℝ) * dist x a₀, ?_⟩
      rintro _ ⟨a, rfl⟩
      have hlip : |f a₀ - f a.1| ≤ (K : ℝ) * dist a₀ a.1 := by
        simpa [Real.dist_eq] using hf.dist_le_mul a₀ ha₀ a.1 a.2
      have htri : dist a₀ a.1 ≤ dist x a₀ + dist x a.1 := by
        rw [dist_comm x a₀]; exact dist_triangle a₀ x a.1
      have h1 : f a₀ - f a.1 ≤ (K : ℝ) * dist a₀ a.1 := (abs_le.mp hlip).2
      have h2 : (K : ℝ) * dist a₀ a.1 ≤ (K : ℝ) * (dist x a₀ + dist x a.1) :=
        mul_le_mul_of_nonneg_left htri K.coe_nonneg
      linarith
    refine ⟨g, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => ?_⟩
    · have hxy : ∀ u v : α, g u - g v ≤ (K : ℝ) * dist u v := by
        intro u v
        have hle : g u ≤ g v + (K : ℝ) * dist u v := by
          have : g u - (K : ℝ) * dist u v ≤ g v := by
            refine le_ciInf fun a => ?_
            have h1 : g u ≤ f a.1 + (K : ℝ) * dist u a.1 := ciInf_le (hbdd u) a
            have h2 : dist u a.1 ≤ dist u v + dist v a.1 := dist_triangle u v a.1
            have h3 : (K : ℝ) * dist u a.1 ≤ (K : ℝ) * (dist u v + dist v a.1) :=
              mul_le_mul_of_nonneg_left h2 K.coe_nonneg
            linarith
          linarith
        linarith
      rw [Real.dist_eq, abs_le]
      have h1 := hxy y x
      rw [dist_comm y x] at h1
      exact ⟨by linarith, hxy x y⟩
    · apply le_antisymm
      · have h1 := ciInf_le (hbdd x) ⟨x, hx⟩
        simpa [dist_self] using h1
      · refine le_ciInf fun a => ?_
        have hlip : |f x - f a.1| ≤ (K : ℝ) * dist x a.1 := by
          simpa [Real.dist_eq] using hf.dist_le_mul x hx a.1 a.2
        linarith [(abs_le.mp hlip).2]
  · rw [Set.not_nonempty_iff_eq_empty] at hs
    subst hs
    exact ⟨fun _ => 0, LipschitzWith.const' 0, fun _ h => False.elim h⟩
/-- Coordinatewise McShane extension of a Lipschitz map into `EuclideanSpace ℝ (Fin k)`. -/
lemma mcshane_extend_eucl {α : Type*} [PseudoMetricSpace α] {k : ℕ}
    {s : Set α} {f : α → EuclideanSpace ℝ (Fin k)} {K : NNReal}
    (hf : LipschitzOnWith K f s) :
    ∃ (K' : NNReal) (g : α → EuclideanSpace ℝ (Fin k)),
      LipschitzWith K' g ∧ ∀ x ∈ s, g x = f x := by
  have hcoord : ∀ i : Fin k, LipschitzOnWith K (fun x => f x i) s := fun i => by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 : dist (f x i) (f y i) ≤ dist (f x) (f y) := by
      rw [PiLp.dist_eq_of_L2]
      have hle : dist (f x i) (f y i) ^ 2 ≤ ∑ j : Fin k, dist (f x j) (f y j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin k => dist (f x j) (f y j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq : dist (f x i) (f y i) ≤ Real.sqrt (∑ j : Fin k, dist (f x j) (f y j) ^ 2) := by
        rw [← Real.sqrt_sq dist_nonneg]; exact Real.sqrt_le_sqrt hle
      simpa [Real.sqrt_eq_rpow] using hsq
    exact h1.trans (hf.dist_le_mul x hx y hy)
  choose g hg_lip hg_eq using fun i => mcshane_extend (hcoord i)
  let G : α → EuclideanSpace ℝ (Fin k) := fun x => (WithLp.equiv 2 (Fin k → ℝ)).symm (fun i => g i x)
  refine ⟨⟨Real.sqrt k, Real.sqrt_nonneg k⟩ * K, G, LipschitzWith.of_dist_le_mul fun x y => ?_,
    fun x hx => ?_⟩
  · rw [PiLp.dist_eq_of_L2]
    have hsum : ∑ i : Fin k, dist (G x i) (G y i) ^ 2 ≤ (k : ℝ) * ((K : ℝ) * dist x y) ^ 2 := by
      calc ∑ i : Fin k, dist (G x i) (G y i) ^ 2
          ≤ ∑ _i : Fin k, ((K : ℝ) * dist x y) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact pow_le_pow_left₀ dist_nonneg ((hg_lip i).dist_le_mul x y) 2
        _ = (k : ℝ) * ((K : ℝ) * dist x y) ^ 2 := by simp
    have hsqrt := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (mul_nonneg K.coe_nonneg dist_nonneg)] at hsqrt
    have hcoe : ((⟨Real.sqrt k, Real.sqrt_nonneg k⟩ * K : NNReal) : ℝ) = Real.sqrt k * (K : ℝ) := rfl
    change Real.sqrt (∑ i : Fin k, dist (G x i) (G y i) ^ 2) ≤
      ((⟨Real.sqrt k, Real.sqrt_nonneg k⟩ * K : NNReal) : ℝ) * dist x y
    rw [hcoe]
    linarith
  · ext i
    exact hg_eq i x hx
/-- A bilipschitz map `param : domain → X` into a complete metric space `X` extends to a closed
embedding `closure domain → X`, so images of Borel subsets of `domain` are Borel in `X`. -/
lemma bilipschitz_closed_extension {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    {domain : Set (EuclideanSpace ℝ (Fin k))} {param : domain → X}
    {L U : NNReal} (hL : LipschitzWith L param) (hU : AntilipschitzWith U param) :
    ∃ ext : closure domain → X,
      LipschitzWith L ext ∧ AntilipschitzWith U ext ∧
      (∀ z : domain, ext ⟨z.1, subset_closure z.2⟩ = param z) ∧
      MeasurableEmbedding ext ∧
      (∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A → A ⊆ domain →
        MeasurableSet (param '' {z : domain | z.1 ∈ A})) := by
  have hex_seq : ∀ x : closure domain, ∃ u : ℕ → domain,
      Tendsto (fun n => (u n).1) atTop (nhds x.1) := fun x => by
    obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp x.2
    exact ⟨fun n => ⟨v n, hv_mem n⟩, hv_lim⟩
  choose seq hseq using hex_seq
  have hcauchy : ∀ x : closure domain, ∃ y : X,
      Tendsto (fun n => param (seq x n)) atTop (nhds y) := fun x => by
    have hc : CauchySeq (fun n => seq x n) :=
      Metric.cauchySeq_iff.mpr fun ε hε =>
        Metric.cauchySeq_iff.mp (hseq x).cauchySeq ε hε
    exact cauchySeq_tendsto_of_complete (hL.uniformContinuous.comp_cauchySeq hc)
  choose ext hext using hcauchy
  have hL_ext : LipschitzWith L ext := LipschitzWith.of_dist_le_mul fun x y => by
    have h1 := (hext x).dist (hext y)
    have h2 := ((hseq x).dist (hseq y)).const_mul (L : ℝ)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => hL.dist_le_mul _ _)
  have hU_ext : AntilipschitzWith U ext := AntilipschitzWith.of_le_mul_dist fun x y => by
    have h1 := (hseq x).dist (hseq y)
    have h2 := ((hext x).dist (hext y)).const_mul (U : ℝ)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => hU.le_mul_dist _ _)
  have heq : ∀ z : domain, ext ⟨z.1, subset_closure z.2⟩ = param z := fun z => by
    have hlim : Tendsto (fun n => param (seq ⟨z.1, subset_closure z.2⟩ n)) atTop (nhds (param z)) :=
      hL.continuous.continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr (hseq ⟨z.1, subset_closure z.2⟩))
    exact tendsto_nhds_unique (hext ⟨z.1, subset_closure z.2⟩) hlim
  have _ : CompleteSpace (closure domain) := isClosed_closure.completeSpace_coe
  have hcl_emb : Topology.IsClosedEmbedding ext :=
    hU_ext.isClosedEmbedding hL_ext.uniformContinuous
  have hmeas_emb : MeasurableEmbedding ext := hcl_emb.measurableEmbedding
  refine ⟨ext, hL_ext, hU_ext, heq, hmeas_emb, fun A hA hAsub => ?_⟩
  have hA_sub : MeasurableSet ({z : closure domain | z.1 ∈ A}) :=
    hA.preimage continuous_subtype_val.measurable
  have hEq : param '' {z : domain | z.1 ∈ A} = ext '' {z : closure domain | z.1 ∈ A} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hzA, rfl⟩
      exact ⟨⟨z.1, subset_closure z.2⟩, hzA, heq z⟩
    · rintro ⟨z, hzA, rfl⟩
      exact ⟨⟨z.1, hAsub hzA⟩, hzA, (heq ⟨z.1, hAsub hzA⟩).symm⟩
  rw [hEq]
  exact hmeas_emb.measurableSet_image.mpr hA_sub
/-- At `volume`-almost every point `z` of a measurable set `s ⊆ ℝ^k`, `s` has `UniqueDiffWithinAt`. -/
lemma ae_uniqueDiffWithinAt {k : ℕ} {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs : MeasurableSet s) :
    ∀ᵐ z ∂(volume.restrict s), UniqueDiffWithinAt ℝ s z := by
  by_cases hk : k = 0
  · subst hk
    rw [ae_restrict_iff' hs]
    refine Eventually.of_forall fun z hzs => ⟨?_, subset_closure hzs⟩
    have htop : (Submodule.span ℝ (tangentConeAt ℝ s z) : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by
      ext v
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0; simp
    rw [htop]; exact dense_univ
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hdens := Besicovitch.ae_tendsto_measure_inter_div (μ := (volume : Measure (EuclideanSpace ℝ (Fin k)))) s
  rw [ae_restrict_iff' hs] at hdens ⊢
  filter_upwards [hdens] with z hz hzs
  have hdens_z : Tendsto (fun r => volume (s ∩ Metric.closedBall z r) / volume (Metric.closedBall z r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := hz hzs
  have htan : ∀ v : EuclideanSpace ℝ (Fin k), v ∈ tangentConeAt ℝ s z := by
    intro v
    rw [tangentConeAt]
    have hex_y : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((n : ℝ) + 1) ∧
        ∃ y ∈ s, dist y (z + t • v) < (1 / ((n : ℝ) + 1)) * t := by
      intro n
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ_pos : 0 < δ := by positivity
      let R : ℝ := ‖v‖ + δ
      have hR_pos : 0 < R := by positivity
      have hratio_pos : (0 : ENNReal) < ENNReal.ofReal ((δ / R) ^ k) := by
        rw [ENNReal.ofReal_pos]; positivity
      have h1_sub : 1 - ENNReal.ofReal ((δ / R) ^ k) < 1 := by
        refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hratio_pos.ne'
      have hev := (hdens_z.eventually (lt_mem_nhds h1_sub))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨r₀, hr₀_pos, hr₀⟩
      let t : ℝ := min (r₀ / (2 * R)) (1 / (2 * ((n : ℝ) + 1)))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have ht_lt : t < 1 / ((n : ℝ) + 1) := by
        have h1 : t ≤ 1 / (2 * ((n : ℝ) + 1)) := min_le_right _ _
        have h2 : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
          have hk' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_lt_div_iff₀ (by positivity) hk']; linarith
        exact h1.trans_lt h2
      have hRt_lt : R * t < r₀ := by
        have h1 : t ≤ r₀ / (2 * R) := min_le_left _ _
        have h2 : R * t ≤ R * (r₀ / (2 * R)) := mul_le_mul_of_nonneg_left h1 hR_pos.le
        have h3 : R * (r₀ / (2 * R)) = r₀ / 2 := by field_simp [hR_pos.ne']
        linarith
      have hdens_t : 1 - ENNReal.ofReal ((δ / R) ^ k) <
          volume (s ∩ Metric.closedBall z (R * t)) / volume (Metric.closedBall z (R * t)) :=
        hr₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hR_pos ht_pos)]; exact hRt_lt)
          (mul_pos hR_pos ht_pos)
      have hsub : Metric.ball (z + t • v) (δ * t) ⊆ Metric.closedBall z (R * t) := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : w - z = (w - (z + t • v)) + t • v := by abel
        rw [h1]
        calc ‖(w - (z + t • v)) + t • v‖
            ≤ ‖w - (z + t • v)‖ + ‖t • v‖ := norm_add_le _ _
          _ ≤ δ * t + t * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; linarith
          _ = R * t := by dsimp [R]; ring
      have hvol_ball_gt :
          volume (Metric.ball (z + t • v) (δ * t)) =
            ENNReal.ofReal ((δ / R) ^ k) * volume (Metric.closedBall z (R * t)) := by
        rw [Measure.addHaar_ball_of_pos volume (z + t • v) (mul_pos hδ_pos ht_pos),
            Measure.addHaar_closedBall_eq_addHaar_ball,
            Measure.addHaar_ball_of_pos volume z (mul_pos hR_pos ht_pos)]
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
        rw [hdim, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [div_pow, mul_pow, mul_pow]
        field_simp [hR_pos.ne']
      have hne : (s ∩ Metric.ball (z + t • v) (δ * t)).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint (s ∩ Metric.closedBall z (R * t)) (Metric.ball (z + t • v) (δ * t)) :=
          Set.disjoint_left.mpr fun w hw1 hw2 => by
            have : w ∈ s ∩ Metric.ball (z + t • v) (δ * t) := ⟨hw1.1, hw2⟩
            rw [hemp] at this; exact this
        have hunion_sub : (s ∩ Metric.closedBall z (R * t)) ∪ Metric.ball (z + t • v) (δ * t) ⊆
            Metric.closedBall z (R * t) :=
          Set.union_subset Set.inter_subset_right hsub
        have hmeas_sum : volume (s ∩ Metric.closedBall z (R * t)) +
            volume (Metric.ball (z + t • v) (δ * t)) ≤ volume (Metric.closedBall z (R * t)) := by
          rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
          exact measure_mono hunion_sub
        have hvol_pos : 0 < volume (Metric.closedBall z (R * t)) :=
          lt_of_lt_of_le (Metric.measure_ball_pos volume z (mul_pos hR_pos ht_pos))
            (measure_mono Metric.ball_subset_closedBall)
        have hvol_ne_top : volume (Metric.closedBall z (R * t)) ≠ ⊤ :=
          measure_closedBall_lt_top.ne
        have hdiv_le : volume (s ∩ Metric.closedBall z (R * t)) / volume (Metric.closedBall z (R * t)) +
            ENNReal.ofReal ((δ / R) ^ k) ≤ 1 := by
          rw [hvol_ball_gt] at hmeas_sum
          have h1 := ENNReal.div_le_div_right hmeas_sum (volume (Metric.closedBall z (R * t)))
          rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hvol_pos.ne' hvol_ne_top,
              ENNReal.div_self hvol_pos.ne' hvol_ne_top] at h1
          exact h1
        have hle_sub : volume (s ∩ Metric.closedBall z (R * t)) / volume (Metric.closedBall z (R * t)) ≤
            1 - ENNReal.ofReal ((δ / R) ^ k) :=
          ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hdiv_le
        exact not_lt_of_ge hle_sub hdens_t
      rcases hne with ⟨y, hys, hyb⟩
      exact ⟨t, ht_pos, ht_lt, y, hys, Metric.mem_ball.mp hyb⟩
    choose t ht_pos ht_lt y hy_mem hy_dist using hex_y
    have hd_lim : Tendsto (fun n => y n - z) atTop (nhdsWithin 0 ((fun x => z + x) ⁻¹' s)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => by simpa using hy_mem n⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((‖v‖ + 1) / ε)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : ‖y n - z‖ ≤ (‖v‖ + 1 / ((n : ℝ) + 1)) * t n := by
        have htri : y n - z = (y n - (z + t n • v)) + t n • v := by abel
        rw [htri]
        calc ‖(y n - (z + t n • v)) + t n • v‖
            ≤ ‖y n - (z + t n • v)‖ + ‖t n • v‖ := norm_add_le _ _
          _ ≤ (1 / ((n : ℝ) + 1)) * t n + t n * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le]
              linarith [show ‖y n - (z + t n • v)‖ < (1 / ((n : ℝ) + 1)) * t n by
                simpa [dist_eq_norm] using hy_dist n]
          _ = (‖v‖ + 1 / ((n : ℝ) + 1)) * t n := by ring
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h3 : (‖v‖ + 1) / ((n : ℝ) + 1) < ε := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hgt : (‖v‖ + 1) / ε < (n : ℝ) + 1 := by linarith
        have hmul := (div_lt_iff₀ hε).mp hgt
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
      simp only [dist_zero_right]
      calc ‖y n - z‖ ≤ (‖v‖ + 1 / ((n : ℝ) + 1)) * t n := h1
        _ ≤ (‖v‖ + 1) * t n := mul_le_mul_of_nonneg_right (by linarith) (ht_pos n).le
        _ < (‖v‖ + 1) * (1 / ((n : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left (ht_lt n) (by positivity)
        _ = (‖v‖ + 1) / ((n : ℝ) + 1) := by ring
        _ < ε := h3
    have hsmul_lim : Tendsto (fun n => (t n)⁻¹ • (y n - z)) atTop (nhds v) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : (t n)⁻¹ • (y n - z) - v = (t n)⁻¹ • (y n - (z + t n • v)) := by
        conv_rhs => rw [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos n).ne', one_smul]
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
      have h2 : ‖y n - (z + t n • v)‖ < (1 / ((n : ℝ) + 1)) * t n := by
        simpa [dist_eq_norm] using hy_dist n
      calc (t n)⁻¹ * ‖y n - (z + t n • v)‖
          < (t n)⁻¹ * ((1 / ((n : ℝ) + 1)) * t n) := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (ht_pos n))
        _ = 1 / ((n : ℝ) + 1) := by field_simp [(ht_pos n).ne']
        _ < ε := by
            have hgt : 1 / ε < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
            have hmul := (div_lt_iff₀ hε).mp hgt
            exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
    have hle_smul : Filter.map (fun n => (t n)⁻¹ • (y n - z)) atTop ≤
        (⊤ : Filter ℝ) • nhdsWithin 0 ((fun x => z + x) ⁻¹' s) := by
      intro U hU
      rw [Filter.mem_smul] at hU
      rcases hU with ⟨A, hA, B, hB, hAB⟩
      rw [Filter.mem_top] at hA
      subst hA
      have hev : ∀ᶠ n in atTop, y n - z ∈ B := hd_lim hB
      rw [Filter.mem_map]
      filter_upwards [hev] with n hn
      exact hAB (Set.smul_mem_smul (Set.mem_univ ((t n)⁻¹)) hn)
    have hle_inf : Filter.map (fun n => (t n)⁻¹ • (y n - z)) atTop ≤
        nhds v ⊓ ((⊤ : Filter ℝ) • nhdsWithin 0 ((fun x => z + x) ⁻¹' s)) :=
      le_inf hsmul_lim hle_smul
    exact Filter.neBot_of_le hle_inf
  refine ⟨?_, subset_closure hzs⟩
  have htop : (Submodule.span ℝ (tangentConeAt ℝ s z) : Set (EuclideanSpace ℝ (Fin k))) = Set.univ := by
    ext v; simp [Submodule.subset_span (htan v)]
  rw [htop]
  exact dense_univ
/-- 1D Rademacher: every Lipschitz function `g : ℝ → ℝ` is differentiable Lebesgue-almost everywhere. -/
lemma lip_real_ae_differentiableAt {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g) :
    ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ g t := by
  have hmono : Monotone (fun t : ℝ => g t + (K : ℝ) * t) := by
    intro a b hab
    have h1 : |g a - g b| ≤ (K : ℝ) * |a - b| := by
      simpa [Real.dist_eq] using hg.dist_le_mul a b
    have h2 : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [h2] at h1
    linarith [(abs_le.mp h1).2]
  filter_upwards [hmono.ae_differentiableAt] with t ht
  have hlin : DifferentiableAt ℝ (fun s : ℝ => (K : ℝ) * s) t :=
    (differentiableAt_id.const_mul (K : ℝ))
  have hsub := ht.sub hlin
  have heq : (fun s : ℝ => g s + (K : ℝ) * s) - (fun s : ℝ => (K : ℝ) * s) = g := by
    ext s; simp
  rwa [heq] at hsub
/-- For a continuous function `f : E → ℝ` and direction `v : E`, the set of points `x` where
`h ↦ f (x + h • v)` is differentiable at `0` is Borel measurable. -/
lemma measurableSet_differentiableAt_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : Continuous f) (v : E) :
    MeasurableSet {x : E | DifferentiableAt ℝ (fun h : ℝ => f (x + h • v)) 0} := by
  have hchar : ∀ x : E, DifferentiableAt ℝ (fun h : ℝ => f (x + h • v)) 0 ↔
      ∀ n : ℕ, ∃ m : ℕ, ∀ q₁ q₂ : ℚ, q₁ ≠ 0 → q₂ ≠ 0 →
        |(q₁ : ℝ)| < 1 / ((m : ℝ) + 1) → |(q₂ : ℝ)| < 1 / ((m : ℝ) + 1) →
        |(f (x + (q₁ : ℝ) • v) - f x) / (q₁ : ℝ) - (f (x + (q₂ : ℝ) • v) - f x) / (q₂ : ℝ)| ≤
          1 / ((n : ℝ) + 1) := by
    intro x
    let g : ℝ → ℝ := fun h => f (x + h • v)
    have hg_cont : Continuous g := hf.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hslope_cont : ∀ h ≠ 0, ContinuousAt (fun t : ℝ => (g t - g 0) / t) h := fun h hh =>
      ((hg_cont.continuousAt.sub continuousAt_const).div continuousAt_id hh)
    constructor
    · intro hdiff n
      rcases hdiff.hasDerivAt with hL
      have hL' := hasDerivAt_iff_tendsto_slope_zero.mp hL
      let L := deriv (fun h : ℝ => f (x + h • v)) 0
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have hev := Metric.tendsto_nhds.mp hL' (1 / (2 * ((n : ℝ) + 1))) hpos
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ_pos, hδ⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
      refine ⟨m, fun q₁ q₂ hq1 hq2 h1 h2 => ?_⟩
      have hm_lt : 1 / ((m : ℝ) + 1) < δ := by
        have hmul := (div_lt_iff₀ hδ_pos).mp hm
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
      have hq1' : (q₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq1
      have hq2' : (q₂ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq2
      have hd1 := hδ (by rw [Real.dist_eq, sub_zero]; exact h1.trans hm_lt) hq1'
      have hd2 := hδ (by rw [Real.dist_eq, sub_zero]; exact h2.trans hm_lt) hq2'
      simp only [smul_eq_mul, inv_mul_eq_div, Real.dist_eq, zero_add, zero_smul, add_zero] at hd1 hd2
      have htri := abs_sub_le ((f (x + (q₁ : ℝ) • v) - f x) / (q₁ : ℝ)) L ((f (x + (q₂ : ℝ) • v) - f x) / (q₂ : ℝ))
      have hsum : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']; ring
      have hswap : |L - (f (x + (q₂ : ℝ) • v) - f x) / (q₂ : ℝ)| =
          |(f (x + (q₂ : ℝ) • v) - f x) / (q₂ : ℝ) - L| := abs_sub_comm _ _
      linarith
    · intro hcauchy
      have hcauchy_real : ∀ ε > 0, ∃ δ > 0, ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 →
          |t₁| < δ → |t₂| < δ → |(g t₁ - g 0) / t₁ - (g t₂ - g 0) / t₂| ≤ ε := by
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have hn_lt : 1 / ((n : ℝ) + 1) < ε := by
          have hmul := (div_lt_iff₀ hε).mp hn
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
        obtain ⟨m, hm⟩ := hcauchy n
        refine ⟨1 / ((m : ℝ) + 1), by positivity, fun t₁ t₂ ht1 ht2 h1 h2 => ?_⟩
        have hex_rat : ∀ t : ℝ, t ≠ 0 → |t| < 1 / ((m : ℝ) + 1) →
            ∃ q : ℕ → ℚ, Tendsto (fun k => (q k : ℝ)) atTop (nhds t) ∧
              ∀ k, q k ≠ 0 ∧ |(q k : ℝ)| < 1 / ((m : ℝ) + 1) := by
          intro t ht htm
          let r_min := min (|t| / 2) (1 / ((m : ℝ) + 1) - |t|)
          have hr_pos : 0 < r_min := lt_min (by positivity) (by linarith)
          have hchoose : ∀ k : ℕ, ∃ q : ℚ, |(q : ℝ) - t| < min r_min (1 / ((k : ℝ) + 1)) := by
            intro k
            have hpos : 0 < min r_min (1 / ((k : ℝ) + 1)) := lt_min hr_pos (by positivity)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - min r_min (1 / ((k : ℝ) + 1)) <
              t + min r_min (1 / ((k : ℝ) + 1)) by linarith)
            exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
          choose q hq using hchoose
          refine ⟨q, Metric.tendsto_nhds.mpr fun τ hτ => ?_, fun k => ?_⟩
          · obtain ⟨K, hK⟩ := exists_nat_gt (1 / τ)
            filter_upwards [eventually_ge_atTop K] with k hk
            have h1' : |(q k : ℝ) - t| < 1 / ((k : ℝ) + 1) :=
              (hq k).trans_le (min_le_right _ _)
            have h2' : 1 / ((k : ℝ) + 1) < τ := by
              have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              have hmul := (div_lt_iff₀ hτ).mp (hK.trans_le hK_le)
              exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith)
            simpa [Real.dist_eq] using h1'.trans h2'
          · have hqr : |(q k : ℝ) - t| < r_min := (hq k).trans_le (min_le_left _ _)
            have hq_ne0 : q k ≠ 0 := by
              intro h0
              have : |t| < |t| / 2 := by
                have := hqr.trans_le (min_le_left _ _)
                simpa [h0] using this
              linarith [abs_pos.mpr ht]
            have hq_lt : |(q k : ℝ)| < 1 / ((m : ℝ) + 1) := by
              have h1' := hqr.trans_le (min_le_right _ _)
              have h2' : |(q k : ℝ)| - |t| ≤ |(q k : ℝ) - t| := abs_sub_abs_le_abs_sub _ _
              linarith
            exact ⟨hq_ne0, hq_lt⟩
        obtain ⟨q₁, hq1_lim, hq1_prop⟩ := hex_rat t₁ ht1 h1
        obtain ⟨q₂, hq2_lim, hq2_prop⟩ := hex_rat t₂ ht2 h2
        have hlim1 : Tendsto (fun k => (g (q₁ k : ℝ) - g 0) / (q₁ k : ℝ)) atTop
            (nhds ((g t₁ - g 0) / t₁)) := (hslope_cont t₁ ht1).tendsto.comp hq1_lim
        have hlim2 : Tendsto (fun k => (g (q₂ k : ℝ) - g 0) / (q₂ k : ℝ)) atTop
            (nhds ((g t₂ - g 0) / t₂)) := (hslope_cont t₂ ht2).tendsto.comp hq2_lim
        have hle_n : |(g t₁ - g 0) / t₁ - (g t₂ - g 0) / t₂| ≤ 1 / ((n : ℝ) + 1) := by
          refine le_of_tendsto ((hlim1.sub hlim2).abs) (Eventually.of_forall fun k => ?_)
          have := hm (q₁ k) (q₂ k) (hq1_prop k).1 (hq2_prop k).1 (hq1_prop k).2 (hq2_prop k).2
          simpa [g, zero_smul, add_zero] using this
        exact hle_n.trans hn_lt.le
      let seq : ℕ → ℝ := fun k => (g (1 / ((k : ℝ) + 1)) - g 0) / (1 / ((k : ℝ) + 1))
      have hseq_cauchy : CauchySeq seq := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := hcauchy_real (ε / 2) (half_pos hε)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        refine ⟨N, fun i hi j hj => ?_⟩
        have hi_lt : |1 / ((i : ℝ) + 1)| < δ := by
          rw [abs_of_pos (by positivity)]
          have : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
          have hmul := (div_lt_iff₀ hδ_pos).mp (hN.trans_le this)
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)).mpr (by linarith)
        have hj_lt : |1 / ((j : ℝ) + 1)| < δ := by
          rw [abs_of_pos (by positivity)]
          have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
          have hmul := (div_lt_iff₀ hδ_pos).mp (hN.trans_le this)
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr (by linarith)
        have hle := hδ _ _ (by positivity) (by positivity) hi_lt hj_lt
        rw [Real.dist_eq]
        exact hle.trans_lt (half_lt_self hε)
      obtain ⟨L, hL_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
      refine HasDerivAt.differentiableAt (f' := L) (hasDerivAt_iff_tendsto_slope_zero.mpr ?_)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hcauchy_real (ε / 2) (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hL_lim (ε / 2) (half_pos hε))
      let K := max N₁ N₂
      have hK_lt : |1 / ((K : ℝ) + 1)| < δ := by
        rw [abs_of_pos (by positivity)]
        have : (N₁ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
        have hmul := (div_lt_iff₀ hδ_pos).mp (hN₁.trans_le this)
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mpr (by linarith)
      have hKL : |seq K - L| < ε / 2 := by
        simpa [Real.dist_eq] using hN₂ K (le_max_right _ _)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ_pos, fun t ht ht0 => ?_⟩
      have ht' : |t| < δ := by simpa [Real.dist_eq] using ht
      have hle := hδ t (1 / ((K : ℝ) + 1)) ht0 (by positivity) ht' hK_lt
      simp only [smul_eq_mul, inv_mul_eq_div, Real.dist_eq, zero_add]
      have htri := abs_sub_le ((g t - g 0) / t) (seq K) L
      have hg_eq : (f (x + t • v) - f (x + (0 : ℝ) • v)) / t = (g t - g 0) / t := rfl
      change |(f (x + t • v) - f (x + (0 : ℝ) • v)) / t - L| < ε
      rw [hg_eq]
      have hseq_def : seq K = (g (1 / ((K : ℝ) + 1)) - g 0) / (1 / ((K : ℝ) + 1)) := rfl
      rw [← hseq_def] at hle
      linarith
  have hEq : {x : E | DifferentiableAt ℝ (fun h : ℝ => f (x + h • v)) 0} =
      ⋂ (n : ℕ), ⋃ (m : ℕ), ⋂ (q₁ : ℚ) (q₂ : ℚ)
        (_ : q₁ ≠ 0) (_ : q₂ ≠ 0) (_ : |(q₁ : ℝ)| < 1 / ((m : ℝ) + 1))
        (_ : |(q₂ : ℝ)| < 1 / ((m : ℝ) + 1)),
        {x : E | |(f (x + (q₁ : ℝ) • v) - f x) / (q₁ : ℝ) -
          (f (x + (q₂ : ℝ) • v) - f x) / (q₂ : ℝ)| ≤ 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    exact hchar x
  rw [hEq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  have hcont : Continuous (fun x : E =>
      |(f (x + (q₁ : ℝ) • v) - f x) / (q₁ : ℝ) - (f (x + (q₂ : ℝ) • v) - f x) / (q₂ : ℝ)|) :=
    ((((hf.comp (continuous_id.add continuous_const)).sub hf).div_const _).sub
      (((hf.comp (continuous_id.add continuous_const)).sub hf).div_const _)).abs
  exact (isClosed_le hcont continuous_const).measurableSet
/-- For a Lipschitz function `f : ℝ^k → ℝ` and any unit direction `v`, `t ↦ f (x + t • v)` is
differentiable at `0` for `volume`-almost every `x : ℝ^k`. -/
lemma lip_ae_directional_diff {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (v : EuclideanSpace ℝ (Fin k)) (hv : ‖v‖ = 1) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      DifferentiableAt ℝ (fun t : ℝ => f (x + t • v)) 0 := by
  have hk : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk'
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, norm_zero] at hv; norm_num at hv
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := Submodule.span ℝ ({v} : Set _)
  have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hex_b : ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))), b 0 = v := by
    let bperp : OrthonormalBasis (Fin m) ℝ Uᗮ := stdOrthonormalBasis ℝ Uᗮ |>.reindex
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_fin]
        have hdimU : Module.finrank ℝ U = 1 := by rw [finrank_span_singleton hv_ne]
        have htot := Submodule.finrank_add_finrank_orthogonal U
        rw [finrank_euclideanSpace_fin, hdimU] at htot
        omega))
    let orth_vec : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
      Fin.cons v (fun i => (bperp i).1)
    have horth : Orthonormal ℝ orth_vec := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [orth_vec, hv]
        · simp only [orth_vec, Fin.cons_zero, Fin.cons_succ]
          rw [ite_eq_right_iff.mpr (fun h => absurd h (Fin.succ_ne_zero j').symm)]
          have hmem := (Submodule.mem_orthogonal U (bperp j').1).mp (bperp j').2 v
            (Submodule.subset_span (Set.mem_singleton v))
          exact hmem
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [orth_vec, Fin.cons_zero, Fin.cons_succ]
          rw [ite_eq_right_iff.mpr (fun h => absurd h (Fin.succ_ne_zero i'))]
          have hmem := (Submodule.mem_orthogonal U (bperp i').1).mp (bperp i').2 v
            (Submodule.subset_span (Set.mem_singleton v))
          rwa [real_inner_comm] at hmem
        · simp only [orth_vec, Fin.cons_succ, Fin.succ_inj]
          exact (orthonormal_iff_ite.mp bperp.orthonormal) i' j'
    refine ⟨OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      have hspan : Submodule.span ℝ (Set.range orth_vec) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin]
      rw [hspan, eq_bot_iff]
      intro x hx
      have h0 : inner ℝ x x = 0 := (Submodule.mem_orthogonal ⊤ x).mp hx x trivial
      exact inner_self_eq_zero.mp h0), by simp [orth_vec]⟩
  obtain ⟨b, hb0⟩ := hex_b
  let toE : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
  have htoE_mp : MeasurePreserving toE volume volume :=
    PiLp.volume_preserving_toLp (Fin (m + 1))
  let Φ : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    toE.trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    b.repr.symm.measurePreserving.comp htoE_mp
  have hΦ_add : ∀ (x : Fin (m + 1) → ℝ) (t : ℝ),
      Φ (Function.update x 0 (x 0 + t)) = Φ x + t • v := by
    intro x t
    have hdiff : Function.update x 0 (x 0 + t) = x + Pi.single 0 t := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.succ_ne_zero]
    rw [hdiff]
    have hlin : toE (x + Pi.single 0 t) = toE x + t • EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [toE, EuclideanSpace.single]
      · simp [toE, EuclideanSpace.single, Fin.succ_ne_zero]
    change b.repr.symm (toE (x + Pi.single 0 t)) = b.repr.symm (toE x) + t • v
    rw [hlin, map_add, map_smul, ← hb0]
    congr 2
    apply b.repr.injective
    rw [b.repr.apply_symm_apply, b.repr_self]
  let ψ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hψ_mp : MeasurePreserving ψ (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hcomb_mp : MeasurePreserving (Φ ∘ ψ) (volume.prod volume) volume := hΦ_mp.comp hψ_mp
  let E : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x | DifferentiableAt ℝ (fun h : ℝ => f (x + h • v)) 0}
  have hE_meas : MeasurableSet E := measurableSet_differentiableAt_dir hf.continuous v
  have hnull : (volume.prod volume) ((Φ ∘ ψ) ⁻¹' Eᶜ) = 0 := by
    have hmeas_pre : MeasurableSet ((Φ ∘ ψ) ⁻¹' Eᶜ) :=
      hE_meas.compl.preimage (Φ.measurable.comp ψ.measurable)
    rw [Measure.prod_apply_symm hmeas_pre]
    have hzero_y : ∀ y : Fin m → ℝ,
        volume ((fun t : ℝ => (t, y)) ⁻¹' ((Φ ∘ ψ) ⁻¹' Eᶜ)) = 0 := fun y => by
      let g : ℝ → ℝ := fun t => f (Φ (ψ (t, y)))
      have hg_shift : ∀ t h : ℝ, g (t + h) = f (Φ (ψ (t, y)) + h • v) := by
        intro t h
        dsimp only [g]
        rw [← hΦ_add]
        congr 2
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [ψ]
        · simp [ψ, Fin.succ_ne_zero]
      have hg_lip : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun t₁ t₂ => by
        have h1 : g t₂ = f (Φ (ψ (t₁, y)) + (t₂ - t₁) • v) := by
          simpa [add_sub_cancel] using hg_shift t₁ (t₂ - t₁)
        have h2 : g t₁ = f (Φ (ψ (t₁, y))) := rfl
        rw [h1, h2]
        calc dist (f (Φ (ψ (t₁, y)))) (f (Φ (ψ (t₁, y)) + (t₂ - t₁) • v))
            ≤ (K : ℝ) * dist (Φ (ψ (t₁, y))) (Φ (ψ (t₁, y)) + (t₂ - t₁) • v) := hf.dist_le_mul _ _
          _ = (K : ℝ) * |t₁ - t₂| := by
              rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hv,
                mul_one, abs_sub_comm]
          _ = (K : ℝ) * dist t₁ t₂ := by rw [Real.dist_eq]
      have hae_g := lip_real_ae_differentiableAt hg_lip
      rw [ae_iff] at hae_g
      refine measure_mono_null (fun t ht => ?_) hae_g
      intro hdiff
      apply ht
      change DifferentiableAt ℝ (fun h : ℝ => f (Φ (ψ (t, y)) + h • v)) 0
      have hcomp : (fun h : ℝ => f (Φ (ψ (t, y)) + h • v)) = fun h => g (t + h) := by
        ext h; exact (hg_shift t h).symm
      rw [hcomp]
      have hdiff' : DifferentiableAt ℝ g (t + 0) := by simpa using hdiff
      exact hdiff'.comp (f := fun h : ℝ => t + h) 0 ((differentiableAt_const t).add differentiableAt_id)
    simp_rw [hzero_y]
    exact lintegral_zero
  have hvol_Ec : volume Eᶜ = 0 := by
    rw [← hcomb_mp.measure_preimage hE_meas.compl.nullMeasurableSet]
    exact hnull
  exact ae_iff.mpr hvol_Ec
/-- Weak-derivative linearity for Lipschitz `f : ℝ^k → ℝ`: for any unit `v`, the directional
derivative `D_v f(x)` equals `∑ j, v j * D_{e_j} f(x)` for `volume`-a.e. `x`. -/
private lemma lip_directional_deriv_eq_linear {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (v : EuclideanSpace ℝ (Fin k)) (hv : ‖v‖ = 1) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      deriv (fun t : ℝ => f (x + t • v)) 0 =
        ∑ j : Fin k, v j * deriv (fun t : ℝ => f (x + t • EuclideanSpace.single j (1 : ℝ))) 0 := by
  let D : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ :=
    fun w x => deriv (fun t : ℝ => f (x + t • w)) 0
  have hD_bound : ∀ w x, |D w x| ≤ (K : ℝ) * ‖w‖ := by
    intro w x
    by_cases hdiff : DifferentiableAt ℝ (fun t : ℝ => f (x + t • w)) 0
    · have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).norm
      have hle : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • (f (x + (0 + t) • w) - f (x + (0 : ℝ) • w))‖ ≤ (K : ℝ) * ‖w‖ := by
        intro t ht
        rw [zero_add, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
        have hlip : |f (x + t • w) - f x| ≤ (K : ℝ) * (|t| * ‖w‖) := by
          have := hf.dist_le_mul (x + t • w) x
          simpa [Real.dist_eq, dist_eq_norm, norm_smul] using this
        calc |t|⁻¹ * |f (x + t • w) - f x|
            ≤ |t|⁻¹ * ((K : ℝ) * (|t| * ‖w‖)) := mul_le_mul_of_nonneg_left hlip (by positivity)
          _ = (K : ℝ) * ‖w‖ := by field_simp [abs_ne_zero.mpr ht]
      have hres := le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hle t ht)
      simpa [D, Real.norm_eq_abs] using hres
    · rw [show D w x = 0 from deriv_zero_of_not_differentiableAt hdiff, abs_zero]
      exact mul_nonneg K.coe_nonneg (norm_nonneg w)
  have hD_meas : ∀ w, ‖w‖ = 1 → AEStronglyMeasurable (D w) volume := by
    intro w hw
    have hae := lip_ae_directional_diff hf w hw
    have hlim : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ =>
        (f (x + (1 / ((n : ℝ) + 1)) • w) - f x) / (1 / ((n : ℝ) + 1))) atTop (nhds (D w x)) := by
      filter_upwards [hae] with x hx
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hx.hasDerivAt
      have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhdsWithin 0 ({0}ᶜ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n => ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))⟩
      have hcomp := h1.comp hseq
      refine hcomp.congr fun n => ?_
      simp [smul_eq_mul, inv_mul_eq_div]
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hlim
    exact (((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).div_const _).aestronglyMeasurable
  have hibp : ∀ (w : EuclideanSpace ℝ (Fin k)) (hw : ‖w‖ = 1)
      (x₀ : EuclideanSpace ℝ (Fin k)) (φ : ContDiffBump x₀),
      ∫ x, D w x * φ x = - ∫ x, f x * (fderiv ℝ φ x w) := by
    intro w hw x₀ φ
    have hφ_cont : Continuous (φ : EuclideanSpace ℝ (Fin k) → ℝ) := φ.continuous
    have hφ_supp : HasCompactSupport (φ : EuclideanSpace ℝ (Fin k) → ℝ) := φ.hasCompactSupport
    have hφ_c1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin k) → ℝ) := φ.contDiff
    have hgrad_cont : Continuous (fun x => fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x w) :=
      (hφ_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    let h_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hh_pos : ∀ n, 0 < h_seq n := fun n => by positivity
    let K_supp : Set (EuclideanSpace ℝ (Fin k)) := Metric.closedBall x₀ (φ.rOut + 2)
    have hK_comp : IsCompact K_supp := isCompact_closedBall x₀ _
    have hsupp_shift : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin k)),
        x ∉ K_supp → φ x = 0 ∧ φ (x - h_seq n • w) = 0 := by
      intro n x hx
      have hdist : φ.rOut + 2 < dist x x₀ := by
        simpa [K_supp, Metric.mem_closedBall, not_le] using hx
      have h1 : φ x = 0 := φ.zero_of_le_dist (by linarith)
      have h2 : φ (x - h_seq n • w) = 0 := by
        refine φ.zero_of_le_dist ?_
        have hhn : h_seq n ≤ 1 := by
          dsimp [h_seq]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have htri := dist_triangle x (x - h_seq n • w) x₀
        have hd : dist x (x - h_seq n • w) ≤ 1 := by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (hh_pos n).le, hw, mul_one]
          exact hhn
        linarith
      exact ⟨h1, h2⟩
    have hstep_eq : ∀ n : ℕ,
        ∫ x, ((f (x + h_seq n • w) - f x) / h_seq n) * φ x =
          - ∫ x, f x * ((φ x - φ (x - h_seq n • w)) / h_seq n) := by
      intro n
      have hint1 : Integrable (fun x => (f (x + h_seq n • w) / h_seq n) * φ x) volume := by
        have hcont : Continuous (fun x => (f (x + h_seq n • w) / h_seq n) * φ x) :=
          ((hf.continuous.comp (continuous_id.add continuous_const)).div_const _).mul hφ_cont
        exact hcont.integrable_of_hasCompactSupport (hφ_supp.mul_left)
      have hint2 : Integrable (fun x => (f x / h_seq n) * φ x) volume := by
        have hcont : Continuous (fun x => (f x / h_seq n) * φ x) :=
          (hf.continuous.div_const _).mul hφ_cont
        exact hcont.integrable_of_hasCompactSupport (hφ_supp.mul_left)
      have hint3 : Integrable (fun x => (f x / h_seq n) * φ (x - h_seq n • w)) volume := by
        have hcont : Continuous (fun x => (f x / h_seq n) * φ (x - h_seq n • w)) :=
          (hf.continuous.div_const _).mul (hφ_cont.comp (continuous_id.sub continuous_const))
        have hcs : HasCompactSupport (fun x => φ (x - h_seq n • w)) :=
          hφ_supp.comp_homeomorph (Homeomorph.subRight (h_seq n • w))
        exact hcont.integrable_of_hasCompactSupport hcs.mul_left
      have htrans : ∫ x, (f (x + h_seq n • w) / h_seq n) * φ x =
          ∫ x, (f x / h_seq n) * φ (x - h_seq n • w) := by
        have h := integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
          (fun x => (f x / h_seq n) * φ (x - h_seq n • w)) (h_seq n • w)
        simpa [add_sub_cancel_right] using h
      have hL : (fun x => ((f (x + h_seq n • w) - f x) / h_seq n) * φ x) =
          fun x => (f (x + h_seq n • w) / h_seq n) * φ x - (f x / h_seq n) * φ x := by
        ext x; ring
      have hR : (fun x => f x * ((φ x - φ (x - h_seq n • w)) / h_seq n)) =
          fun x => (f x / h_seq n) * φ x - (f x / h_seq n) * φ (x - h_seq n • w) := by
        ext x; ring
      rw [hL, hR, integral_sub hint1 hint2, integral_sub hint2 hint3, htrans]
      ring
    have hlim_L : Tendsto (fun n => ∫ x, ((f (x + h_seq n • w) - f x) / h_seq n) * φ x)
        atTop (nhds (∫ x, D w x * φ x)) := by
      let bound : EuclideanSpace ℝ (Fin k) → ℝ := fun x => (K : ℝ) * |φ x|
      have hbound_int : Integrable bound volume :=
        (hφ_cont.abs.const_mul (K : ℝ)).integrable_of_hasCompactSupport
          (hφ_supp.abs.mul_left)
      refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
      · intro n
        exact ((((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).div_const _).mul
          hφ_cont).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hh_pos n)]
        have hlip : |f (x + h_seq n • w) - f x| ≤ (K : ℝ) * h_seq n := by
          have := hf.dist_le_mul (x + h_seq n • w) x
          simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg (hh_pos n).le, hw] using this
        have hdiv : |f (x + h_seq n • w) - f x| / h_seq n ≤ (K : ℝ) :=
          (div_le_iff₀ (hh_pos n)).mpr hlip
        exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
      · filter_upwards [lip_ae_directional_diff hf w hw] with x hx
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hx.hasDerivAt
        have hseq : Tendsto h_seq atTop (nhdsWithin 0 ({0}ᶜ)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Eventually.of_forall fun n => (hh_pos n).ne'⟩
        have h2 : Tendsto (fun n => (f (x + h_seq n • w) - f x) / h_seq n) atTop (nhds (D w x)) := by
          refine (h1.comp hseq).congr fun n => ?_
          simp [smul_eq_mul, inv_mul_eq_div]
        exact h2.mul tendsto_const_nhds
    have hlim_R : Tendsto (fun n => ∫ x, f x * ((φ x - φ (x - h_seq n • w)) / h_seq n))
        atTop (nhds (∫ x, f x * (fderiv ℝ φ x w))) := by
      obtain ⟨M_f, hM_f⟩ := hK_comp.exists_bound_of_continuousOn hf.continuous.continuousOn
      obtain ⟨M_g, hM_g⟩ := hK_comp.exists_bound_of_continuousOn hgrad_cont.continuousOn
      let M := max M_f 0 * max M_g 0
      let bound : EuclideanSpace ℝ (Fin k) → ℝ := K_supp.indicator (fun _ => M)
      have hbound_int' : Integrable bound volume := by
        rw [integrable_indicator_iff hK_comp.measurableSet]
        exact integrableOn_const (hs := hK_comp.measure_lt_top.ne)
      refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int' ?_ ?_
      · intro n
        exact (hf.continuous.mul (((hφ_cont.sub (hφ_cont.comp (continuous_id.sub continuous_const)))).div_const _)).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ K_supp
        · simp only [bound, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
          have hmvt : |φ x - φ (x - h_seq n • w)| ≤ max M_g 0 * h_seq n := by
            let γ : ℝ → ℝ := fun t => φ (x - t • w)
            have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (h_seq n),
                HasDerivAt γ (-(fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) (x - t • w) w)) t := by
              intro t _
              have h1 : HasFDerivAt (fun s : ℝ => x - s • w)
                  (-((ContinuousLinearMap.id ℝ ℝ).smulRight w)) t := by
                have hsub : HasFDerivAt (fun s : ℝ => x - s • w)
                    (0 - (ContinuousLinearMap.id ℝ ℝ).smulRight w) t :=
                  (hasFDerivAt_const x t).sub ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const w)
                rwa [zero_sub] at hsub
              have h2 := (hφ_c1.differentiable one_ne_zero (x - t • w)).hasFDerivAt.comp t h1
              have h2' : HasDerivAt γ
                  ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) (x - t • w)).comp
                    (-((ContinuousLinearMap.id ℝ ℝ).smulRight w)) 1) t := h2.hasDerivAt
              simpa [ContinuousLinearMap.comp_apply] using h2'
            have hderiv_bd : ∀ t ∈ Set.Icc (0 : ℝ) (h_seq n),
                ‖-(fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) (x - t • w) w)‖ ≤ max M_g 0 := by
              intro t _
              rw [norm_neg]
              by_cases hmem : x - t • w ∈ K_supp
              · exact (hM_g (x - t • w) hmem).trans (le_max_left _ _)
              · have hzero : fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) (x - t • w) = 0 := by
                  have hdist : φ.rOut + 2 < dist (x - t • w) x₀ := by
                    simpa [K_supp, Metric.mem_closedBall, not_le] using hmem
                  have hev0 : (φ : EuclideanSpace ℝ (Fin k) → ℝ) =ᶠ[nhds (x - t • w)] 0 := by
                    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
                    refine ⟨1, zero_lt_one, fun z hz => ?_⟩
                    have htri := dist_triangle (x - t • w) z x₀
                    rw [dist_comm (x - t • w) z] at htri
                    exact φ.zero_of_le_dist (by linarith)
                  rw [hev0.fderiv_eq]; simp
                rw [hzero]; simp
            have hbound_γ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := γ) (f' := fun t => -(fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) (x - t • w) w))
              (s := Set.Icc (0 : ℝ) (h_seq n)) (C := max M_g 0)
              (fun t ht => (hγ_deriv t ht).hasDerivWithinAt)
              hderiv_bd
              (convex_Icc 0 (h_seq n))
              ⟨le_rfl, (hh_pos n).le⟩ ⟨(hh_pos n).le, le_rfl⟩
            simpa [γ, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (hh_pos n)] using hbound_γ
          have hdiv : |φ x - φ (x - h_seq n • w)| / h_seq n ≤ max M_g 0 :=
            (div_le_iff₀ (hh_pos n)).mpr hmvt
          have hf_bd : |f x| ≤ max M_f 0 := by
            have h1 : |f x| ≤ M_f := by simpa [Real.norm_eq_abs] using hM_f x hx
            exact h1.trans (le_max_left _ _)
          rw [abs_div, abs_of_pos (hh_pos n)]
          exact mul_le_mul hf_bd hdiv (div_nonneg (abs_nonneg _) (hh_pos n).le) (le_max_right _ _)
        · simp only [bound, Set.indicator_of_notMem hx, Real.norm_eq_abs]
          obtain ⟨h1, h2⟩ := hsupp_shift n x hx
          rw [h1, h2]; simp
      · refine Eventually.of_forall fun x => ?_
        have hdiff : HasDerivAt (fun t : ℝ => φ (x - t • w))
            (-(fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x w)) 0 := by
          have h1 : HasFDerivAt (fun s : ℝ => x - s • w)
              (-((ContinuousLinearMap.id ℝ ℝ).smulRight w)) (0 : ℝ) := by
            have hsub : HasFDerivAt (fun s : ℝ => x - s • w)
                (0 - (ContinuousLinearMap.id ℝ ℝ).smulRight w) (0 : ℝ) :=
              (hasFDerivAt_const x (0 : ℝ)).sub ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const w)
            rwa [zero_sub] at hsub
          have hφx : HasFDerivAt (φ : EuclideanSpace ℝ (Fin k) → ℝ)
              (fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x) (x - (0 : ℝ) • w) := by
            simpa using (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
          have h2 := hφx.comp (0 : ℝ) h1
          have h2' : HasDerivAt (fun t : ℝ => φ (x - t • w))
              ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x).comp
                (-((ContinuousLinearMap.id ℝ ℝ).smulRight w)) 1) 0 := h2.hasDerivAt
          simpa [ContinuousLinearMap.comp_apply] using h2'
        have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hdiff
        have hseq : Tendsto h_seq atTop (nhdsWithin 0 ({0}ᶜ)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Eventually.of_forall fun n => (hh_pos n).ne'⟩
        have h2 := (hlim.comp hseq).neg
        have h3 : Tendsto (fun n => (φ x - φ (x - h_seq n • w)) / h_seq n) atTop
            (nhds (fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x w)) := by
          have h2' : Tendsto (fun n => -((h_seq n)⁻¹ * (φ (x - h_seq n • w) - φ x))) atTop
              (nhds (-(-(fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x w)))) := by
            simpa [smul_eq_mul] using h2
          rw [neg_neg] at h2'
          refine h2'.congr fun n => ?_
          field_simp [(hh_pos n).ne']
          ring
        exact tendsto_const_nhds.mul h3
    have hlim_eq := tendsto_nhds_unique hlim_L (hlim_R.neg.congr fun n => (hstep_eq n).symm)
    exact hlim_eq
  let h : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun x => D v x - ∑ j : Fin k, v j * D (EuclideanSpace.single j 1) x
  have hnorm_single : ∀ j : Fin k, ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := fun j => by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin k, ‖(EuclideanSpace.single j (1 : ℝ)) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro i _ hij; simp [EuclideanSpace.single, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]; norm_num
  have h_meas : AEStronglyMeasurable h volume := by
    refine (hD_meas v hv).sub ?_
    have hsum : AEStronglyMeasurable (∑ j : Fin k, fun x => v j * D (EuclideanSpace.single j 1) x) volume :=
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
        (hD_meas (EuclideanSpace.single j 1) (hnorm_single j)).const_mul (v j)
    refine hsum.congr (Eventually.of_forall fun x => ?_)
    simp [Finset.sum_apply]
  have h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |h x| ≤ C := by
    refine ⟨(K : ℝ) + ∑ j : Fin k, |v j| * (K : ℝ), by positivity, fun x => ?_⟩
    calc |D v x - ∑ j : Fin k, v j * D (EuclideanSpace.single j 1) x|
        ≤ |D v x| + |∑ j : Fin k, v j * D (EuclideanSpace.single j 1) x| := abs_sub _ _
      _ ≤ (K : ℝ) * 1 + ∑ j : Fin k, |v j * D (EuclideanSpace.single j 1) x| := by
          have h1 := hD_bound v x; rw [hv] at h1
          exact add_le_add h1 (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (K : ℝ) + ∑ j : Fin k, |v j| * (K : ℝ) := by
          rw [mul_one]
          refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          have h2 := hD_bound (EuclideanSpace.single j 1) x
          rw [hnorm_single j, mul_one] at h2
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hint_zero : ∀ (x₀ : EuclideanSpace ℝ (Fin k)) (φ : ContDiffBump x₀),
      ∫ x, h x * φ x = 0 := by
    intro x₀ φ
    have hφ_int : ∀ (w : EuclideanSpace ℝ (Fin k)), ‖w‖ = 1 →
        Integrable (fun x => D w x * φ x) volume := by
      intro w hw
      have hbd : Integrable (fun x => (K : ℝ) * |φ x|) volume :=
        (φ.continuous.abs.const_mul (K : ℝ)).integrable_of_hasCompactSupport
          (φ.hasCompactSupport.abs.mul_left)
      refine hbd.mono' ((hD_meas w hw).mul φ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hD_bound w x; rw [hw, mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hsum_eq : (fun x => h x * φ x) =
        fun x => D v x * φ x - ∑ j : Fin k, v j * (D (EuclideanSpace.single j 1) x * φ x) := by
      ext x; dsimp [h]; rw [sub_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq, integral_sub (hφ_int v hv) (integrable_finsetSum _ fun j _ =>
      (hφ_int (EuclideanSpace.single j 1) (hnorm_single j)).const_mul (v j)),
      integral_finsetSum _ fun j _ => (hφ_int (EuclideanSpace.single j 1) (hnorm_single j)).const_mul (v j)]
    simp_rw [integral_const_mul, hibp v hv x₀ φ,
      hibp (EuclideanSpace.single _ 1) (hnorm_single _) x₀ φ]
    have hv_decomp : v = ∑ j : Fin k, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hsimp : ∀ j : Fin k, (v j • EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then v j else 0 := by
        intro j
        rw [PiLp.smul_apply, smul_eq_mul]
        have hsing : (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then (1 : ℝ) else 0 := by
          change (Pi.single (M := fun _ : Fin k => ℝ) j (1 : ℝ)) i = if i = j then 1 else 0
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        rw [hsing]
        split_ifs <;> ring
      simp_rw [hsimp]
      simp
    have hlin : ∀ x, f x * (fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x v) =
        ∑ j : Fin k, v j * (f x * (fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x (EuclideanSpace.single j 1))) := by
      intro x
      conv_lhs => rw [hv_decomp]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]; ring
    have hfgrad_int : ∀ j : Fin k,
        Integrable (fun x => f x * (fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x (EuclideanSpace.single j 1))) volume := by
      intro j
      have hφ_c1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin k) → ℝ) := φ.contDiff
      have hcont : Continuous (fun x => f x * (fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x (EuclideanSpace.single j 1))) :=
        hf.continuous.mul ((hφ_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      have hcs : HasCompactSupport (fun x => fderiv ℝ (φ : EuclideanSpace ℝ (Fin k) → ℝ) x (EuclideanSpace.single j 1)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (φ.rOut + 1)) fun x hx => ?_
        by_contra hnot
        have hdist : φ.rOut + 1 < dist x x₀ := by simpa [Metric.mem_closedBall, not_le] using hnot
        have hev0 : (φ : EuclideanSpace ℝ (Fin k) → ℝ) =ᶠ[nhds x] 0 := by
          rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
          refine ⟨1 / 2, by norm_num, fun z hz => ?_⟩
          have htri := dist_triangle x z x₀
          rw [dist_comm x z] at htri
          exact φ.zero_of_le_dist (by linarith)
        apply hx
        simp [hev0.fderiv_eq]
      exact hcont.integrable_of_hasCompactSupport hcs.mul_left
    simp_rw [hlin, integral_finsetSum _ fun j _ => (hfgrad_int j).const_mul (v j),
      integral_const_mul, mul_neg, Finset.sum_neg_distrib, sub_self]
  have hk_ne : k ≠ 0 := by
    intro hk0; subst hk0
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, norm_zero] at hv; norm_num at hv
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk_ne⟩⟩
  rcases h_bound with ⟨C, hC0, hC⟩
  have hzero_side : ∀ (g : EuclideanSpace ℝ (Fin k) → ℝ),
      AEStronglyMeasurable g volume →
      (∀ x, |g x| ≤ C) →
      (∀ (x₀ : EuclideanSpace ℝ (Fin k)) (φ : ContDiffBump x₀), ∫ x, g x * φ x = 0) →
      ∀ᵐ x ∂volume, g x ≤ 0 := by
    intro g hg_meas hg_bd hg_int0
    have hnull_n : ∀ n : ℕ, volume {x | 1 / ((n : ℝ) + 1) ≤ g x} = 0 := by
      intro n
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ_pos : 0 < δ := by positivity
      let g' : EuclideanSpace ℝ (Fin k) → ℝ := hg_meas.mk g
      have hg'_meas : Measurable g' := hg_meas.stronglyMeasurable_mk.measurable
      have hgg' : g =ᵐ[volume] g' := hg_meas.ae_eq_mk
      let A : Set (EuclideanSpace ℝ (Fin k)) := {x | δ ≤ g x}
      let A' : Set (EuclideanSpace ℝ (Fin k)) := {x | δ ≤ g' x}
      have hA'_meas : MeasurableSet A' := measurableSet_le measurable_const hg'_meas
      have hAA'_ae : (A : Set _) =ᵐ[volume] (A' : Set _) := by
        filter_upwards [hgg'] with x hx
        simp [A, A', hx]
      have hvol_A_eq : volume A = volume A' := measure_congr hAA'_ae
      by_contra hne0
      have hne0' : volume A' ≠ 0 := by rwa [← hvol_A_eq]
      have hdens := Besicovitch.ae_tendsto_measure_inter_div (μ := (volume : Measure (EuclideanSpace ℝ (Fin k)))) A'
      have hne_ae : (volume.restrict A') ≠ 0 := by
        intro h0
        have : volume A' = 0 := by simpa [Measure.restrict_apply_univ] using congrArg (fun μ => μ Set.univ) h0
        exact hne0' this
      have : NeBot (ae (volume.restrict A')) := ae_neBot.mpr hne_ae
      have hA_self : ∀ᵐ x ∂(volume.restrict A'), x ∈ A' := by
        rw [ae_iff]
        change (volume.restrict A') A'ᶜ = 0
        rw [Measure.restrict_apply hA'_meas.compl]
        simp
      obtain ⟨x₀, hx₀_dens, _hx₀A⟩ := (hdens.and hA_self).exists
      let ε : ℝ := δ / (2 * (2 : ℝ) ^ k * (δ + C + 1))
      have hε_pos : 0 < ε := by positivity
      have hε_lt1 : ε < 1 := by
        dsimp [ε]
        rw [div_lt_one (by positivity)]
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have h1_sub : ENNReal.ofReal (1 - ε) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
      have hev := hx₀_dens.eventually (lt_mem_nhds h1_sub)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨r₀, hr₀_pos, hr₀⟩
      let r : ℝ := r₀ / 2
      have hr_pos : 0 < r := half_pos hr₀_pos
      have hr_dens : ENNReal.ofReal (1 - ε) <
          volume (A' ∩ Metric.closedBall x₀ r) / volume (Metric.closedBall x₀ r) :=
        hr₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact half_lt_self hr₀_pos) hr_pos
      have hr2_dens : ENNReal.ofReal (1 - ε) <
          volume (A' ∩ Metric.closedBall x₀ (r / 2)) / volume (Metric.closedBall x₀ (r / 2)) :=
        hr₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; dsimp [r]; linarith) (half_pos hr_pos)
      let φ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
      have hvol_r_pos : 0 < (volume (Metric.closedBall x₀ r)).toReal :=
        ENNReal.toReal_pos
          (lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hr_pos)
            (measure_mono Metric.ball_subset_closedBall)).ne'
          measure_closedBall_lt_top.ne
      have hvol_half : (volume (Metric.closedBall x₀ (r / 2))).toReal =
          (volume (Metric.closedBall x₀ r)).toReal / (2 : ℝ) ^ k := by
        rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_of_pos volume x₀ (half_pos hr_pos),
            Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_of_pos volume x₀ hr_pos]
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
        rw [hdim, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            ENNReal.toReal_ofReal (by positivity), div_pow]
        ring
      have hint_g'φ : ∫ x, g' x * φ x = 0 := by
        rw [← hg_int0 x₀ φ]
        refine integral_congr_ae ?_
        filter_upwards [hgg'] with x hx; rw [hx]
      have hφ_int : Integrable (fun x => (φ x : ℝ)) volume :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have hint_g'φ_int : Integrable (fun x => g' x * φ x) volume := by
        refine (hφ_int.const_mul C).mono' (hg'_meas.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable) ?_
        filter_upwards [hgg'] with x hx
        rw [← hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg φ.nonneg]
        exact mul_le_mul_of_nonneg_right (hg_bd x) φ.nonneg
      let lb : EuclideanSpace ℝ (Fin k) → ℝ :=
        (A' ∩ Metric.closedBall x₀ (r / 2)).indicator (fun _ => δ) -
          (A'ᶜ ∩ Metric.closedBall x₀ r).indicator (fun _ => C)
      have hlb_int : Integrable lb volume := by
        have h1 : Integrable ((A' ∩ Metric.closedBall x₀ (r / 2)).indicator (fun _ => δ)) volume := by
          rw [integrable_indicator_iff (hA'_meas.inter Metric.isClosed_closedBall.measurableSet)]
          exact integrableOn_const (hs := (measure_mono Set.inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne)
        have h2 : Integrable ((A'ᶜ ∩ Metric.closedBall x₀ r).indicator (fun _ => C)) volume := by
          rw [integrable_indicator_iff (hA'_meas.compl.inter Metric.isClosed_closedBall.measurableSet)]
          exact integrableOn_const (hs := (measure_mono Set.inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne)
        exact h1.sub h2
      have hlb_le : lb ≤ᵐ[volume] fun x => g' x * φ x := by
        filter_upwards [hgg'] with x hx
        dsimp only [lb, Pi.sub_apply]
        by_cases hxA' : x ∈ A'
        · have hxA'_not : x ∉ A'ᶜ ∩ Metric.closedBall x₀ r := fun h => h.1 hxA'
          rw [Set.indicator_of_notMem hxA'_not, sub_zero]
          by_cases hxr2 : x ∈ Metric.closedBall x₀ (r / 2)
          · have hmem : x ∈ A' ∩ Metric.closedBall x₀ (r / 2) := ⟨hxA', hxr2⟩
            rw [Set.indicator_of_mem hmem, φ.one_of_mem_closedBall hxr2, mul_one]
            exact hxA'
          · rw [Set.indicator_of_notMem (fun h => hxr2 h.2)]
            have hg'0 : 0 ≤ g' x := le_trans hδ_pos.le hxA'
            exact mul_nonneg hg'0 φ.nonneg
        · have hx1 : x ∉ A' ∩ Metric.closedBall x₀ (r / 2) := fun h => hxA' h.1
          rw [Set.indicator_of_notMem hx1, zero_sub]
          by_cases hxr : x ∈ Metric.closedBall x₀ r
          · have hmem : x ∈ A'ᶜ ∩ Metric.closedBall x₀ r := ⟨hxA', hxr⟩
            rw [Set.indicator_of_mem hmem]
            have hbd : -C ≤ g' x := by rw [← hx]; exact (abs_le.mp (hg_bd x)).1
            have hle1 : g' x * φ x ≥ (-C) * φ x := mul_le_mul_of_nonneg_right hbd φ.nonneg
            have hle2 : (-C) * φ x ≥ -C := by nlinarith [φ.le_one (x := x), hC0]
            linarith
          · rw [Set.indicator_of_notMem (fun h => hxr h.2), neg_zero]
            have hdist : r < dist x x₀ := by simpa [Metric.mem_closedBall, not_le] using hxr
            rw [φ.zero_of_le_dist hdist.le, mul_zero]
      have hint_lb_le : ∫ x, lb x ≤ 0 := by
        rw [← hint_g'φ]
        exact integral_mono_ae hlb_int hint_g'φ_int hlb_le
      have hint_lb_eq : ∫ x, lb x =
          δ * (volume (A' ∩ Metric.closedBall x₀ (r / 2))).toReal -
            C * (volume (A'ᶜ ∩ Metric.closedBall x₀ r)).toReal := by
        have h1 : Integrable ((A' ∩ Metric.closedBall x₀ (r / 2)).indicator (fun _ => δ)) volume := by
          rw [integrable_indicator_iff (hA'_meas.inter Metric.isClosed_closedBall.measurableSet)]
          exact integrableOn_const (hs := (measure_mono Set.inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne)
        have h2 : Integrable ((A'ᶜ ∩ Metric.closedBall x₀ r).indicator (fun _ => C)) volume := by
          rw [integrable_indicator_iff (hA'_meas.compl.inter Metric.isClosed_closedBall.measurableSet)]
          exact integrableOn_const (hs := (measure_mono Set.inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne)
        have hlb_fun : lb = fun x =>
            (A' ∩ Metric.closedBall x₀ (r / 2)).indicator (fun _ => δ) x -
              (A'ᶜ ∩ Metric.closedBall x₀ r).indicator (fun _ => C) x := rfl
        rw [hlb_fun, integral_sub h1 h2, integral_indicator (hA'_meas.inter Metric.isClosed_closedBall.measurableSet),
            integral_indicator (hA'_meas.compl.inter Metric.isClosed_closedBall.measurableSet)]
        simp [Measure.real, mul_comm]
      have hAr2_lb : (1 - ε) * (volume (Metric.closedBall x₀ (r / 2))).toReal <
          (volume (A' ∩ Metric.closedBall x₀ (r / 2))).toReal := by
        have hpos2 : 0 < volume (Metric.closedBall x₀ (r / 2)) :=
          lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (half_pos hr_pos))
            (measure_mono Metric.ball_subset_closedBall)
        have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hpos2.ne') (Or.inl measure_closedBall_lt_top.ne)).mp hr2_dens
        have hto := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
          (measure_mono Set.inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne).mpr hmul
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hto
      have hAcr_ub : (volume (A'ᶜ ∩ Metric.closedBall x₀ r)).toReal ≤
          ε * (volume (Metric.closedBall x₀ r)).toReal := by
        have hposr : 0 < volume (Metric.closedBall x₀ r) :=
          lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hr_pos)
            (measure_mono Metric.ball_subset_closedBall)
        have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hposr.ne') (Or.inl measure_closedBall_lt_top.ne)).mp hr_dens
        have hto := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
          (measure_mono Set.inter_subset_right |>.trans_lt measure_closedBall_lt_top).ne).mpr hmul
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hto
        have hsum_vol : (volume (A' ∩ Metric.closedBall x₀ r)).toReal +
            (volume (A'ᶜ ∩ Metric.closedBall x₀ r)).toReal = (volume (Metric.closedBall x₀ r)).toReal := by
          have hunion : (A' ∩ Metric.closedBall x₀ r) ∪ (A'ᶜ ∩ Metric.closedBall x₀ r) = Metric.closedBall x₀ r := by
            ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
          have hdisj : Disjoint (A' ∩ Metric.closedBall x₀ r) (A'ᶜ ∩ Metric.closedBall x₀ r) :=
            Set.disjoint_left.mpr fun x h1 h2 => h2.1 h1.1
          have h1 := measure_union (μ := volume) hdisj (hA'_meas.compl.inter Metric.isClosed_closedBall.measurableSet)
          rw [hunion] at h1
          have hfin1 : volume (A' ∩ Metric.closedBall x₀ r) ≠ ⊤ :=
            ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
          have hfin2 : volume (A'ᶜ ∩ Metric.closedBall x₀ r) ≠ ⊤ :=
            ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
          rw [h1, ENNReal.toReal_add hfin1 hfin2]
        linarith
      have hpos_coeff : 0 < δ * (1 - ε) / (2 : ℝ) ^ k - C * ε := by
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hε_eq : 2 * (2 : ℝ) ^ k * (δ + C + 1) * ε = δ := by
          dsimp [ε]; field_simp [(by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ k * (δ + C + 1)).ne']
        have h1 : (δ + (2 : ℝ) ^ k * C) * ε ≤ (2 : ℝ) ^ k * (δ + C + 1) * ε := by
          have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hle_coef : δ + (2 : ℝ) ^ k * C ≤ (2 : ℝ) ^ k * (δ + C + 1) := by nlinarith
          exact mul_le_mul_of_nonneg_right hle_coef hε_pos.le
        have h2 : (2 : ℝ) ^ k * (δ + C + 1) * ε = δ / 2 := by linarith
        have h3 : (δ + (2 : ℝ) ^ k * C) * ε < δ := by linarith
        rw [sub_pos, lt_div_iff₀ h2k_pos]
        linarith
      have hstrict : 0 < δ * (volume (A' ∩ Metric.closedBall x₀ (r / 2))).toReal -
          C * (volume (A'ᶜ ∩ Metric.closedBall x₀ r)).toReal := by
        have h1 : δ * ((1 - ε) * ((volume (Metric.closedBall x₀ r)).toReal / (2 : ℝ) ^ k)) <
            δ * (volume (A' ∩ Metric.closedBall x₀ (r / 2))).toReal := by
          rw [← hvol_half]; exact mul_lt_mul_of_pos_left hAr2_lb hδ_pos
        have h2 : C * (volume (A'ᶜ ∩ Metric.closedBall x₀ r)).toReal ≤
            C * (ε * (volume (Metric.closedBall x₀ r)).toReal) :=
          mul_le_mul_of_nonneg_left hAcr_ub hC0
        have h3 : 0 < (δ * (1 - ε) / (2 : ℝ) ^ k - C * ε) * (volume (Metric.closedBall x₀ r)).toReal :=
          mul_pos hpos_coeff hvol_r_pos
        have h4 : δ * ((1 - ε) * ((volume (Metric.closedBall x₀ r)).toReal / (2 : ℝ) ^ k)) -
            C * (ε * (volume (Metric.closedBall x₀ r)).toReal) =
            (δ * (1 - ε) / (2 : ℝ) ^ k - C * ε) * (volume (Metric.closedBall x₀ r)).toReal := by ring
        linarith
      linarith
    have hpos_null : volume {x | 0 < g x} = 0 := by
      have hsub : {x | 0 < g x} ⊆ ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ g x} := by
        intro x hx
        have hgx : 0 < g x := hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgx
        exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
      exact measure_mono_null hsub (measure_iUnion_null hnull_n)
    rw [ae_iff]
    convert hpos_null using 2
    ext x; simp [not_le]
  have hle0 := hzero_side h h_meas hC hint_zero
  have hge0 := hzero_side (fun x => -h x) h_meas.neg (fun x => by simpa [abs_neg] using hC x)
    (fun x₀ φ => by
      have : (fun x => -h x * φ x) = fun x => -(h x * φ x) := by ext x; ring
      rw [this, integral_neg, hint_zero x₀ φ, neg_zero])
  filter_upwards [hle0, hge0] with x hx1 hx2
  exact sub_eq_zero.mp (le_antisymm hx1 (by linarith))
/-- **Rademacher's Theorem on `EuclideanSpace ℝ (Fin k)`**: every Lipschitz function `f : ℝ^k → ℝ`
is Fréchet differentiable `volume`-almost everywhere. -/
theorem rademacher_ae_differentiableAt {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))), DifferentiableAt ℝ f x := by
  by_cases hk : k = 0
  · subst hk
    refine Eventually.of_forall fun x => ?_
    have hconst : f = fun _ => f x := by ext y; congr 1; exact Subsingleton.elim y x
    rw [hconst]; exact differentiableAt_const (f x)
  have hne_sph : Nonempty (SphereVec k) := by
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    exact ⟨⟨EuclideanSpace.single ⟨0, hkpos⟩ (1 : ℝ), by simp⟩⟩
  have hsep : TopologicalSpace.SeparableSpace (SphereVec k) := inferInstance
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq (SphereVec k)
  have hae_all : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      ∀ m : ℕ, DifferentiableAt ℝ (fun t : ℝ => f (x + t • (u m).1)) 0 ∧
        deriv (fun t : ℝ => f (x + t • (u m).1)) 0 =
          ∑ j : Fin k, (u m).1 j * deriv (fun t : ℝ => f (x + t • EuclideanSpace.single j (1 : ℝ))) 0 := by
    rw [ae_all_iff]
    intro m
    exact (lip_ae_directional_diff hf (u m).1 (u m).2).and
      (lip_directional_deriv_eq_linear hf (u m).1 (u m).2)
  filter_upwards [hae_all] with x hx
  let grad : Fin k → ℝ := fun j => deriv (fun t : ℝ => f (x + t • EuclideanSpace.single j (1 : ℝ))) 0
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    ∑ j : Fin k, (grad j) • (EuclideanSpace.proj j)
  have hL_apply : ∀ w : EuclideanSpace ℝ (Fin k), L w = ∑ j : Fin k, w j * grad j := by
    intro w
    simp [L, mul_comm]
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := (K : ℝ) + ‖L‖ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  have hsph_comp : IsCompact (Set.univ : Set (SphereVec k)) := by
    have hcomp_set : IsCompact {v : EuclideanSpace ℝ (Fin k) | ‖v‖ = 1} := by
      convert isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1 using 1
      ext v; simp
    have hind : Topology.IsInducing (Subtype.val : SphereVec k → EuclideanSpace ℝ (Fin k)) :=
      Topology.IsInducing.subtypeVal
    rw [hind.isCompact_iff]
    convert hcomp_set using 1
    ext v; simp [SphereVec]
  have hcov : (Set.univ : Set (SphereVec k)) ⊆ ⋃ m : ℕ, Metric.ball (u m) δ := by
    intro w _
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hu_dense w δ hδ_pos
    exact Set.mem_iUnion.mpr ⟨m, Metric.mem_ball.mpr hm⟩
  obtain ⟨S, hScov⟩ := hsph_comp.elim_finite_subcover (fun m : ℕ => Metric.ball (u m) δ)
    (fun _ => Metric.isOpen_ball) hcov
  have hex_r : ∀ m : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r →
      |f (x + t • (u m).1) - f x - t * L (u m).1| ≤ (ε / 2) * |t| := by
    intro m
    have hdiff := (hx m).1.hasDerivAt
    rw [(hx m).2, ← hL_apply (u m).1] at hdiff
    have ho := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hdiff) (half_pos hε)
    rw [Metric.eventually_nhds_iff] at ho
    rcases ho with ⟨r, hr_pos, hr⟩
    refine ⟨r, hr_pos, fun t ht => ?_⟩
    have h1 := hr (by simpa [Real.dist_eq] using ht)
    simpa [Real.norm_eq_abs, smul_eq_mul, add_zero, zero_smul] using h1
  choose r_of hr_pos hr_bound using hex_r
  have hS_ne : S.Nonempty := by
    rcases hne_sph with ⟨w⟩
    rcases Set.mem_iUnion₂.mp (hScov (Set.mem_univ w)) with ⟨m, hmS, _⟩
    exact ⟨m, hmS⟩
  obtain ⟨m₀, hm₀S, hm₀_min⟩ := S.exists_min_image r_of hS_ne
  let r₀ : ℝ := r_of m₀
  have hr₀_pos : 0 < r₀ := hr_pos m₀
  rw [Metric.eventually_nhds_iff]
  refine ⟨r₀, hr₀_pos, fun h hh => ?_⟩
  have hh' : ‖h‖ < r₀ := by simpa [dist_zero_right] using hh
  by_cases h0 : h = 0
  · subst h0; simp
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr h0
  let w : SphereVec k := ⟨‖h‖⁻¹ • h, by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnorm_pos.ne']⟩
  rcases Set.mem_iUnion₂.mp (hScov (Set.mem_univ w)) with ⟨m, hmS, hwm⟩
  have hdist_wu : ‖w.1 - (u m).1‖ < δ := by
    have h1 : dist w.1 (u m).1 < δ := Metric.mem_ball.mp hwm
    rwa [dist_eq_norm] at h1
  have hh_eq : h = ‖h‖ • w.1 := by
    simp [w, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
  have hterm1 : |f (x + h) - f (x + ‖h‖ • (u m).1)| ≤ (K : ℝ) * (‖h‖ * δ) := by
    have hlip := hf.dist_le_mul (x + h) (x + ‖h‖ • (u m).1)
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub] at hlip
    have hsub_norm : ‖h - ‖h‖ • (u m).1‖ = ‖h‖ * ‖w.1 - (u m).1‖ := by
      have h1 : h - ‖h‖ • (u m).1 = ‖h‖ • (w.1 - (u m).1) := by
        rw [smul_sub, ← hh_eq]
      rw [h1, norm_smul, Real.norm_of_nonneg hnorm_pos.le]
    rw [hsub_norm] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdist_wu.le hnorm_pos.le) K.coe_nonneg)
  have hterm2 : |f (x + ‖h‖ • (u m).1) - f x - ‖h‖ * L (u m).1| ≤ (ε / 2) * ‖h‖ := by
    have h1 := hr_bound m ‖h‖ (by rw [abs_of_pos hnorm_pos]; exact hh'.trans_le (hm₀_min m hmS))
    rwa [abs_of_pos hnorm_pos] at h1
  have hterm3 : |‖h‖ * L (u m).1 - L h| ≤ ‖L‖ * (‖h‖ * δ) := by
    have h1 : ‖h‖ * L (u m).1 - L h = ‖h‖ * L ((u m).1 - w.1) := by
      have hLh : L h = ‖h‖ * L w.1 := by conv_lhs => rw [hh_eq]; rw [map_smul, smul_eq_mul]
      rw [hLh, map_sub]; ring
    rw [h1, abs_mul, abs_of_pos hnorm_pos]
    have h2 : |L ((u m).1 - w.1)| ≤ ‖L‖ * ‖(u m).1 - w.1‖ := L.le_opNorm _
    rw [norm_sub_rev] at h2
    calc ‖h‖ * |L ((u m).1 - w.1)|
        ≤ ‖h‖ * (‖L‖ * δ) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hdist_wu.le (norm_nonneg L))) hnorm_pos.le
      _ = ‖L‖ * (‖h‖ * δ) := by ring
  have hMδ : ((K : ℝ) + ‖L‖) * δ ≤ ε / 2 := by
    have h1 : ((K : ℝ) + ‖L‖) * δ ≤ M * δ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hδ_pos.le
    have h2 : M * δ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    linarith
  rw [Real.norm_eq_abs]
  have hsplit : f (x + h) - f x - L h =
      (f (x + h) - f (x + ‖h‖ • (u m).1)) +
      (f (x + ‖h‖ • (u m).1) - f x - ‖h‖ * L (u m).1) +
      (‖h‖ * L (u m).1 - L h) := by ring
  rw [hsplit]
  calc |(f (x + h) - f (x + ‖h‖ • (u m).1)) +
        (f (x + ‖h‖ • (u m).1) - f x - ‖h‖ * L (u m).1) +
        (‖h‖ * L (u m).1 - L h)|
      ≤ |f (x + h) - f (x + ‖h‖ • (u m).1)| +
        |f (x + ‖h‖ • (u m).1) - f x - ‖h‖ * L (u m).1| +
        |‖h‖ * L (u m).1 - L h| := by
        linarith [abs_add_le (f (x + h) - f (x + ‖h‖ • (u m).1) + (f (x + ‖h‖ • (u m).1) - f x - ‖h‖ * L (u m).1))
          (‖h‖ * L (u m).1 - L h),
          abs_add_le (f (x + h) - f (x + ‖h‖ • (u m).1)) (f (x + ‖h‖ • (u m).1) - f x - ‖h‖ * L (u m).1)]
    _ ≤ (K : ℝ) * (‖h‖ * δ) + (ε / 2) * ‖h‖ + ‖L‖ * (‖h‖ * δ) := by linarith
    _ = (((K : ℝ) + ‖L‖) * δ + ε / 2) * ‖h‖ := by ring
    _ ≤ (ε / 2 + ε / 2) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) hnorm_pos.le
    _ = ε * ‖h‖ := by ring
/-- Vector-valued Rademacher's Theorem: every Lipschitz map `ℝ^k → ℝ^k` is Fréchet differentiable
`volume`-almost everywhere. -/
lemma rademacher_ae_differentiableAt_eucl {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} {K : NNReal}
    (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))), DifferentiableAt ℝ f x := by
  have hcoord : ∀ i : Fin k, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      DifferentiableAt ℝ (fun y => (f y).ofLp i) x := fun i => by
    have hlip_i : LipschitzWith K (fun y => (f y).ofLp i) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        have h1 : dist ((f x).ofLp i) ((f y).ofLp i) ≤ dist (f x) (f y) := by
          rw [PiLp.dist_eq_of_L2]
          have hle : dist ((f x).ofLp i) ((f y).ofLp i) ^ 2 ≤
              ∑ j : Fin k, dist ((f x).ofLp j) ((f y).ofLp j) ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin k => dist ((f x).ofLp j) ((f y).ofLp j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          have hsq : dist ((f x).ofLp i) ((f y).ofLp i) ≤
              Real.sqrt (∑ j : Fin k, dist ((f x).ofLp j) ((f y).ofLp j) ^ 2) := by
            rw [← Real.sqrt_sq dist_nonneg]; exact Real.sqrt_le_sqrt hle
          simpa [Real.sqrt_eq_rpow] using hsq
        exact h1.trans (hf.dist_le_mul x y)
    exact rademacher_ae_differentiableAt hlip_i
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with x hx
  have hpi : DifferentiableAt ℝ (fun y => (f y).ofLp) x := differentiableAt_pi.mpr hx
  exact (EuclideanSpace.equiv (Fin k) ℝ).symm.differentiableAt.comp x hpi
/-- Lipschitz maps `ℝ^k → ℝ^k` send Lebesgue null sets to Lebesgue null sets. -/
lemma lipschitz_image_null {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {L : NNReal} (hf : LipschitzWith L f) {N : Set (EuclideanSpace ℝ (Fin k))}
    (hN : volume N = 0) :
    volume (f '' N) = 0 := by
  by_cases hk : k = 0
  · subst hk
    rcases Set.eq_empty_or_nonempty N with rfl | ⟨x, hx⟩
    · simp
    · exfalso
      have huniv : N = Set.univ := Set.eq_univ_iff_forall.mpr fun y => by
        rwa [Subsingleton.elim y x]
      rw [huniv] at hN
      have hpos : (0 : ENNReal) < volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
        have hmp := PiLp.volume_preserving_toLp (Fin 0)
        rw [← hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ]
        have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
          have huniv_pi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
            ext x; simp
          rw [huniv_pi, volume_pi, Measure.pi_pi]; simp
        rw [h1]; exact zero_lt_one
      exact hpos.ne' hN
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  let Q : ℕ → (Fin k → ℤ) → Set (EuclideanSpace ℝ (Fin k)) := fun n m =>
    {x | ∀ i : Fin k, (m i : ℝ) / (2 : ℝ) ^ n ≤ x i ∧ x i < ((m i : ℝ) + 1) / (2 : ℝ) ^ n}
  have hQ_meas : ∀ n m, MeasurableSet (Q n m) := fun n m => by
    have hEq : Q n m = (MeasurableEquiv.toLp 2 (Fin k → ℝ)) ''
        (Set.univ.pi fun i : Fin k => Set.Ico ((m i : ℝ) / (2 : ℝ) ^ n) (((m i : ℝ) + 1) / (2 : ℝ) ^ n)) := by
      ext x
      simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi, Set.mem_Ico]
      constructor
      · intro hx; exact ⟨x.ofLp, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    rw [hEq]
    exact (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableSet_image.mpr
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hQ_vol : ∀ n m, volume (Q n m) = ENNReal.ofReal ((1 / (2 : ℝ) ^ n) ^ k) := fun n m => by
    have hEq : Q n m = (MeasurableEquiv.toLp 2 (Fin k → ℝ)) ''
        (Set.univ.pi fun i : Fin k => Set.Ico ((m i : ℝ) / (2 : ℝ) ^ n) (((m i : ℝ) + 1) / (2 : ℝ) ^ n)) := by
      ext x
      simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi, Set.mem_Ico]
      constructor
      · intro hx; exact ⟨x.ofLp, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    have hmp := PiLp.volume_preserving_toLp (Fin k)
    let box : Set (Fin k → ℝ) :=
      Set.univ.pi fun i : Fin k => Set.Ico ((m i : ℝ) / (2 : ℝ) ^ n) (((m i : ℝ) + 1) / (2 : ℝ) ^ n)
    have hpre_eq : (WithLp.toLp 2) ⁻¹' Q n m = box := by
      ext y; simp [Q, box]
    rw [← hmp.measure_preimage (hQ_meas n m).nullMeasurableSet, hpre_eq]
    dsimp only [box]
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ico]
    have hsub : ∀ i : Fin k, ((m i : ℝ) + 1) / (2 : ℝ) ^ n - (m i : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
      intro i; ring
    simp_rw [hsub]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  let C_rad : ℝ := (L : ℝ) * Real.sqrt k + 1
  have hC_rad_pos : 0 < C_rad := by positivity
  let C_vol : ENNReal := ENNReal.ofReal (C_rad ^ k) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hC_vol_ne_top : C_vol ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hQ_img_vol : ∀ n m, volume (f '' Q n m) ≤ C_vol * volume (Q n m) := fun n m => by
    let ctr : EuclideanSpace ℝ (Fin k) :=
      (WithLp.equiv 2 (Fin k → ℝ)).symm (fun i => (m i : ℝ) / (2 : ℝ) ^ n)
    have hsub : f '' Q n m ⊆ Metric.ball (f ctr) (C_rad * (1 / (2 : ℝ) ^ n)) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_ball]
      have hx_dist : dist x ctr ≤ Real.sqrt k * (1 / (2 : ℝ) ^ n) := by
        rw [PiLp.dist_eq_of_L2]
        have hsum : ∑ i : Fin k, dist (x i) (ctr i) ^ 2 ≤ (k : ℝ) * (1 / (2 : ℝ) ^ n) ^ 2 := by
          calc ∑ i : Fin k, dist (x i) (ctr i) ^ 2
              ≤ ∑ _i : Fin k, (1 / (2 : ℝ) ^ n) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hi := hx i
                have hpos2 : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
                have hdiff : |x i - (m i : ℝ) / (2 : ℝ) ^ n| ≤ 1 / (2 : ℝ) ^ n := by
                  rw [abs_le]
                  exact ⟨by linarith, by
                    have : ((m i : ℝ) + 1) / (2 : ℝ) ^ n - (m i : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by ring
                    linarith⟩
                have hdist_i : dist (x i) (ctr i) ≤ 1 / (2 : ℝ) ^ n := by
                  simpa [ctr, Real.dist_eq] using hdiff
                exact pow_le_pow_left₀ dist_nonneg hdist_i 2
            _ = (k : ℝ) * (1 / (2 : ℝ) ^ n) ^ 2 := by simp
        have hsqrt := Real.sqrt_le_sqrt hsum
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (by positivity)] at hsqrt
        simpa [Real.sqrt_eq_rpow] using hsqrt
      have hlip := hf.dist_le_mul x ctr
      have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
      calc dist (f x) (f ctr) ≤ (L : ℝ) * dist x ctr := hlip
        _ ≤ (L : ℝ) * (Real.sqrt k * (1 / (2 : ℝ) ^ n)) := mul_le_mul_of_nonneg_left hx_dist L.coe_nonneg
        _ < C_rad * (1 / (2 : ℝ) ^ n) := by
            dsimp [C_rad]; nlinarith
    refine (measure_mono hsub).trans ?_
    rw [Measure.addHaar_ball_of_pos volume (f ctr) (by positivity), hQ_vol]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
    rw [hdim, mul_pow, ENNReal.ofReal_mul (by positivity)]
    dsimp [C_vol]
    rw [mul_assoc, mul_comm (ENNReal.ofReal ((1 / (2 : ℝ) ^ n) ^ k)), ← mul_assoc]
  apply le_antisymm _ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  simp only [bot_eq_zero, zero_add]
  let δ : ENNReal := (ε : ENNReal) / (C_vol + 1)
  have hδ_pos : 0 < δ := ENNReal.div_pos (by exact_mod_cast hε.ne')
    (ENNReal.add_ne_top.mpr ⟨hC_vol_ne_top, ENNReal.one_ne_top⟩)
  obtain ⟨U, hNU, hU_open, hU_lt⟩ := N.exists_isOpen_lt_of_lt δ (by rw [hN]; exact hδ_pos)
  let idx := ℕ × (Fin k → ℤ)
  have hQ_parent : ∀ (n n' : ℕ) (m : Fin k → ℤ) (x : EuclideanSpace ℝ (Fin k)),
      x ∈ Q n m → n' ≤ n →
      x ∈ Q n' (fun i => ⌊x i * (2 : ℝ) ^ n'⌋) := fun n n' m x _ _ i => by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n' := by positivity
    constructor
    · exact (div_le_iff₀ h2pos).mpr (Int.floor_le _)
    · exact (lt_div_iff₀ h2pos).mpr (Int.lt_floor_add_one _)
  let minCube : Set idx :=
    {p | Q p.1 p.2 ⊆ U ∧ ∀ n' < p.1, ∀ m', ¬ (Q p.1 p.2 ⊆ Q n' m' ∧ Q n' m' ⊆ U)}
  have hmin_disj : Pairwise fun p₁ p₂ : minCube => Disjoint (Q p₁.1.1 p₁.1.2) (Q p₂.1.1 p₂.1.2) := by
    intro ⟨⟨n₁, m₁⟩, hp1⟩ ⟨⟨n₂, m₂⟩, hp2⟩ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hnest : ∀ {a b : ℕ} {ma mb : Fin k → ℤ}, a ≤ b →
        x ∈ Q a ma → x ∈ Q b mb → Q b mb ⊆ Q a ma := by
      intro a b ma mb hab hxa hxb y hy i
      have h2a : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
      have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ a * (2 : ℝ) ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hab]
      let r : ℕ := 2 ^ (b - a)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hmul_eq : (2 : ℝ) ^ b = (2 : ℝ) ^ a * (r : ℝ) := by
        simpa [r] using hpow
      have hma_lo : (ma i : ℝ) * (r : ℝ) < (mb i : ℝ) + 1 := by
        have h1 : (ma i : ℝ) / (2 : ℝ) ^ a < ((mb i : ℝ) + 1) / (2 : ℝ) ^ b :=
          (hxa i).1.trans_lt (hxb i).2
        rw [hmul_eq, div_lt_div_iff₀ h2a (mul_pos h2a hr_pos)] at h1
        have h1' : (ma i : ℝ) * (r : ℝ) * (2 : ℝ) ^ a < ((mb i : ℝ) + 1) * (2 : ℝ) ^ a := by linarith
        exact lt_of_mul_lt_mul_right h1' h2a.le
      have hma_hi : (mb i : ℝ) < ((ma i : ℝ) + 1) * (r : ℝ) := by
        have h1 : (mb i : ℝ) / (2 : ℝ) ^ b < ((ma i : ℝ) + 1) / (2 : ℝ) ^ a :=
          (hxb i).1.trans_lt (hxa i).2
        rw [hmul_eq, div_lt_div_iff₀ (mul_pos h2a hr_pos) h2a] at h1
        have h1' : (mb i : ℝ) * (2 : ℝ) ^ a < ((ma i : ℝ) + 1) * (r : ℝ) * (2 : ℝ) ^ a := by linarith
        exact lt_of_mul_lt_mul_right h1' h2a.le
      have hma_le_int : ma i * (r : ℤ) ≤ mb i := by
        have hlt : (ma i * (r : ℤ) : ℤ) < mb i + 1 := by exact_mod_cast hma_lo
        omega
      have hmb_le_int : mb i + 1 ≤ (ma i + 1) * (r : ℤ) := by
        have hlt : mb i < (ma i + 1) * (r : ℤ) := by exact_mod_cast hma_hi
        omega
      have hma_le : (ma i : ℝ) * (r : ℝ) ≤ (mb i : ℝ) := by exact_mod_cast hma_le_int
      have hmb_le : (mb i : ℝ) + 1 ≤ ((ma i : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hmb_le_int
      constructor
      · have h1 : (ma i : ℝ) / (2 : ℝ) ^ a ≤ (mb i : ℝ) / (2 : ℝ) ^ b := by
          rw [hmul_eq, div_le_div_iff₀ h2a (mul_pos h2a hr_pos)]
          nlinarith [h2a]
        exact h1.trans (hy i).1
      · have h2 : ((mb i : ℝ) + 1) / (2 : ℝ) ^ b ≤ ((ma i : ℝ) + 1) / (2 : ℝ) ^ a := by
          rw [hmul_eq, div_le_div_iff₀ (mul_pos h2a hr_pos) h2a]
          nlinarith [h2a]
        exact (hy i).2.trans_le h2
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact hp2.2 n₁ hlt m₁ ⟨hnest hlt.le hx1 hx2, hp1.1⟩
    · apply hne
      apply Subtype.ext
      dsimp only
      refine Prod.ext rfl (funext fun i => ?_)
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
      have h1 : (m₁ i : ℝ) < (m₂ i : ℝ) + 1 := by
        have := (hx1 i).1.trans_lt (hx2 i).2
        exact (div_lt_div_iff_of_pos_right h2).mp this
      have h2' : (m₂ i : ℝ) < (m₁ i : ℝ) + 1 := by
        have := (hx2 i).1.trans_lt (hx1 i).2
        exact (div_lt_div_iff_of_pos_right h2).mp this
      have h1z : m₁ i < m₂ i + 1 := by exact_mod_cast h1
      have h2z : m₂ i < m₁ i + 1 := by exact_mod_cast h2'
      change m₁ i = m₂ i
      omega
    · exact hp1.2 n₂ hgt m₂ ⟨hnest hgt.le hx2 hx1, hp2.1⟩
  have hmin_cov : U ⊆ ⋃ p : minCube, Q p.1.1 p.1.2 := by
    intro x hxU
    have hex_n : ∃ n : ℕ, ∃ m : Fin k → ℤ, x ∈ Q n m ∧ Q n m ⊆ U := by
      rcases Metric.isOpen_iff.mp hU_open x hxU with ⟨ρ, hρ_pos, hρ⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt k / ρ)
      have hn_lt : Real.sqrt k / (2 : ℝ) ^ n < ρ := by
        have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
          have : n < 2 ^ n := Nat.lt_two_pow_self
          exact_mod_cast this
        have hgt : Real.sqrt k / ρ < (2 : ℝ) ^ n := hn.trans h2n
        have hmul := (div_lt_iff₀ hρ_pos).mp hgt
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (by linarith)
      let m : Fin k → ℤ := fun i => ⌊x i * (2 : ℝ) ^ n⌋
      refine ⟨n, m, hQ_parent n n m x (fun i => ⟨?_, ?_⟩) le_rfl, fun y hy => hρ ?_⟩
      · exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (Int.floor_le _)
      · exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (Int.lt_floor_add_one _)
      · rw [Metric.mem_ball, PiLp.dist_eq_of_L2]
        have hsum : ∑ i : Fin k, dist (y i) (x i) ^ 2 < (k : ℝ) * (1 / (2 : ℝ) ^ n) ^ 2 := by
          have hkpos : 0 < k := Nat.pos_of_ne_zero hk
          have hterm : ∀ i : Fin k, dist (y i) (x i) ^ 2 < (1 / (2 : ℝ) ^ n) ^ 2 := by
            intro i
            have hxi_lo : (m i : ℝ) / (2 : ℝ) ^ n ≤ x i :=
              (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (Int.floor_le _)
            have hxi_hi : x i < ((m i : ℝ) + 1) / (2 : ℝ) ^ n :=
              (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (Int.lt_floor_add_one _)
            have hyi := hy i
            have hsub : ((m i : ℝ) + 1) / (2 : ℝ) ^ n - (m i : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by ring
            have hlt : |y i - x i| < 1 / (2 : ℝ) ^ n := abs_lt.mpr ⟨by linarith, by linarith⟩
            have hlt' : dist (y i) (x i) < 1 / (2 : ℝ) ^ n := by simpa [Real.dist_eq] using hlt
            exact pow_lt_pow_left₀ hlt' dist_nonneg (by norm_num)
          calc ∑ i : Fin k, dist (y i) (x i) ^ 2
              < ∑ _i : Fin k, (1 / (2 : ℝ) ^ n) ^ 2 :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
            _ = (k : ℝ) * (1 / (2 : ℝ) ^ n) ^ 2 := by simp
        have hsqrt : Real.sqrt (∑ i : Fin k, dist (y i) (x i) ^ 2) <
            Real.sqrt ((k : ℝ) * (1 / (2 : ℝ) ^ n) ^ 2) :=
          Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (by positivity),
          show Real.sqrt k * (1 / (2 : ℝ) ^ n) = Real.sqrt k / (2 : ℝ) ^ n by ring] at hsqrt
        simpa [Real.sqrt_eq_rpow] using hsqrt.trans hn_lt
    classical
    let n₀ := Nat.find hex_n
    obtain ⟨m₀, hxm₀, hm₀U⟩ := Nat.find_spec hex_n
    have hmem_min : (n₀, m₀) ∈ minCube := by
      refine ⟨hm₀U, fun n' hn' m' ⟨hsub, hm'U⟩ => ?_⟩
      exact Nat.find_min hex_n hn' ⟨m', hsub hxm₀, hm'U⟩
    exact Set.mem_iUnion.mpr ⟨⟨(n₀, m₀), hmem_min⟩, hxm₀⟩
  have hcount : Countable minCube := inferInstance
  have hvol_img : volume (f '' N) ≤ C_vol * volume U := by
    calc volume (f '' N)
        ≤ volume (f '' ⋃ p : minCube, Q p.1.1 p.1.2) :=
          measure_mono (Set.image_mono (hNU.trans hmin_cov))
      _ = volume (⋃ p : minCube, f '' Q p.1.1 p.1.2) := by rw [Set.image_iUnion]
      _ ≤ ∑' p : minCube, volume (f '' Q p.1.1 p.1.2) := measure_iUnion_le _
      _ ≤ ∑' p : minCube, C_vol * volume (Q p.1.1 p.1.2) := ENNReal.tsum_le_tsum fun p => hQ_img_vol p.1.1 p.1.2
      _ = C_vol * ∑' p : minCube, volume (Q p.1.1 p.1.2) := ENNReal.tsum_mul_left
      _ = C_vol * volume (⋃ p : minCube, Q p.1.1 p.1.2) := by
          rw [measure_iUnion hmin_disj (fun p => hQ_meas p.1.1 p.1.2)]
      _ ≤ C_vol * volume U := mul_le_mul_right (measure_mono (Set.iUnion_subset fun p => p.2.1)) C_vol
  calc volume (f '' N) ≤ C_vol * volume U := hvol_img
    _ ≤ C_vol * δ := mul_le_mul_right hU_lt.le C_vol
    _ ≤ (C_vol + 1) * ((ε : ENNReal) / (C_vol + 1)) :=
        mul_le_mul_left (le_self_add) _
    _ ≤ (ε : ENNReal) := ENNReal.mul_div_le
/-- Negation of an `IntegerChart` (flips the sign of `multiplicity`). -/
def IntegerChart.neg {X : Type*} [MetricSpace X] {k : ℕ} (C : IntegerChart X k) :
    IntegerChart X k where
  domain := C.domain
  borel := C.borel
  bounded := C.bounded
  param := C.param
  bilipschitz := C.bilipschitz
  multiplicity := fun z => -C.multiplicity z
  integrable := by
    have hEq : (fun z => ((-C.multiplicity z : ℤ) : ℝ)) = fun z => -(C.multiplicity z : ℝ) := by
      ext z; simp
    rw [hEq]
    exact C.integrable.neg
lemma IntegerChart.neg_action {X : Type*} [MetricSpace X] {k : ℕ} (C : IntegerChart X k) :
    ∀ b π, C.neg.action b π = -(C.action b π) := by
  classical
  intro b π
  by_cases hadm : AdmissibleTuple b π
  · simp only [IntegerChart.action, hadm, ↓reduceIte, IntegerChart.neg, Int.cast_neg, neg_mul,
      integral_neg]
    rfl
  · simp [IntegerChart.action, hadm]
/-- Restriction of an `IntegerChart` to a Borel subset `A ⊆ C.domain`. -/
def IntegerChart.restrict {X : Type*} [MetricSpace X] {k : ℕ} (C : IntegerChart X k)
    (A : Set (EuclideanSpace ℝ (Fin k))) (hA : MeasurableSet A) (hAsub : A ⊆ C.domain) :
    IntegerChart X k where
  domain := A
  borel := hA
  bounded := C.bounded.subset hAsub
  param := fun z => C.param ⟨z.1, hAsub z.2⟩
  bilipschitz := by
    rcases C.bilipschitz with ⟨L, U, hL, hU⟩
    exact ⟨L, U, LipschitzWith.of_dist_le_mul fun x y => hL.dist_le_mul ⟨x.1, hAsub x.2⟩ ⟨y.1, hAsub y.2⟩,
      AntilipschitzWith.of_le_mul_dist fun x y => hU.le_mul_dist ⟨x.1, hAsub x.2⟩ ⟨y.1, hAsub y.2⟩⟩
  multiplicity := C.multiplicity
  integrable := MeasureTheory.IntegrableOn.mono_set C.integrable hAsub
/-- For any `IntegerChart C` and Lipschitz `π : Fin k → X → ℝ` with uniform Lipschitz constant `K`
and `L`-Lipschitz `C.param`, the Jacobian `C.jacobian π z` is a.e. strongly measurable on `C.domain`,
bounded a.e. by `k! * (K * L)^k`, and agrees a.e. with `(C.restrict A ...).jacobian π z` on any
Borel `A ⊆ C.domain`. -/
lemma integerChart_jacobian_ae_props {X : Type*} [MetricSpace X] {k : ℕ}
    (C : IntegerChart X k) {L : NNReal} (hL : LipschitzWith L C.param)
    {π : Fin k → X → ℝ} {K : NNReal} (hπ : ∀ i, LipschitzWith K (π i)) :
    (∀ᵐ z ∂(volume.restrict C.domain), |C.jacobian π z| ≤ (Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k) ∧
    (∀ (A : Set (EuclideanSpace ℝ (Fin k))) (hA : MeasurableSet A) (hAsub : A ⊆ C.domain),
      ∀ᵐ z ∂(volume.restrict A), (C.restrict A hA hAsub).jacobian π z = C.jacobian π z) ∧
    AEStronglyMeasurable (fun z => C.jacobian π z) (volume.restrict C.domain) := by
  classical
  have hlip_on : ∀ i : Fin k, LipschitzOnWith (K * L) (C.scalar (π i)) C.domain := fun i => by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [IntegerChart.scalar, hx, hy, ↓reduceDIte, NNReal.coe_mul]
    calc dist (π i (C.param ⟨x, hx⟩)) (π i (C.param ⟨y, hy⟩))
        ≤ (K : ℝ) * dist (C.param ⟨x, hx⟩) (C.param ⟨y, hy⟩) := (hπ i).dist_le_mul _ _
      _ ≤ (K : ℝ) * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hL.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩) K.coe_nonneg
      _ = (K : ℝ) * (L : ℝ) * dist x y := by ring
  choose g hg_lip hg_eq using fun i => mcshane_extend (hlip_on i)
  have hrad_all : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      ∀ i : Fin k, DifferentiableAt ℝ (g i) z := by
    rw [ae_all_iff]
    exact fun i => rademacher_ae_differentiableAt (hg_lip i)
  have hrad_dom : ∀ᵐ z ∂(volume.restrict C.domain), ∀ i : Fin k, DifferentiableAt ℝ (g i) z :=
    ae_restrict_of_ae hrad_all
  have huniq_dom : ∀ᵐ z ∂(volume.restrict C.domain), UniqueDiffWithinAt ℝ C.domain z :=
    ae_uniqueDiffWithinAt C.borel
  have hself_dom : ∀ᵐ z ∂(volume.restrict C.domain), z ∈ C.domain :=
    ae_restrict_mem C.borel
  have hfderiv_eq_dom : ∀ᵐ z ∂(volume.restrict C.domain),
      ∀ i : Fin k, fderivWithin ℝ (C.scalar (π i)) C.domain z = fderiv ℝ (g i) z := by
    filter_upwards [hrad_dom, huniq_dom, hself_dom] with z hdiff huniq hz i
    have h1 : HasFDerivWithinAt (g i) (fderiv ℝ (g i) z) C.domain z :=
      (hdiff i).hasFDerivAt.hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (C.scalar (π i)) (fderiv ℝ (g i) z) C.domain z :=
      h1.congr (fun y hy => (hg_eq i y hy).symm) (hg_eq i z hz).symm
    exact h2.fderivWithin huniq
  have hbound_g : ∀ (i : Fin k) (z : EuclideanSpace ℝ (Fin k)) (j : Fin k),
      DifferentiableAt ℝ (g i) z →
      |(fderiv ℝ (g i) z) (EuclideanSpace.single j (1 : ℝ))| ≤ (K : ℝ) * (L : ℝ) := by
    intro i z j hdiff
    have hnorm_single : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      have hsum : ∑ l : Fin k, ‖(EuclideanSpace.single j (1 : ℝ)) l‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [EuclideanSpace.single]
        · intro l _ hlj; simp [EuclideanSpace.single, hlj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum]; norm_num
    have hle_op : |(fderiv ℝ (g i) z) (EuclideanSpace.single j (1 : ℝ))| ≤
        ‖fderiv ℝ (g i) z‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (fderiv ℝ (g i) z).le_opNorm _
    rw [hnorm_single, mul_one] at hle_op
    have hnorm_le : ‖fderiv ℝ (g i) z‖ ≤ ((K * L : NNReal) : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun w => ?_
      have hhas := hdiff.hasFDerivAt
      have hdir : HasDerivAt (fun t : ℝ => g i (z + t • w)) ((fderiv ℝ (g i) z) w) 0 := by
        have h1 : HasFDerivAt (fun t : ℝ => z + t • w) ((ContinuousLinearMap.id ℝ ℝ).smulRight w) (0 : ℝ) := by
          have hadd : HasFDerivAt (fun t : ℝ => z + t • w)
              (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight w) (0 : ℝ) :=
            (hasFDerivAt_const z (0 : ℝ)).add ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const w)
          rwa [zero_add] at hadd
        have hcomp := (by simpa using hhas : HasFDerivAt (g i) (fderiv ℝ (g i) z) (z + (0 : ℝ) • w)).comp (0 : ℝ) h1
        have h2 : HasDerivAt (fun t : ℝ => g i (z + t • w))
            ((fderiv ℝ (g i) z).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight w) 1) 0 := hcomp.hasDerivAt
        simpa [ContinuousLinearMap.comp_apply] using h2
      have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hdir).norm
      have hres : ‖(fderiv ℝ (g i) z) w‖ ≤ ((K * L : NNReal) : ℝ) * ‖w‖ := by
        refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => ?_)
        rw [zero_add, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
        have hlip := (hg_lip i).dist_le_mul (z + t • w) z
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
        have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
        calc |t|⁻¹ * |g i (z + t • w) - g i z|
            ≤ |t|⁻¹ * (((K * L : NNReal) : ℝ) * (|t| * ‖w‖)) := mul_le_mul_of_nonneg_left hlip (by positivity)
          _ = ((K * L : NNReal) : ℝ) * ‖w‖ := by field_simp [ht0]
      exact hres
    exact hle_op.trans hnorm_le
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hfderiv_eq_dom, hrad_dom] with z heq hdiff
    unfold IntegerChart.jacobian
    let M : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j => (fderivWithin ℝ (C.scalar (π i)) C.domain z) (EuclideanSpace.single j 1)
    change |Matrix.det M| ≤ (Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k
    rw [Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin k), ((K : ℝ) * (L : ℝ)) ^ k := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [Units.smul_def, zsmul_eq_mul, abs_mul,
            show |(Equiv.Perm.sign σ : ℝ)| = 1 by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
            one_mul, Finset.abs_prod]
          calc ∏ i : Fin k, |M (σ i) i|
              ≤ ∏ _i : Fin k, ((K : ℝ) * (L : ℝ)) := by
                gcongr with i _
                change |(fderivWithin ℝ (C.scalar (π (σ i))) C.domain z) (EuclideanSpace.single i 1)| ≤ _
                rw [heq (σ i)]
                exact hbound_g (σ i) z i (hdiff (σ i))
            _ = ((K : ℝ) * (L : ℝ)) ^ k := by simp
      _ = (Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k := by
          simp [Fintype.card_perm, Fintype.card_fin]
  · intro A hA hAsub
    have huniq_A : ∀ᵐ z ∂(volume.restrict A), UniqueDiffWithinAt ℝ A z := ae_uniqueDiffWithinAt hA
    have hself_A : ∀ᵐ z ∂(volume.restrict A), z ∈ A := ae_restrict_mem hA
    have hdom_A : ∀ᵐ z ∂(volume.restrict A),
        ∀ i : Fin k, fderivWithin ℝ (C.scalar (π i)) C.domain z = fderiv ℝ (g i) z :=
      ae_restrict_of_ae_restrict_of_subset hAsub hfderiv_eq_dom
    have hrad_A : ∀ᵐ z ∂(volume.restrict A), ∀ i : Fin k, DifferentiableAt ℝ (g i) z :=
      ae_restrict_of_ae hrad_all
    filter_upwards [huniq_A, hself_A, hdom_A, hrad_A] with z huniqA hzA heqDom hdiff
    unfold IntegerChart.jacobian
    congr 1; ext i j
    have h1 : HasFDerivWithinAt (g i) (fderiv ℝ (g i) z) A z :=
      (hdiff i).hasFDerivAt.hasFDerivWithinAt
    have h2 : HasFDerivWithinAt ((C.restrict A hA hAsub).scalar (π i)) (fderiv ℝ (g i) z) A z :=
      h1.congr (fun y hy => by
        have hsc : (C.restrict A hA hAsub).scalar (π i) y = C.scalar (π i) y := by
          simp only [IntegerChart.scalar, IntegerChart.restrict, hy, hAsub hy, ↓reduceDIte]
        rw [hsc]; exact (hg_eq i y (hAsub hy)).symm)
        (by
          have hsc : (C.restrict A hA hAsub).scalar (π i) z = C.scalar (π i) z := by
            simp only [IntegerChart.scalar, IntegerChart.restrict, hzA, hAsub hzA, ↓reduceDIte]
          rw [hsc]; exact (hg_eq i z (hAsub hzA)).symm)
    change (fderivWithin ℝ ((C.restrict A hA hAsub).scalar (π i)) A z) (EuclideanSpace.single j 1) =
      (fderivWithin ℝ (C.scalar (π i)) C.domain z) (EuclideanSpace.single j 1)
    rw [h2.fderivWithin huniqA, heqDom i]
  · -- Measurability of `C.jacobian π` on `C.domain`: a.e. equal to `Matrix.det (fun i j => fderiv ℝ (g i) z (e_j))`,
    have hmeas_entry : ∀ i j : Fin k,
        AEStronglyMeasurable (fun z => (fderiv ℝ (g i) z) (EuclideanSpace.single j (1 : ℝ)))
          (volume.restrict C.domain) := fun i j => by
      have hlim : ∀ᵐ z ∂(volume.restrict C.domain),
          Tendsto (fun n : ℕ =>
            (g i (z + (1 / ((n : ℝ) + 1)) • EuclideanSpace.single j (1 : ℝ)) - g i z) /
              (1 / ((n : ℝ) + 1))) atTop
            (nhds ((fderiv ℝ (g i) z) (EuclideanSpace.single j (1 : ℝ)))) := by
        filter_upwards [hrad_dom] with z hdiff
        have h1 : HasFDerivAt (fun t : ℝ => z + t • EuclideanSpace.single j (1 : ℝ))
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))) (0 : ℝ) := by
          have hadd : HasFDerivAt (fun t : ℝ => z + t • EuclideanSpace.single j (1 : ℝ))
              (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))) (0 : ℝ) :=
            (hasFDerivAt_const z (0 : ℝ)).add ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const _)
          rwa [zero_add] at hadd
        have hcomp := (by simpa using (hdiff i).hasFDerivAt :
          HasFDerivAt (g i) (fderiv ℝ (g i) z) (z + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))).comp (0 : ℝ) h1
        have hdir : HasDerivAt (fun t : ℝ => g i (z + t • EuclideanSpace.single j (1 : ℝ)))
            ((fderiv ℝ (g i) z) (EuclideanSpace.single j (1 : ℝ))) 0 := by
          have h2 : HasDerivAt (fun t : ℝ => g i (z + t • EuclideanSpace.single j (1 : ℝ)))
              ((fderiv ℝ (g i) z).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))) 1) 0 :=
            hcomp.hasDerivAt
          simpa [ContinuousLinearMap.comp_apply] using h2
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdir
        have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhdsWithin 0 ({0}ᶜ)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Eventually.of_forall fun n => ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))⟩
        refine (hslope.comp hseq).congr fun n => ?_
        simp [smul_eq_mul, inv_mul_eq_div]
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hlim
      exact ((((hg_lip i).continuous.comp (continuous_id.add continuous_const)).sub
        (hg_lip i).continuous).div_const _).aestronglyMeasurable
    have hmeas_det : AEStronglyMeasurable
        (fun z => Matrix.det (Matrix.of fun i j : Fin k => (fderiv ℝ (g i) z) (EuclideanSpace.single j (1 : ℝ))))
        (volume.restrict C.domain) := by
      have hdet_eq : (fun z => Matrix.det (Matrix.of fun i j : Fin k => (fderiv ℝ (g i) z) (EuclideanSpace.single j (1 : ℝ)))) =
          fun z => ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
            ∏ i : Fin k, (fderiv ℝ (g (σ i)) z) (EuclideanSpace.single i (1 : ℝ)) := by
        ext z; rw [Matrix.det_apply]; rfl
      rw [hdet_eq]
      have hsum := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Equiv.Perm (Fin k)))
        fun σ _ => by
          have hprod : AEStronglyMeasurable
              (fun z => ∏ i : Fin k, (fderiv ℝ (g (σ i)) z) (EuclideanSpace.single i (1 : ℝ)))
              (volume.restrict C.domain) :=
            (Finset.aestronglyMeasurable_prod Finset.univ fun i _ => hmeas_entry (σ i) i).congr
              (Eventually.of_forall fun z => by simp [Finset.prod_apply])
          exact hprod.const_smul (Equiv.Perm.sign σ)
      refine hsum.congr (Eventually.of_forall fun z => ?_)
      simp [Finset.sum_apply]
    refine hmeas_det.congr ?_
    filter_upwards [hfderiv_eq_dom] with z heq
    unfold IntegerChart.jacobian
    congr 1; ext i j
    change (fderiv ℝ (g i) z) (EuclideanSpace.single j 1) =
      (fderivWithin ℝ (C.scalar (π i)) C.domain z) (EuclideanSpace.single j 1)
    rw [heq i]
/-- Product of two `BoundedLip` functions is `BoundedLip`. -/
lemma boundedLip_mul {X : Type*} [MetricSpace X] {b₁ b₂ : X → ℝ}
    (h₁ : BoundedLip b₁) (h₂ : BoundedLip b₂) :
    BoundedLip (fun x => b₁ x * b₂ x) := by
  rcases h₁ with ⟨⟨K₁, hK₁⟩, M₁, hM₁⟩
  rcases h₂ with ⟨⟨K₂, hK₂⟩, M₂, hM₂⟩
  let B₁ : ℝ := max M₁ 0
  let B₂ : ℝ := max M₂ 0
  refine ⟨⟨⟨B₂, le_max_right _ _⟩ * K₁ + ⟨B₁, le_max_right _ _⟩ * K₂,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩, B₁ * B₂, fun x => ?_⟩
  · have h1 : |b₁ x - b₁ y| ≤ (K₁ : ℝ) * dist x y := by simpa [Real.dist_eq] using hK₁.dist_le_mul x y
    have h2 : |b₂ x - b₂ y| ≤ (K₂ : ℝ) * dist x y := by simpa [Real.dist_eq] using hK₂.dist_le_mul x y
    have hb1 : |b₁ x| ≤ B₁ := (hM₁ x).trans (le_max_left _ _)
    have hb2 : |b₂ y| ≤ B₂ := (hM₂ y).trans (le_max_left _ _)
    rw [Real.dist_eq]
    have hsplit : b₁ x * b₂ x - b₁ y * b₂ y = (b₁ x - b₁ y) * b₂ y + b₁ x * (b₂ x - b₂ y) := by ring
    rw [hsplit]
    calc |(b₁ x - b₁ y) * b₂ y + b₁ x * (b₂ x - b₂ y)|
        ≤ |(b₁ x - b₁ y) * b₂ y| + |b₁ x * (b₂ x - b₂ y)| := abs_add_le _ _
      _ = |b₁ x - b₁ y| * |b₂ y| + |b₁ x| * |b₂ x - b₂ y| := by rw [abs_mul, abs_mul]
      _ ≤ ((K₁ : ℝ) * dist x y) * B₂ + B₁ * ((K₂ : ℝ) * dist x y) :=
          add_le_add (mul_le_mul h1 hb2 (abs_nonneg _) (mul_nonneg K₁.coe_nonneg dist_nonneg))
            (mul_le_mul hb1 h2 (abs_nonneg _) (le_max_right _ _))
      _ = ((⟨B₂, le_max_right _ _⟩ * K₁ + ⟨B₁, le_max_right _ _⟩ * K₂ : NNReal) : ℝ) * dist x y := by
          change ((K₁ : ℝ) * dist x y) * B₂ + B₁ * ((K₂ : ℝ) * dist x y) = (B₂ * (K₁ : ℝ) + B₁ * (K₂ : ℝ)) * dist x y
          ring
  · rw [abs_mul]
    exact mul_le_mul ((hM₁ x).trans (le_max_left _ _)) ((hM₂ x).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
/-- For a closed set `F ⊆ X` in a metric space, the cutoff functions
`g_n x = max 0 (1 - n * infDist x F)` are `BoundedLip`, satisfy `0 ≤ g_n ≤ 1`, and converge
pointwise everywhere to `F.indicator 1`. -/
lemma closed_indicator_approx_lip {X : Type*} [MetricSpace X] {F : Set X} (hF : IsClosed F) :
    ∃ g : ℕ → X → ℝ,
      (∀ n, BoundedLip (g n)) ∧
      (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (nhds (F.indicator (fun _ => (1 : ℝ)) x))) := by
  by_cases hFne : F.Nonempty
  · let g : ℕ → X → ℝ := fun n x => max 0 (1 - (n : ℝ) * Metric.infDist x F)
    refine ⟨g, fun n => ?_, fun n x => ?_, fun x => ?_⟩
    · refine ⟨⟨(n : NNReal), LipschitzWith.of_dist_le_mul fun x y => ?_⟩, 1, fun x => ?_⟩
      · have hinf : |Metric.infDist x F - Metric.infDist y F| ≤ dist x y := by
          simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt F).dist_le_mul x y
        rw [Real.dist_eq]
        have hmax : |max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist x F) -
            max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist y F)| ≤
            |(1 - (n : ℝ) * Metric.infDist x F) - (1 - (n : ℝ) * Metric.infDist y F)| := by
          rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
          exact abs_max_sub_max_le_abs _ _ _
        have hdiff : |(1 - (n : ℝ) * Metric.infDist x F) - (1 - (n : ℝ) * Metric.infDist y F)| =
            (n : ℝ) * |Metric.infDist x F - Metric.infDist y F| := by
          rw [show (1 - (n : ℝ) * Metric.infDist x F) - (1 - (n : ℝ) * Metric.infDist y F) =
              -((n : ℝ) * (Metric.infDist x F - Metric.infDist y F)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact hmax.trans (hdiff.le.trans (mul_le_mul_of_nonneg_left hinf (Nat.cast_nonneg n)))
      · have h0 : 0 ≤ g n x := le_max_left _ _
        have h1 : g n x ≤ 1 := max_le zero_le_one (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Metric.infDist_nonneg (x := x) (s := F))])
        rw [abs_of_nonneg h0]; exact h1
    · exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Metric.infDist_nonneg (x := x) (s := F))])⟩
    · by_cases hx : x ∈ F
      · rw [Set.indicator_of_mem hx]
        have h0 : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem hx
        simp [g, h0]
      · rw [Set.indicator_of_notMem hx]
        have hpos : 0 < Metric.infDist x F :=
          lt_of_le_of_ne Metric.infDist_nonneg fun heq => hx ((hF.mem_iff_infDist_zero hFne).mpr heq.symm)
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hge : 1 ≤ (n : ℝ) * Metric.infDist x F := by
          have h1 : 1 / Metric.infDist x F < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
          have := (div_lt_iff₀ hpos).mp h1; linarith
        dsimp [g]
        symm
        exact max_eq_left (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hFne
    subst hFne
    exact ⟨fun _ _ => 0, fun _ => ⟨⟨0, LipschitzWith.const' 0⟩, 0, fun _ => by simp⟩,
      fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp⟩
/-- Restriction of an `IntegerChart` whose action is a metric current to a Borel subset `A ⊆ C.domain`
is again a metric current, controlled by `μ.restrict (C.param '' A)` whenever `C.action` is controlled
by `μ`. -/
lemma integerChart_restrict_current_and_controls {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (C : IntegerChart X k) (hC_curr : IsMetricCurrent C.action)
    (A : Set (EuclideanSpace ℝ (Fin k))) (hA : MeasurableSet A) (hAsub : A ⊆ C.domain) :
    let B : Set X := C.param '' {z : C.domain | z.1 ∈ A}
    MeasurableSet B ∧
    IsMetricCurrent (C.restrict A hA hAsub).action ∧
    (∀ μ : Measure X, IsFiniteMeasure μ → CurrentControls C.action μ →
      CurrentControls (C.restrict A hA hAsub).action (μ.restrict B)) := by
  classical
  rcases C.bilipschitz with ⟨L, U, hL, hU⟩
  obtain ⟨ext, hL_ext, hU_ext, hext_eq, hmeas_emb, hB_meas⟩ :=
    bilipschitz_closed_extension hL hU
  let B : Set X := C.param '' {z : C.domain | z.1 ∈ A}
  have hB : MeasurableSet B := hB_meas A hA hAsub
  have hrest_eq : ∀ b π, AdmissibleTuple b π →
      (C.restrict A hA hAsub).action b π =
        ∫ z in A, (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z := by
    intro b π hadm
    simp only [IntegerChart.action, hadm, ↓reduceIte]
    have hK_all : ∃ K : NNReal, ∀ i : Fin k, LipschitzWith K (π i) := by
      choose K_of hK_of using hadm.2
      refine ⟨Finset.univ.sup K_of, fun i => (hK_of i).weaken (Finset.le_sup (Finset.mem_univ i))⟩
    rcases hK_all with ⟨K, hK⟩
    have hjac := (integerChart_jacobian_ae_props C hL hK).2.1 A hA hAsub
    refine setIntegral_congr_ae hA ?_
    filter_upwards [ae_restrict_iff' hA |>.mp hjac] with z hz hzA
    change z ∈ A at hzA
    have hsc : (C.restrict A hA hAsub).scalar b z = C.scalar b z := by
      simp only [IntegerChart.scalar, IntegerChart.restrict, hzA, hAsub hzA, ↓reduceDIte]
    rw [hsc, hz hzA]
    rfl
  have hint_dom : ∀ b π (K : NNReal), BoundedLip b → (∀ i : Fin k, LipschitzWith K (π i)) →
      Integrable (fun z => (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z)
        (volume.restrict C.domain) := by
    intro b π K hb hπ
    rcases hb.2 with ⟨M, hM⟩
    have hprops := integerChart_jacobian_ae_props C hL hπ
    have hmeas_b : AEStronglyMeasurable (C.scalar b) (volume.restrict C.domain) := by
      rcases hb.1 with ⟨Kb, hKb⟩
      have hlip_b : LipschitzOnWith (Kb * L) (C.scalar b) C.domain :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
          simp only [IntegerChart.scalar, hx, hy, ↓reduceDIte, NNReal.coe_mul]
          calc dist (b (C.param ⟨x, hx⟩)) (b (C.param ⟨y, hy⟩))
              ≤ (Kb : ℝ) * dist (C.param ⟨x, hx⟩) (C.param ⟨y, hy⟩) := hKb.dist_le_mul _ _
            _ ≤ (Kb : ℝ) * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hL.dist_le_mul _ _) Kb.coe_nonneg
            _ = (Kb : ℝ) * (L : ℝ) * dist x y := by ring
      obtain ⟨gb, hgb_lip, hgb_eq⟩ := mcshane_extend hlip_b
      refine hgb_lip.continuous.aestronglyMeasurable.restrict.congr ?_
      filter_upwards [ae_restrict_mem C.borel] with z hz
      exact hgb_eq z hz
    have hmeas : AEStronglyMeasurable
        (fun z => (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z) (volume.restrict C.domain) :=
      (C.integrable.aestronglyMeasurable.mul hmeas_b).mul hprops.2.2
    let Cbd : ℝ := max M 0 * ((Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k)
    refine (C.integrable.norm.const_mul Cbd).mono' hmeas ?_
    filter_upwards [hprops.1, ae_restrict_mem C.borel] with z hjac hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    have hb_le : |C.scalar b z| ≤ max M 0 := by
      simp only [IntegerChart.scalar, hz, ↓reduceDIte]
      exact (hM _).trans (le_max_left _ _)
    have h1 : |C.scalar b z| * |C.jacobian π z| ≤ Cbd :=
      mul_le_mul hb_le hjac (abs_nonneg _) (le_max_right _ _)
    calc |(C.multiplicity z : ℝ)| * |C.scalar b z| * |C.jacobian π z|
        = (|C.scalar b z| * |C.jacobian π z|) * |(C.multiplicity z : ℝ)| := by ring
      _ ≤ Cbd * |(C.multiplicity z : ℝ)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  let m_meas : EuclideanSpace ℝ (Fin k) → ℝ :=
    C.integrable.aestronglyMeasurable.norm.mk _
  have hm_meas : Measurable m_meas :=
    C.integrable.aestronglyMeasurable.norm.stronglyMeasurable_mk.measurable
  have hm_ae : (fun z => |(C.multiplicity z : ℝ)|) =ᵐ[volume.restrict C.domain] m_meas := by
    have h := C.integrable.aestronglyMeasurable.norm.ae_eq_mk
    filter_upwards [h] with z hz
    simpa [m_meas, Real.norm_eq_abs] using hz
  let ν_E : Measure (EuclideanSpace ℝ (Fin k)) :=
    (volume.restrict C.domain).withDensity (fun z => ENNReal.ofReal (m_meas z))
  have hν_E_fin : IsFiniteMeasure ν_E := by
    refine ⟨?_⟩
    have hlt := C.integrable.2
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have heq : ∫⁻ z in C.domain, ENNReal.ofReal (m_meas z) =
        ∫⁻ z in C.domain, ‖(C.multiplicity z : ℝ)‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hm_ae] with z hz
      rw [← hz, Real.enorm_eq_ofReal_abs]
    rw [heq]
    exact hlt
  have hex_approx : ∀ (μ : Measure X), IsFiniteMeasure μ → ∀ ε > 0,
      ∃ g : X → ℝ, BoundedLip g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
        (∫ x, |B.indicator (fun _ => (1 : ℝ)) x - g x| ∂μ) < ε ∧
        (∫ z in C.domain, |(C.multiplicity z : ℝ)| *
          |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z|) < ε := by
    intro μ hμ_fin ε hε
    by_cases hdom_ne : C.domain.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hdom_ne
      let x₀ : X := C.param ⟨z₀, hz₀⟩
      let ext_all : EuclideanSpace ℝ (Fin k) → X := fun z =>
        if hz : z ∈ closure C.domain then ext ⟨z, hz⟩ else x₀
      have hext_all_meas : Measurable ext_all := by
        refine Measurable.dite ?_ measurable_const isClosed_closure.measurableSet
        exact hL_ext.continuous.measurable
      let μ_C' : Measure X := ν_E.map ext_all
      have hμC'_fin : IsFiniteMeasure μ_C' := by
        refine ⟨?_⟩
        rw [Measure.map_apply hext_all_meas MeasurableSet.univ, Set.preimage_univ]
        exact hν_E_fin.measure_univ_lt_top
      let μ_tot : Measure X := μ + μ_C'
      have hμtot_fin : IsFiniteMeasure μ_tot := inferInstance
      have hε2 : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
      obtain ⟨F, hFB, hF_cl, hF_diff⟩ :=
        hB.exists_isClosed_sdiff_lt (μ := μ_tot) (measure_ne_top μ_tot B) hε2.ne'
      obtain ⟨g_seq, hg_lip, hg_01, hg_lim⟩ := closed_indicator_approx_lip hF_cl
      have hlim_tot : Tendsto (fun n => ∫ x, |F.indicator (fun _ => (1 : ℝ)) x - g_seq n x| ∂μ_tot)
          atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∫ _x : X, (0 : ℝ) ∂μ_tot := by simp
        rw [h0]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
        · intro n
          have h1 : Measurable (F.indicator (fun _ => (1 : ℝ))) :=
            measurable_const.indicator hF_cl.measurableSet
          have h2 : Continuous (g_seq n) := by rcases (hg_lip n).1 with ⟨K, hK⟩; exact hK.continuous
          exact (continuous_abs.measurable.comp (h1.sub h2.measurable)).aestronglyMeasurable
        · intro n
          refine Eventually.of_forall fun x => ?_
          rw [Real.norm_eq_abs, abs_abs]
          have h01 := hg_01 n x
          by_cases hxF : x ∈ F
          · rw [Set.indicator_of_mem hxF, abs_of_nonneg (by linarith)]; linarith
          · rw [Set.indicator_of_notMem hxF, zero_sub, abs_neg, abs_of_nonneg h01.1]; exact h01.2
        · refine Eventually.of_forall fun x => ?_
          have hsub := (tendsto_const_nhds (x := F.indicator (fun _ => (1 : ℝ)) x)).sub (hg_lim x)
          simpa using hsub.abs
      obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim_tot (ε / 2) (half_pos hε)).exists
      have hn' : ∫ x, |F.indicator (fun _ => (1 : ℝ)) x - g_seq n x| ∂μ_tot < ε / 2 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hn
        exact hn
      have hint_BF : ∫ x, |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x| ∂μ_tot < ε := by
        have htri : ∀ x, |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x| ≤
            (B \ F).indicator (fun _ => (1 : ℝ)) x + |F.indicator (fun _ => (1 : ℝ)) x - g_seq n x| := by
          intro x
          have hsplit : B.indicator (fun _ => (1 : ℝ)) x - F.indicator (fun _ => (1 : ℝ)) x =
              (B \ F).indicator (fun _ => (1 : ℝ)) x := by
            by_cases hxF : x ∈ F
            · rw [Set.indicator_of_mem (hFB hxF), Set.indicator_of_mem hxF,
                Set.indicator_of_notMem (fun h => h.2 hxF), sub_self]
            · by_cases hxB : x ∈ B
              · rw [Set.indicator_of_mem hxB, Set.indicator_of_notMem hxF,
                  Set.indicator_of_mem (Set.mem_sdiff_of_mem hxB hxF), sub_zero]
              · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxF,
                  Set.indicator_of_notMem (fun h => hxB h.1), sub_self]
          have h1 := abs_sub_le (B.indicator (fun _ => (1 : ℝ)) x) (F.indicator (fun _ => (1 : ℝ)) x) (g_seq n x)
          rw [hsplit] at h1
          have hnn : 0 ≤ (B \ F).indicator (fun _ => (1 : ℝ)) x :=
            Set.indicator_nonneg (fun _ _ => zero_le_one) x
          rw [abs_of_nonneg hnn] at h1
          exact h1
        have hcont_g : Continuous (g_seq n) := by rcases (hg_lip n).1 with ⟨K, hK⟩; exact hK.continuous
        have hint1 : Integrable (fun x => |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x|) μ_tot := by
          refine (integrable_const (1 : ℝ)).mono'
            (continuous_abs.measurable.comp ((measurable_const.indicator hB).sub hcont_g.measurable)).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_abs]
          have h01 := hg_01 n x
          by_cases hxB : x ∈ B
          · rw [Set.indicator_of_mem hxB, abs_of_nonneg (by linarith)]; linarith
          · rw [Set.indicator_of_notMem hxB, zero_sub, abs_neg, abs_of_nonneg h01.1]; exact h01.2
        have hint2 : Integrable ((B \ F).indicator (fun _ => (1 : ℝ))) μ_tot :=
          (integrable_const (1 : ℝ)).indicator (hB.diff hF_cl.measurableSet)
        have hint3 : Integrable (fun x => |F.indicator (fun _ => (1 : ℝ)) x - g_seq n x|) μ_tot := by
          refine (integrable_const (1 : ℝ)).mono'
            (continuous_abs.measurable.comp ((measurable_const.indicator hF_cl.measurableSet).sub hcont_g.measurable)).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_abs]
          have h01 := hg_01 n x
          by_cases hxF : x ∈ F
          · rw [Set.indicator_of_mem hxF, abs_of_nonneg (by linarith)]; linarith
          · rw [Set.indicator_of_notMem hxF, zero_sub, abs_neg, abs_of_nonneg h01.1]; exact h01.2
        have hle := integral_mono hint1 (hint2.add hint3) htri
        dsimp only [Pi.add_apply] at hle
        rw [integral_add hint2 hint3, integral_indicator (hB.diff hF_cl.measurableSet)] at hle
        simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at hle
        rw [Measure.restrict_apply_univ] at hle
        have hdiff_real : (μ_tot (B \ F)).toReal < ε / 2 := by
          have := (ENNReal.toReal_lt_toReal (measure_ne_top μ_tot _) ENNReal.ofReal_ne_top).mpr hF_diff
          rwa [ENNReal.toReal_ofReal (half_pos hε).le] at this
        linarith
      have hcont_g : Continuous (g_seq n) := by rcases (hg_lip n).1 with ⟨K, hK⟩; exact hK.continuous
      have hint_μ : Integrable (fun x => |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x|) μ := by
        refine (integrable_const (1 : ℝ)).mono'
          (continuous_abs.measurable.comp ((measurable_const.indicator hB).sub hcont_g.measurable)).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_abs]; have h01 := hg_01 n x
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB, abs_of_nonneg (by linarith)]; linarith
        · rw [Set.indicator_of_notMem hxB, zero_sub, abs_neg, abs_of_nonneg h01.1]; exact h01.2
      have hint_μC : Integrable (fun x => |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x|) μ_C' := by
        refine (integrable_const (1 : ℝ)).mono'
          (continuous_abs.measurable.comp ((measurable_const.indicator hB).sub hcont_g.measurable)).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_abs]; have h01 := hg_01 n x
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB, abs_of_nonneg (by linarith)]; linarith
        · rw [Set.indicator_of_notMem hxB, zero_sub, abs_neg, abs_of_nonneg h01.1]; exact h01.2
      rw [integral_add_measure hint_μ hint_μC] at hint_BF
      have hnn1 : 0 ≤ ∫ x, |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x| ∂μ :=
        integral_nonneg fun _ => abs_nonneg _
      have hnn2 : 0 ≤ ∫ x, |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x| ∂μ_C' :=
        integral_nonneg fun _ => abs_nonneg _
      have hμC_eq : ∫ x, |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x| ∂μ_C' =
          ∫ z in C.domain, |(C.multiplicity z : ℝ)| *
            |A.indicator (fun _ => (1 : ℝ)) z - C.scalar (g_seq n) z| := by
        have hmeas_int : AEStronglyMeasurable (fun x => |B.indicator (fun _ => (1 : ℝ)) x - g_seq n x|) μ_C' :=
          (continuous_abs.measurable.comp ((measurable_const.indicator hB).sub hcont_g.measurable)).aestronglyMeasurable
        rw [integral_map hext_all_meas.aemeasurable hmeas_int]
        dsimp only [ν_E]
        rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (m_meas z))
          (ENNReal.measurable_ofReal.comp hm_meas)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae ?_
        filter_upwards [hm_ae, ae_restrict_mem C.borel] with z hm_z hz
        have hmem_cl : z ∈ closure C.domain := subset_closure hz
        have hext_z : ext_all z = C.param ⟨z, hz⟩ := by
          simp only [ext_all, hmem_cl, ↓reduceDIte]
          exact hext_eq ⟨z, hz⟩
        have hB_iff : C.param ⟨z, hz⟩ ∈ B ↔ z ∈ A := by
          constructor
          · rintro ⟨w, hwA, hweq⟩
            have : w = ⟨z, hz⟩ := hU.injective hweq
            subst this; exact hwA
          · intro hzA
            exact ⟨⟨z, hz⟩, hzA, rfl⟩
        have hind_eq : B.indicator (fun _ => (1 : ℝ)) (ext_all z) = A.indicator (fun _ => (1 : ℝ)) z := by
          rw [hext_z]
          by_cases hzA : z ∈ A
          · rw [Set.indicator_of_mem (hB_iff.mpr hzA), Set.indicator_of_mem hzA]
          · rw [Set.indicator_of_notMem (mt hB_iff.mp hzA), Set.indicator_of_notMem hzA]
        have hsc_eq : C.scalar (g_seq n) z = g_seq n (ext_all z) := by
          rw [hext_z]; simp only [IntegerChart.scalar, hz, ↓reduceDIte]
        rw [← hm_z, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, hind_eq, hsc_eq]
      exact ⟨g_seq n, hg_lip n, hg_01 n, by linarith, by linarith⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hdom_ne
      have hA_eq : A = ∅ := Set.subset_eq_empty hAsub hdom_ne
      have hB_eq : B = ∅ := by ext x; simp [B, hA_eq]
      refine ⟨fun _ => 0, ⟨⟨0, LipschitzWith.const' 0⟩, 0, fun _ => by simp⟩,
        fun _ => ⟨le_rfl, zero_le_one⟩, by simp [hB_eq, hε], by simp [hdom_ne, hε]⟩
  have herr_bd : ∀ (b : X → ℝ) (π : Fin k → X → ℝ) (M : ℝ) (K : NNReal),
      BoundedLip b → (∀ x, |b x| ≤ M) → (∀ i : Fin k, LipschitzWith K (π i)) →
      ∀ (g : X → ℝ), BoundedLip g →
        |(C.restrict A hA hAsub).action b π - C.action (fun x => b x * g x) π| ≤
          max M 0 * ((Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k) *
            ∫ z in C.domain, |(C.multiplicity z : ℝ)| *
              |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z| := by
    intro b π M K hb hM hπ g hg
    have hadm : AdmissibleTuple b π := ⟨hb, fun i => ⟨K, hπ i⟩⟩
    have hadm_bg : AdmissibleTuple (fun x => b x * g x) π :=
      ⟨boundedLip_mul hb hg, fun i => ⟨K, hπ i⟩⟩
    rw [hrest_eq b π hadm]
    simp only [IntegerChart.action, hadm_bg, ↓reduceIte]
    have h1 : ∫ z in A, (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z =
        ∫ z in C.domain, A.indicator (fun z => (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z) z := by
      rw [integral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_left.mpr hAsub]
    have hint1 : Integrable (A.indicator fun z => (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z)
        (volume.restrict C.domain) := (hint_dom b π K hb hπ).indicator hA
    have hint2 : Integrable (fun z => (C.multiplicity z : ℝ) * C.scalar (fun x => b x * g x) z * C.jacobian π z)
        (volume.restrict C.domain) := hint_dom (fun x => b x * g x) π K (boundedLip_mul hb hg) hπ
    rw [h1, ← integral_sub hint1 hint2]
    have hprops := integerChart_jacobian_ae_props C hL hπ
    let Cbd : ℝ := max M 0 * ((Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k)
    have hCbd_nn : 0 ≤ Cbd := by positivity
    have hdom_int : Integrable (fun z => Cbd * (|(C.multiplicity z : ℝ)| *
        |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z|)) (volume.restrict C.domain) := by
      rcases hg.2 with ⟨Mg, hMg⟩
      rcases hg.1 with ⟨Kg, hKg⟩
      have hmeas_g : AEStronglyMeasurable (C.scalar g) (volume.restrict C.domain) := by
        have hlip_g : LipschitzOnWith (Kg * L) (C.scalar g) C.domain :=
          LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
            simp only [IntegerChart.scalar, hx, hy, ↓reduceDIte, NNReal.coe_mul]
            calc dist (g (C.param ⟨x, hx⟩)) (g (C.param ⟨y, hy⟩))
                ≤ (Kg : ℝ) * dist (C.param ⟨x, hx⟩) (C.param ⟨y, hy⟩) := hKg.dist_le_mul _ _
              _ ≤ (Kg : ℝ) * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hL.dist_le_mul _ _) Kg.coe_nonneg
              _ = (Kg : ℝ) * (L : ℝ) * dist x y := by ring
        obtain ⟨gg, hgg_lip, hgg_eq⟩ := mcshane_extend hlip_g
        refine hgg_lip.continuous.aestronglyMeasurable.restrict.congr ?_
        filter_upwards [ae_restrict_mem C.borel] with z hz
        exact hgg_eq z hz
      have hmeas : AEStronglyMeasurable (fun z => Cbd * (|(C.multiplicity z : ℝ)| *
          |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z|)) (volume.restrict C.domain) :=
        (C.integrable.aestronglyMeasurable.norm.mul
          (continuous_abs.comp_aestronglyMeasurable
            ((measurable_const.indicator hA).aestronglyMeasurable.sub hmeas_g))).const_mul Cbd
      refine (C.integrable.norm.const_mul (Cbd * (1 + max Mg 0))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem C.borel] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCbd_nn, abs_mul, abs_abs, abs_abs, Real.norm_eq_abs]
      have hg_le : |C.scalar g z| ≤ max Mg 0 := by
        simp only [IntegerChart.scalar, hz, ↓reduceDIte]
        exact (hMg _).trans (le_max_left _ _)
      have hind_le : |A.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
        by_cases hzA : z ∈ A <;> simp [hzA]
      have hsub_le : |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z| ≤ 1 + max Mg 0 :=
        (abs_sub _ _).trans (add_le_add hind_le hg_le)
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsub_le (abs_nonneg (C.multiplicity z : ℝ))) hCbd_nn
      linarith
    calc |∫ z in C.domain, (A.indicator (fun z => (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z) z -
            (C.multiplicity z : ℝ) * C.scalar (fun x => b x * g x) z * C.jacobian π z)|
        ≤ ∫ z in C.domain, |A.indicator (fun z => (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z) z -
            (C.multiplicity z : ℝ) * C.scalar (fun x => b x * g x) z * C.jacobian π z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z in C.domain, Cbd * (|(C.multiplicity z : ℝ)| *
            |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z|) := by
          refine integral_mono_ae (hint1.sub hint2).abs hdom_int ?_
          filter_upwards [hprops.1, ae_restrict_mem C.borel] with z hjac hz
          have hfactor : A.indicator (fun z => (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z) z -
              (C.multiplicity z : ℝ) * C.scalar (fun x => b x * g x) z * C.jacobian π z =
              (C.multiplicity z : ℝ) * (A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z) *
                (C.scalar b z * C.jacobian π z) := by
            have hsc_bg : C.scalar (fun x => b x * g x) z = C.scalar b z * C.scalar g z := by
              simp only [IntegerChart.scalar, hz, ↓reduceDIte]
            rw [hsc_bg]
            by_cases hzA : z ∈ A <;> simp [hzA] <;> ring
          rw [hfactor, abs_mul, abs_mul, abs_mul]
          have hb_le : |C.scalar b z| ≤ max M 0 := by
            simp only [IntegerChart.scalar, hz, ↓reduceDIte]
            exact (hM _).trans (le_max_left _ _)
          have h1' : |C.scalar b z| * |C.jacobian π z| ≤ Cbd :=
            mul_le_mul hb_le hjac (abs_nonneg _) (le_max_right _ _)
          have hnn : 0 ≤ |(C.multiplicity z : ℝ)| * |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z| :=
            mul_nonneg (abs_nonneg _) (abs_nonneg _)
          calc |(C.multiplicity z : ℝ)| * |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z| *
                (|C.scalar b z| * |C.jacobian π z|)
              ≤ |(C.multiplicity z : ℝ)| * |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z| * Cbd :=
                mul_le_mul_of_nonneg_left h1' hnn
            _ = Cbd * (|(C.multiplicity z : ℝ)| * |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z|) := by ring
      _ = Cbd * ∫ z in C.domain, |(C.multiplicity z : ℝ)| *
            |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z| := integral_const_mul _ _
  have hctrl : ∀ μ : Measure X, IsFiniteMeasure μ → CurrentControls C.action μ →
      CurrentControls (C.restrict A hA hAsub).action (μ.restrict B) := by
    intro μ hμ_fin hμ_ctrl b π hb hπ
    rcases hb.2 with ⟨M, hM⟩
    let Cbd : ℝ := max M 0 * ((Nat.factorial k : ℝ) * ((1 : ℝ) * (L : ℝ)) ^ k)
    let M' : ℝ := max M 0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let denom : ℝ := Cbd + M' + 1
    have hdenom_pos : 0 < denom := by dsimp [denom, Cbd, M']; positivity
    obtain ⟨g, hg_bl, hg_01, hg_μ, hg_C⟩ := hex_approx μ hμ_fin (ε / denom) (div_pos hε hdenom_pos)
    have herr := herr_bd b π M 1 hb hM hπ g hg_bl
    have herr' : |(C.restrict A hA hAsub).action b π - C.action (fun x => b x * g x) π| ≤
        Cbd * (ε / denom) := by
      have h1 : Cbd * ∫ z in C.domain, |(C.multiplicity z : ℝ)| *
          |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z| ≤ Cbd * (ε / denom) :=
        mul_le_mul_of_nonneg_left hg_C.le (by dsimp [Cbd]; positivity)
      simpa [Cbd] using herr.trans h1
    have hC_bg : |C.action (fun x => b x * g x) π| ≤ ∫ x, |b x * g x| ∂μ :=
      hμ_ctrl (fun x => b x * g x) π (boundedLip_mul hb hg_bl) hπ
    have hcont_b : Continuous b := by rcases hb.1 with ⟨Kb, hKb⟩; exact hKb.continuous
    have hcont_g : Continuous g := by rcases hg_bl.1 with ⟨Kg, hKg⟩; exact hKg.continuous
    have hint_bg : Integrable (fun x => |b x * g x|) μ := by
      refine (integrable_const M').mono' (hcont_b.mul hcont_g).abs.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hg_01 x).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg_01 x).2).trans ((hM x).trans (le_max_left _ _))
    have hint_bB : Integrable (B.indicator fun x => |b x|) μ := by
      refine ((integrable_const M').mono' hcont_b.abs.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_abs]; exact (hM x).trans (le_max_left _ _))).indicator hB
    have hint_diff : Integrable (fun x => M' * |B.indicator (fun _ => (1 : ℝ)) x - g x|) μ := by
      refine ((integrable_const (1 : ℝ)).mono'
        (continuous_abs.measurable.comp ((measurable_const.indicator hB).sub hcont_g.measurable)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)).const_mul M'
      rw [Real.norm_eq_abs]; dsimp only [Function.comp_apply, Pi.sub_apply]; rw [abs_abs]
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB, abs_of_nonneg (by linarith [(hg_01 x).2])]; linarith [(hg_01 x).1]
      · rw [Set.indicator_of_notMem hxB, zero_sub, abs_neg, abs_of_nonneg (hg_01 x).1]; exact (hg_01 x).2
    have hpt_le : ∀ x, |b x * g x| ≤ B.indicator (fun x => |b x|) x +
        M' * |B.indicator (fun _ => (1 : ℝ)) x - g x| := by
      intro x
      rw [abs_mul, abs_of_nonneg (hg_01 x).1]
      have hb_le : |b x| ≤ M' := (hM x).trans (le_max_left _ _)
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
        have h1 : |b x| * g x ≤ |b x| := mul_le_of_le_one_right (abs_nonneg _) (hg_01 x).2
        linarith [mul_nonneg (le_max_right M 0) (abs_nonneg (1 - g x))]
      · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, zero_add, zero_sub,
            abs_neg, abs_of_nonneg (hg_01 x).1]
        exact mul_le_mul_of_nonneg_right hb_le (hg_01 x).1
    have hint_le : ∫ x, |b x * g x| ∂μ ≤
        (∫ x, |b x| ∂(μ.restrict B)) + M' * (ε / denom) := by
      have h1 := integral_mono hint_bg (hint_bB.add hint_diff) hpt_le
      dsimp only [Pi.add_apply] at h1
      rw [integral_add hint_bB hint_diff, integral_indicator hB, integral_const_mul] at h1
      have h2 : M' * ∫ x, |B.indicator (fun _ => (1 : ℝ)) x - g x| ∂μ ≤ M' * (ε / denom) :=
        mul_le_mul_of_nonneg_left hg_μ.le (le_max_right M 0)
      linarith
    have htri := abs_sub_abs_le_abs_sub ((C.restrict A hA hAsub).action b π)
      (C.action (fun x => b x * g x) π)
    have hsum_le : Cbd * (ε / denom) + M' * (ε / denom) ≤ ε := by
      have : (Cbd + M') * (ε / denom) ≤ denom * (ε / denom) :=
        mul_le_mul_of_nonneg_right (by dsimp [denom]; linarith) (div_nonneg hε.le hdenom_pos.le)
      rw [mul_div_cancel₀ _ hdenom_pos.ne'] at this
      linarith
    linarith
  have hex_seq : ∀ n : ℕ, ∃ g : X → ℝ, BoundedLip g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∫ z in C.domain, |(C.multiplicity z : ℝ)| *
        |A.indicator (fun _ => (1 : ℝ)) z - C.scalar g z|) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨g, h1, h2, _, h4⟩ := hex_approx 0 inferInstance (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨g, h1, h2, h4⟩
  choose g_seq hg_bl _hg_01 hg_err using hex_seq
  have hlim_act : ∀ b π, AdmissibleTuple b π →
      Tendsto (fun n => C.action (fun x => b x * g_seq n x) π) atTop
        (nhds ((C.restrict A hA hAsub).action b π)) := by
    intro b π hadm
    rcases hadm.1.2 with ⟨M, hM⟩
    have hK_all : ∃ K : NNReal, ∀ i : Fin k, LipschitzWith K (π i) := by
      choose K_of hK_of using hadm.2
      refine ⟨Finset.univ.sup K_of, fun i => (hK_of i).weaken (Finset.le_sup (Finset.mem_univ i))⟩
    rcases hK_all with ⟨K, hK⟩
    let Cbd : ℝ := max M 0 * ((Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((Cbd + 1) / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    have herr := herr_bd b π M K hadm.1 hM hK (g_seq n) (hg_bl n)
    have h1 : Cbd * ∫ z in C.domain, |(C.multiplicity z : ℝ)| *
        |A.indicator (fun _ => (1 : ℝ)) z - C.scalar (g_seq n) z| ≤ Cbd * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hg_err n).le (by dsimp [Cbd]; positivity)
    have h2 : Cbd * (1 / ((n : ℝ) + 1)) < ε := by
      have hn_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hmul := (div_lt_iff₀ hε).mp (hN.trans_le hn_le)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc Cbd * (1 / ((n : ℝ) + 1)) = Cbd / ((n : ℝ) + 1) := by ring
        _ < (Cbd + 1) / ((n : ℝ) + 1) := div_lt_div_of_pos_right (by linarith) hpos
        _ < ε := (div_lt_iff₀ hpos).mpr (by nlinarith)
    exact (herr.trans h1).trans_lt h2
  refine ⟨hB, ?_, hctrl⟩
  refine
    { offDomain := fun b π hnot => by simp only [IntegerChart.action, hnot, ↓reduceIte]
      linearFirst := fun b₁ b₂ π a c hb₁ hb₂ hπ => by
        have hcomb := boundedLip_linear_comb hb₁ hb₂ a c
        have hlim := hlim_act (fun x => a * b₁ x + c * b₂ x) π ⟨hcomb, hπ⟩
        have hlim1 := hlim_act b₁ π ⟨hb₁, hπ⟩
        have hlim2 := hlim_act b₂ π ⟨hb₂, hπ⟩
        have hlim_rhs := (hlim1.const_mul a).add (hlim2.const_mul c)
        have heq_n : ∀ n, C.action (fun x => (a * b₁ x + c * b₂ x) * g_seq n x) π =
            a * C.action (fun x => b₁ x * g_seq n x) π + c * C.action (fun x => b₂ x * g_seq n x) π := by
          intro n
          have hfun : (fun x => (a * b₁ x + c * b₂ x) * g_seq n x) =
              (fun x => a * (b₁ x * g_seq n x) + c * (b₂ x * g_seq n x)) := by ext x; ring
          rw [hfun]
          exact hC_curr.linearFirst _ _ π a c (boundedLip_mul hb₁ (hg_bl n))
            (boundedLip_mul hb₂ (hg_bl n)) hπ
        exact tendsto_nhds_unique (hlim.congr heq_n) hlim_rhs
      linearCoord := fun b π i f a c hadm hf => by
        have hadm_f : AdmissibleTuple b (Function.update π i f) := by
          refine ⟨hadm.1, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji; simpa using hf
          · simpa [Function.update_of_ne hji] using hadm.2 j
        have hadm_comb : AdmissibleTuple b (Function.update π i (fun x => a * π i x + c * f x)) := by
          refine ⟨hadm.1, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            rcases hadm.2 j with ⟨K1, hK1⟩; rcases hf with ⟨K2, hK2⟩
            simpa using lipschitzWith_linear_comb hK1 hK2 a c
          · simpa [Function.update_of_ne hji] using hadm.2 j
        have hlim := hlim_act _ _ hadm_comb
        have hlim1 := hlim_act _ _ hadm
        have hlim2 := hlim_act _ _ hadm_f
        have heq_n : ∀ n, C.action (fun x => b x * g_seq n x)
              (Function.update π i (fun x => a * π i x + c * f x)) =
            a * C.action (fun x => b x * g_seq n x) π +
              c * C.action (fun x => b x * g_seq n x) (Function.update π i f) := fun n =>
          hC_curr.linearCoord _ π i f a c ⟨boundedLip_mul hadm.1 (hg_bl n), hadm.2⟩ hf
        exact tendsto_nhds_unique (hlim.congr heq_n) ((hlim1.const_mul a).add (hlim2.const_mul c))
      sequentialContinuity := fun b π πs hb hπs_lip hπs_lim => by
        choose K_of hK_of using hπs_lip
        let K : NNReal := Finset.univ.sup K_of
        have hπs_K : ∀ j i, LipschitzWith K (πs j i) := fun j i =>
          (hK_of i j).weaken (Finset.le_sup (Finset.mem_univ i))
        have hπ_K : ∀ i, LipschitzWith K (π i) := fun i =>
          LipschitzWith.of_dist_le_mul fun x y =>
            le_of_tendsto ((hπs_lim i x).dist (hπs_lim i y))
              (Eventually.of_forall fun j => (hπs_K j i).dist_le_mul x y)
        rcases hb.2 with ⟨M, hM⟩
        let Cbd : ℝ := max M 0 * ((Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k)
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt ((3 * (Cbd + 1)) / ε)
        have h_unif : Cbd * ∫ z in C.domain, |(C.multiplicity z : ℝ)| *
            |A.indicator (fun _ => (1 : ℝ)) z - C.scalar (g_seq n) z| < ε / 3 := by
          have h1 : Cbd * ∫ z in C.domain, |(C.multiplicity z : ℝ)| *
              |A.indicator (fun _ => (1 : ℝ)) z - C.scalar (g_seq n) z| ≤ Cbd * (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hg_err n).le (by dsimp [Cbd]; positivity)
          have hmul := (div_lt_iff₀ hε).mp hn
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h2 : Cbd * (1 / ((n : ℝ) + 1)) < ε / 3 := by
            calc Cbd * (1 / ((n : ℝ) + 1)) = Cbd / ((n : ℝ) + 1) := by ring
              _ < (Cbd + 1) / ((n : ℝ) + 1) := div_lt_div_of_pos_right (by linarith) hpos
              _ < ε / 3 := (div_lt_iff₀ hpos).mpr (by nlinarith)
          exact h1.trans_lt h2
        have hcont_n := hC_curr.sequentialContinuity (fun x => b x * g_seq n x) π πs
          (boundedLip_mul hb (hg_bl n)) (fun i => ⟨K, fun j => hπs_K j i⟩) hπs_lim
        filter_upwards [Metric.tendsto_nhds.mp hcont_n (ε / 3) (by positivity)] with j hj
        rw [Real.dist_eq] at hj ⊢
        have he1 := (herr_bd b (πs j) M K hb hM (hπs_K j) (g_seq n) (hg_bl n)).trans_lt h_unif
        have he2 := (herr_bd b π M K hb hM hπ_K (g_seq n) (hg_bl n)).trans_lt h_unif
        have htri : |(C.restrict A hA hAsub).action b (πs j) - (C.restrict A hA hAsub).action b π| ≤
            |(C.restrict A hA hAsub).action b (πs j) - C.action (fun x => b x * g_seq n x) (πs j)| +
            |C.action (fun x => b x * g_seq n x) (πs j) - C.action (fun x => b x * g_seq n x) π| +
            |C.action (fun x => b x * g_seq n x) π - (C.restrict A hA hAsub).action b π| := by
          have h1 := abs_sub_le ((C.restrict A hA hAsub).action b (πs j))
            (C.action (fun x => b x * g_seq n x) (πs j)) ((C.restrict A hA hAsub).action b π)
          have h2 := abs_sub_le (C.action (fun x => b x * g_seq n x) (πs j))
            (C.action (fun x => b x * g_seq n x) π) ((C.restrict A hA hAsub).action b π)
          linarith
        rw [abs_sub_comm (C.action (fun x => b x * g_seq n x) π)] at htri
        linarith
      locality := fun b π hadm hloc => by
        rcases hloc with ⟨i, U, c, hU_open, hsupp, hconst⟩
        have hlim := hlim_act b π hadm
        have hzero : ∀ n, C.action (fun x => b x * g_seq n x) π = 0 := fun n =>
          hC_curr.locality _ π ⟨boundedLip_mul hadm.1 (hg_bl n), hadm.2⟩
            ⟨i, U, c, hU_open, fun x hx => hsupp (fun hb0 => hx (by simp [hb0])), hconst⟩
        have hlim0 : Tendsto (fun n => C.action (fun x => b x * g_seq n x) π) atTop (nhds 0) := by
          simp_rw [hzero]; exact tendsto_const_nhds
        exact tendsto_nhds_unique hlim hlim0
      finiteMass := by
        rcases hC_curr.finiteMass with ⟨μ, hμ_fin, hμ_ctrl⟩
        exact ⟨μ.restrict B, inferInstance, hctrl μ hμ_fin hμ_ctrl⟩ }
/-- Mass of pairwise disjoint Borel restrictions of a chart sums to at most the chart's mass. -/
lemma integerChart_restrict_mass_tsum_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (C : IntegerChart X k) (hC_curr : IsMetricCurrent C.action)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin k)))
    (hA : ∀ j, MeasurableSet (A j)) (hAsub : ∀ j, A j ⊆ C.domain)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    Summable (fun j => currentMass (C.restrict (A j) (hA j) (hAsub j)).action) ∧
    (∑' j, currentMass (C.restrict (A j) (hA j) (hAsub j)).action) ≤ currentMass C.action := by
  rcases C.bilipschitz with ⟨_L, U, _hL, hU⟩
  let B : ℕ → Set X := fun j => C.param '' {z : C.domain | z.1 ∈ A j}
  have hres := fun j => integerChart_restrict_current_and_controls C hC_curr (A j) (hA j) (hAsub j)
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j => (hres j).1
  have hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hweq⟩
    have hw : w₂ = w₁ := hU.injective hweq
    rw [hw] at hw₂
    exact Set.disjoint_left.mp (hdisj hij) hw₁ hw₂
  have hfin_bound : ∀ μ : Measure X, IsFiniteMeasure μ → CurrentControls C.action μ →
      ∀ s : Finset ℕ, (∑ j ∈ s, currentMass (C.restrict (A j) (hA j) (hAsub j)).action) ≤
        μ.real Set.univ := by
    intro μ hμ_fin hμ_ctrl s
    have hle_j : ∀ j, currentMass (C.restrict (A j) (hA j) (hAsub j)).action ≤ μ.real (B j) := by
      intro j
      have hctrl_j := (hres j).2.2 μ hμ_fin hμ_ctrl
      have := currentMass_le_of_controls (μ := μ.restrict (B j)) inferInstance hctrl_j
      simpa [Measure.real, Measure.restrict_apply_univ] using this
    calc ∑ j ∈ s, currentMass (C.restrict (A j) (hA j) (hAsub j)).action
        ≤ ∑ j ∈ s, μ.real (B j) := Finset.sum_le_sum fun j _ => hle_j j
      _ = μ.real (⋃ j ∈ s, B j) := by
          simp_rw [Measure.real]
          rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top μ (B j)),
              measure_biUnion_finset (fun i _ j _ hij => hB_disj hij) (fun j _ => hB_meas j)]
      _ ≤ μ.real Set.univ := by
          exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
  obtain ⟨μ₀, hμ₀_fin, hμ₀_ctrl⟩ := hC_curr.finiteMass
  have hsumm : Summable (fun j => currentMass (C.restrict (A j) (hA j) (hAsub j)).action) :=
    summable_of_sum_le (fun j => currentMass_nonneg _) (hfin_bound μ₀ hμ₀_fin hμ₀_ctrl)
  refine ⟨hsumm, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨μ, hμ_fin, hμ_ctrl, hμ_lt⟩ := exists_measure_controls_lt hC_curr hε
  have htsum_le : (∑' j, currentMass (C.restrict (A j) (hA j) (hAsub j)).action) ≤ μ.real Set.univ :=
    hsumm.tsum_le_of_sum_le (hfin_bound μ hμ_fin hμ_ctrl)
  linarith
/-- Pointwise evaluation bound for any metric current in terms of `currentMass`. -/
lemma isMetricCurrent_eval_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} {T : MetricFunctional X k} (hT : IsMetricCurrent T)
    (b : X → ℝ) (π : Fin k → X → ℝ) (M : ℝ) (K : NNReal)
    (hb : BoundedLip b) (hM : ∀ x, |b x| ≤ M) (hπ : ∀ i : Fin k, LipschitzWith K (π i)) :
    |T b π| ≤ max M 0 * (max (K : ℝ) 1) ^ k * currentMass T := by
  let c : ℝ := max (K : ℝ) 1
  have hc_pos : 0 < c := by positivity
  let π₁ : Fin k → X → ℝ := fun i x => c⁻¹ * π i x
  have hπ₁_lip : ∀ i : Fin k, LipschitzWith 1 (π₁ i) := fun i =>
    LipschitzWith.of_dist_le_mul fun x y => by
      dsimp [π₁]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), one_mul]
      have h1 := (hπ i).dist_le_mul x y
      rw [Real.dist_eq] at h1
      calc c⁻¹ * |π i x - π i y| ≤ c⁻¹ * ((K : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
        _ = ((K : ℝ) / c) * dist x y := by ring
        _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right
            ((div_le_one hc_pos).mpr (le_max_left _ _)) dist_nonneg
        _ = dist x y := one_mul _
  have hscale : ∀ (m : ℕ) (hm : m ≤ k),
      T b (fun i => if (i : ℕ) < m then π i else π₁ i) = c ^ m * T b π₁ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      let idx : Fin k := ⟨m, hm⟩
      let ρ : Fin k → X → ℝ := fun i => if (i : ℕ) < m then π i else π₁ i
      have hρ_adm : AdmissibleTuple b ρ := by
        refine ⟨hb, fun i => ?_⟩
        dsimp [ρ]; split_ifs
        · exact ⟨K, hπ i⟩
        · exact ⟨1, hπ₁_lip i⟩
      have hupd : (fun i : Fin k => if (i : ℕ) < m + 1 then π i else π₁ i) =
          Function.update ρ idx (fun x => c * ρ idx x + 0 * (fun _ => (0 : ℝ)) x) := by
        ext i x
        by_cases hi : i = idx
        · subst hi
          have hlt : (idx : ℕ) < m + 1 := Nat.lt_succ_self m
          have hnot : ¬ (idx : ℕ) < m := Nat.lt_irrefl m
          simp only [hlt, ↓reduceIte, Function.update_self, ρ, hnot, mul_zero, add_zero, π₁]
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        · have hne : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
          have hiff : (i : ℕ) < m + 1 ↔ (i : ℕ) < m := by omega
          simp only [Function.update_of_ne hi, ρ, hiff]
      rw [hupd, hT.linearCoord b ρ idx (fun _ => 0) c 0 hρ_adm ⟨0, LipschitzWith.const' 0⟩,
          zero_mul, add_zero, ih (Nat.le_of_succ_le hm)]
      ring
  have hπ_eq : T b π = c ^ k * T b π₁ := by
    have := hscale k le_rfl
    have hfun : (fun i : Fin k => if (i : ℕ) < k then π i else π₁ i) = π := by
      ext i x; simp [i.isLt]
    rwa [hfun] at this
  rw [hπ_eq, abs_mul, abs_of_nonneg (pow_nonneg hc_pos.le k)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hfac_pos : 0 < max M 0 * c ^ k + 1 := by positivity
  obtain ⟨μ, hμ_fin, hμ_ctrl, hμ_lt⟩ := exists_measure_controls_lt hT
    (div_pos hε hfac_pos)
  have h1 := hμ_ctrl b π₁ hb hπ₁_lip
  have hcont_b : Continuous b := by rcases hb.1 with ⟨Kb, hKb⟩; exact hKb.continuous
  have h2 : ∫ x, |b x| ∂μ ≤ max M 0 * μ.real Set.univ := by
    have hint1 : Integrable (fun x => |b x|) μ :=
      (integrable_const (max M 0)).mono' hcont_b.abs.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact (hM x).trans (le_max_left _ _))
    have hle := integral_mono hint1 (integrable_const (max M 0)) fun x => (hM x).trans (le_max_left _ _)
    simpa [integral_const, smul_eq_mul, mul_comm] using hle
  have h3 : c ^ k * |T b π₁| ≤ max M 0 * c ^ k * μ.real Set.univ := by
    have := mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hc_pos.le k)
    linarith
  have h4 : max M 0 * c ^ k * μ.real Set.univ ≤ max M 0 * c ^ k * currentMass T + ε := by
    have hmul : max M 0 * c ^ k * (ε / (max M 0 * c ^ k + 1)) ≤ ε := by
      have : max M 0 * c ^ k * (ε / (max M 0 * c ^ k + 1)) ≤
          (max M 0 * c ^ k + 1) * (ε / (max M 0 * c ^ k + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le hfac_pos.le)
      rwa [mul_div_cancel₀ _ hfac_pos.ne'] at this
    have := mul_le_mul_of_nonneg_left hμ_lt.le (by positivity : 0 ≤ max M 0 * c ^ k)
    linarith
  linarith
/-- Combine two charts `C₁, C₂` on a common measurable overlap `C₁.param '' A₁ = C₂.param '' A₂`
into a single `IntegerChart` whose action is `(C₁.restrict A₁).action + (C₂.restrict A₂).action`
and whose range equals `C₁.param '' A₁`. -/
lemma integerChart_overlap_combine {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (C₁ C₂ : IntegerChart X k)
    (A₁ A₂ : Set (EuclideanSpace ℝ (Fin k)))
    (hA₁ : MeasurableSet A₁) (hA₁sub : A₁ ⊆ C₁.domain)
    (hA₂ : MeasurableSet A₂) (hA₂sub : A₂ ⊆ C₂.domain)
    (himg : C₁.param '' {z : C₁.domain | z.1 ∈ A₁} = C₂.param '' {w : C₂.domain | w.1 ∈ A₂}) :
    ∃ C_comb : IntegerChart X k,
      Set.range C_comb.param = C₁.param '' {z : C₁.domain | z.1 ∈ A₁} ∧
      ∀ b π, C_comb.action b π =
        (C₁.restrict A₁ hA₁ hA₁sub).action b π + (C₂.restrict A₂ hA₂ hA₂sub).action b π := by
  classical
  rcases C₁.bilipschitz with ⟨L₁, U₁, hL₁, hU₁⟩
  rcases C₂.bilipschitz with ⟨L₂, U₂, hL₂, hU₂⟩
  have hex_ψ : ∀ (z : EuclideanSpace ℝ (Fin k)) (hz : z ∈ A₁),
      ∃ (w : EuclideanSpace ℝ (Fin k)) (hw : w ∈ A₂),
        C₂.param ⟨w, hA₂sub hw⟩ = C₁.param ⟨z, hA₁sub hz⟩ := by
    intro z hz
    have hmem : C₁.param ⟨z, hA₁sub hz⟩ ∈ C₂.param '' {w : C₂.domain | w.1 ∈ A₂} := by
      rw [← himg]; exact ⟨⟨z, hA₁sub hz⟩, hz, rfl⟩
    rcases hmem with ⟨w, hwA₂, hweq⟩
    exact ⟨w.1, hwA₂, hweq⟩
  have hex_ψinv : ∀ (w : EuclideanSpace ℝ (Fin k)) (hw : w ∈ A₂),
      ∃ (z : EuclideanSpace ℝ (Fin k)) (hz : z ∈ A₁),
        C₁.param ⟨z, hA₁sub hz⟩ = C₂.param ⟨w, hA₂sub hw⟩ := by
    intro w hw
    have hmem : C₂.param ⟨w, hA₂sub hw⟩ ∈ C₁.param '' {z : C₁.domain | z.1 ∈ A₁} := by
      rw [himg]; exact ⟨⟨w, hA₂sub hw⟩, hw, rfl⟩
    rcases hmem with ⟨z, hzA₁, hzeq⟩
    exact ⟨z.1, hzA₁, hzeq⟩
  let ψ_raw : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun z =>
    if hz : z ∈ A₁ then Classical.choose (hex_ψ z hz) else 0
  let ψinv_raw : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun w =>
    if hw : w ∈ A₂ then Classical.choose (hex_ψinv w hw) else 0
  have hψ_mem : ∀ z ∈ A₁, ψ_raw z ∈ A₂ := fun z hz => by
    simp only [ψ_raw, hz, ↓reduceDIte]; exact (Classical.choose_spec (hex_ψ z hz)).1
  have hψ_param : ∀ z (hz : z ∈ A₁), C₂.param ⟨ψ_raw z, hA₂sub (hψ_mem z hz)⟩ = C₁.param ⟨z, hA₁sub hz⟩ := by
    intro z hz; simp only [ψ_raw, hz, ↓reduceDIte]; exact (Classical.choose_spec (hex_ψ z hz)).2
  have hψinv_mem : ∀ w ∈ A₂, ψinv_raw w ∈ A₁ := fun w hw => by
    simp only [ψinv_raw, hw, ↓reduceDIte]; exact (Classical.choose_spec (hex_ψinv w hw)).1
  have hψinv_param : ∀ w (hw : w ∈ A₂), C₁.param ⟨ψinv_raw w, hA₁sub (hψinv_mem w hw)⟩ = C₂.param ⟨w, hA₂sub hw⟩ := by
    intro w hw; simp only [ψinv_raw, hw, ↓reduceDIte]; exact (Classical.choose_spec (hex_ψinv w hw)).2
  have hψ_lip_on : LipschitzOnWith (U₂ * L₁) ψ_raw A₁ :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      have h1 : dist (ψ_raw x) (ψ_raw y) ≤ (U₂ : ℝ) * dist (C₂.param ⟨ψ_raw x, hA₂sub (hψ_mem x hx)⟩)
          (C₂.param ⟨ψ_raw y, hA₂sub (hψ_mem y hy)⟩) :=
        hU₂.le_mul_dist ⟨ψ_raw x, hA₂sub (hψ_mem x hx)⟩ ⟨ψ_raw y, hA₂sub (hψ_mem y hy)⟩
      rw [hψ_param x hx, hψ_param y hy] at h1
      have h2 := hL₁.dist_le_mul ⟨x, hA₁sub hx⟩ ⟨y, hA₁sub hy⟩
      calc dist (ψ_raw x) (ψ_raw y) ≤ (U₂ : ℝ) * ((L₁ : ℝ) * dist x y) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 U₂.coe_nonneg)
        _ = ((U₂ * L₁ : NNReal) : ℝ) * dist x y := by push_cast; ring
  have hψinv_lip_on : LipschitzOnWith (U₁ * L₂) ψinv_raw A₂ :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      have h1 : dist (ψinv_raw x) (ψinv_raw y) ≤ (U₁ : ℝ) * dist (C₁.param ⟨ψinv_raw x, hA₁sub (hψinv_mem x hx)⟩)
          (C₁.param ⟨ψinv_raw y, hA₁sub (hψinv_mem y hy)⟩) :=
        hU₁.le_mul_dist ⟨ψinv_raw x, hA₁sub (hψinv_mem x hx)⟩ ⟨ψinv_raw y, hA₁sub (hψinv_mem y hy)⟩
      rw [hψinv_param x hx, hψinv_param y hy] at h1
      have h2 := hL₂.dist_le_mul ⟨x, hA₂sub hx⟩ ⟨y, hA₂sub hy⟩
      calc dist (ψinv_raw x) (ψinv_raw y) ≤ (U₁ : ℝ) * ((L₂ : ℝ) * dist x y) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 U₁.coe_nonneg)
        _ = ((U₁ * L₂ : NNReal) : ℝ) * dist x y := by push_cast; ring
  obtain ⟨Kψ, ψ, hψ_lip, hψ_eq⟩ := mcshane_extend_eucl hψ_lip_on
  obtain ⟨Kψinv, ψinv, hψinv_lip, hψinv_eq⟩ := mcshane_extend_eucl hψinv_lip_on
  have hψ_A₁_mem : ∀ z ∈ A₁, ψ z ∈ A₂ := fun z hz => by rw [hψ_eq z hz]; exact hψ_mem z hz
  have hψinv_A₂_mem : ∀ w ∈ A₂, ψinv w ∈ A₁ := fun w hw => by rw [hψinv_eq w hw]; exact hψinv_mem w hw
  have hψ_param' : ∀ z (hz : z ∈ A₁), C₂.param ⟨ψ z, hA₂sub (hψ_A₁_mem z hz)⟩ = C₁.param ⟨z, hA₁sub hz⟩ := by
    intro z hz; simp_rw [hψ_eq z hz]; exact hψ_param z hz
  have hψ_left_inv : ∀ z ∈ A₁, ψinv (ψ z) = z := by
    intro z hz
    have h1 := hψinv_param (ψ z) (hψ_A₁_mem z hz)
    rw [hψ_param' z hz] at h1
    have h2 : (⟨ψinv_raw (ψ z), hA₁sub (hψinv_mem (ψ z) (hψ_A₁_mem z hz))⟩ : C₁.domain) = ⟨z, hA₁sub hz⟩ :=
      hU₁.injective h1
    rw [hψinv_eq (ψ z) (hψ_A₁_mem z hz)]
    exact congrArg Subtype.val h2
  have hψ_right_inv : ∀ w ∈ A₂, ψ (ψinv w) = w := by
    intro w hw
    have h1 := hψ_param' (ψinv w) (hψinv_A₂_mem w hw)
    have h2 := hψinv_param w hw
    have hsub_eq : (⟨ψinv w, hA₁sub (hψinv_A₂_mem w hw)⟩ : C₁.domain) =
        ⟨ψinv_raw w, hA₁sub (hψinv_mem w hw)⟩ := Subtype.ext (hψinv_eq w hw)
    rw [hsub_eq] at h1
    have h3 : C₂.param ⟨ψ (ψinv w), hA₂sub (hψ_A₁_mem _ (hψinv_A₂_mem w hw))⟩ = C₂.param ⟨w, hA₂sub hw⟩ :=
      h1.trans h2
    exact congrArg Subtype.val (hU₂.injective h3)
  have hψ_injOn : Set.InjOn ψ A₁ := fun x hx y hy hxy => by
    rw [← hψ_left_inv x hx, ← hψ_left_inv y hy, hxy]
  have hψ_img : ψ '' A₁ = A₂ := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact hψ_A₁_mem z hz
    · intro hw; exact ⟨ψinv w, hψinv_A₂_mem w hw, hψ_right_inv w hw⟩
  let N₂ : Set (EuclideanSpace ℝ (Fin k)) :=
    (A₂ \ {w | UniqueDiffWithinAt ℝ A₂ w}) ∪ {w | ¬ DifferentiableAt ℝ ψinv w}
  have hN₂_null : volume N₂ = 0 := by
    refine measure_union_null ?_ ?_
    · have := ae_uniqueDiffWithinAt hA₂
      rw [ae_restrict_iff' hA₂, ae_iff] at this
      have heq : {w | ¬ (w ∈ A₂ → UniqueDiffWithinAt ℝ A₂ w)} = A₂ \ {w | UniqueDiffWithinAt ℝ A₂ w} := by
        ext w; simp [and_comm]
      rwa [heq] at this
    · have := rademacher_ae_differentiableAt_eucl hψinv_lip
      rwa [ae_iff] at this
  let N₁_raw : Set (EuclideanSpace ℝ (Fin k)) :=
    (A₁ \ {z | UniqueDiffWithinAt ℝ A₁ z}) ∪ {z | ¬ DifferentiableAt ℝ ψ z} ∪ (ψinv '' N₂)
  have hN₁_raw_null : volume N₁_raw = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) (lipschitz_image_null hψinv_lip hN₂_null)
    · have := ae_uniqueDiffWithinAt hA₁
      rw [ae_restrict_iff' hA₁, ae_iff] at this
      have heq : {z | ¬ (z ∈ A₁ → UniqueDiffWithinAt ℝ A₁ z)} = A₁ \ {z | UniqueDiffWithinAt ℝ A₁ z} := by
        ext z; simp [and_comm]
      rwa [heq] at this
    · have := rademacher_ae_differentiableAt_eucl hψ_lip
      rwa [ae_iff] at this
  obtain ⟨N₁, hN₁_sup, hN₁_meas, hN₁_null⟩ := exists_measurable_superset_of_null hN₁_raw_null
  let A₁' : Set (EuclideanSpace ℝ (Fin k)) := A₁ \ N₁
  have hA₁'_meas : MeasurableSet A₁' := hA₁.diff hN₁_meas
  have hA₁'_sub : A₁' ⊆ A₁ := Set.sdiff_subset
  have hA₁'_diff_null : volume (A₁ \ A₁') = 0 :=
    measure_mono_null (fun z hz => by
      by_contra hnot; exact hz.2 ⟨hz.1, hnot⟩) hN₁_null
  have hA₂'_diff_null : volume (A₂ \ (ψ '' A₁')) = 0 := by
    have hsub : A₂ \ (ψ '' A₁') ⊆ ψ '' (A₁ \ A₁') := by
      intro w ⟨hw₂, hw_not⟩
      refine ⟨ψinv w, ⟨hψinv_A₂_mem w hw₂, fun hmem => hw_not ⟨ψinv w, hmem, hψ_right_inv w hw₂⟩⟩,
        hψ_right_inv w hw₂⟩
    exact measure_mono_null hsub (lipschitz_image_null hψ_lip hA₁'_diff_null)
  have hA₁'_good : ∀ z ∈ A₁', UniqueDiffWithinAt ℝ A₁ z ∧ DifferentiableAt ℝ ψ z ∧
      UniqueDiffWithinAt ℝ A₂ (ψ z) ∧ DifferentiableAt ℝ ψinv (ψ z) := by
    intro z ⟨hz₁, hzN⟩
    have hnot_raw : z ∉ N₁_raw := fun h => hzN (hN₁_sup h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h; exact hnot_raw (Or.inl (Or.inl ⟨hz₁, h⟩))
    · by_contra h; exact hnot_raw (Or.inl (Or.inr h))
    · by_contra h
      exact hnot_raw (Or.inr ⟨ψ z, Or.inl ⟨hψ_A₁_mem z hz₁, h⟩, hψ_left_inv z hz₁⟩)
    · by_contra h
      exact hnot_raw (Or.inr ⟨ψ z, Or.inr h, hψ_left_inv z hz₁⟩)
  have hdet_inv : ∀ z ∈ A₁',
      (fderiv ℝ ψinv (ψ z)).det * (fderiv ℝ ψ z).det = 1 ∧
      |(fderiv ℝ ψinv (ψ z)).det| ≤ (Nat.factorial k : ℝ) * (Kψinv : ℝ) ^ k := by
    intro z hz'
    obtain ⟨hud₁, hdiff_ψ, _hud₂, hdiff_ψinv⟩ := hA₁'_good z hz'
    have hcomp : HasFDerivWithinAt (ψinv ∘ ψ) ((fderiv ℝ ψinv (ψ z)).comp (fderiv ℝ ψ z)) A₁ z :=
      (hdiff_ψinv.hasFDerivAt.comp z hdiff_ψ.hasFDerivAt).hasFDerivWithinAt
    have hid : HasFDerivWithinAt (ψinv ∘ ψ) (ContinuousLinearMap.id ℝ _) A₁ z :=
      (hasFDerivWithinAt_id z A₁).congr (fun x hx => hψ_left_inv x hx) (hψ_left_inv z hz'.1)
    have heq_clm : (fderiv ℝ ψinv (ψ z)).comp (fderiv ℝ ψ z) = ContinuousLinearMap.id ℝ _ :=
      hud₁.eq hcomp hid
    have hdet1 : (fderiv ℝ ψinv (ψ z)).det * (fderiv ℝ ψ z).det = 1 := by
      have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
        LinearMap.det f.toLinearMap) heq_clm
      simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h1
    let eB := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    let M : Matrix (Fin k) (Fin k) ℝ :=
      LinearMap.toMatrix eB eB (fderiv ℝ ψinv (ψ z)).toLinearMap
    have hdetM : (fderiv ℝ ψinv (ψ z)).det = M.det := by
      change LinearMap.det (fderiv ℝ ψinv (ψ z)).toLinearMap = M.det
      rw [← LinearMap.det_toMatrix eB]
    have hM_entry : ∀ i j : Fin k, |M i j| ≤ (Kψinv : ℝ) := by
      intro i j
      have hcol : M i j = (fderiv ℝ ψinv (ψ z) (EuclideanSpace.single j (1 : ℝ))) i := by
        simp [M, eB, LinearMap.toMatrix_apply]
      rw [hcol]
      have hcoord_le : |(fderiv ℝ ψinv (ψ z) (EuclideanSpace.single j (1 : ℝ))) i| ≤
          ‖fderiv ℝ ψinv (ψ z) (EuclideanSpace.single j (1 : ℝ))‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ ψinv (ψ z) (EuclideanSpace.single j (1 : ℝ))) i
      have hop_le : ‖fderiv ℝ ψinv (ψ z)‖ ≤ (Kψinv : ℝ) := by
        refine ContinuousLinearMap.opNorm_le_bound _ Kψinv.coe_nonneg fun v => ?_
        have hderiv : HasDerivAt (fun t : ℝ => ψinv (ψ z + t • v)) (fderiv ℝ ψinv (ψ z) v) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => ψ z + t • v) v 0 := by
            have := (hasDerivAt_id (0 : ℝ)).smul_const v
            simpa using this.const_add (ψ z)
          have hfd : HasFDerivAt ψinv (fderiv ℝ ψinv (ψ z)) (ψ z + (0 : ℝ) • v) := by
            simpa using hdiff_ψinv.hasFDerivAt
          have hcomp := hfd.comp_hasDerivAt 0 h1
          simpa [Function.comp_def] using hcomp
        have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).norm
        refine le_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        rw [zero_add, zero_smul, add_zero, norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm]
        have hlip := hψinv_lip.dist_le_mul (ψ z + t • v) (ψ z)
        simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
        have h1 : |t|⁻¹ * dist (ψinv (ψ z + t • v)) (ψinv (ψ z)) ≤
            |t|⁻¹ * ((Kψinv : ℝ) * (|t| * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hlip) (inv_nonneg.mpr (abs_nonneg t))
        have h2 : |t|⁻¹ * ((Kψinv : ℝ) * (|t| * ‖v‖)) = (Kψinv : ℝ) * ‖v‖ := by
          field_simp [abs_ne_zero.mpr ht]
        linarith
      calc |(fderiv ℝ ψinv (ψ z) (EuclideanSpace.single j (1 : ℝ))) i|
          ≤ ‖fderiv ℝ ψinv (ψ z) (EuclideanSpace.single j (1 : ℝ))‖ := hcoord_le
        _ ≤ ‖fderiv ℝ ψinv (ψ z)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
            (fderiv ℝ ψinv (ψ z)).le_opNorm _
        _ = ‖fderiv ℝ ψinv (ψ z)‖ := by simp [PiLp.norm_single]
        _ ≤ (Kψinv : ℝ) := hop_le
    have hdet_le : |M.det| ≤ (Nat.factorial k : ℝ) * (Kψinv : ℝ) ^ k := by
      rw [Matrix.det_apply]
      calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i|
          ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin k), (Kψinv : ℝ) ^ k := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [Units.smul_def, zsmul_eq_mul, abs_mul,
                show |(Equiv.Perm.sign σ : ℝ)| = 1 by
                  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h],
                one_mul, Finset.abs_prod]
            calc ∏ i : Fin k, |M (σ i) i| ≤ ∏ _i : Fin k, (Kψinv : ℝ) := by
                  gcongr with i _
                  exact hM_entry (σ i) i
              _ = (Kψinv : ℝ) ^ k := by simp
        _ = (Nat.factorial k : ℝ) * (Kψinv : ℝ) ^ k := by
            simp [Finset.sum_const, Fintype.card_perm]
    exact ⟨hdet1, hdetM ▸ hdet_le⟩
  let sgn : EuclideanSpace ℝ (Fin k) → ℤ := fun z =>
    if 0 ≤ (fderiv ℝ ψ z).det then 1 else -1
  let m_comb : EuclideanSpace ℝ (Fin k) → ℤ := fun z =>
    if z ∈ A₁' then C₁.multiplicity z + sgn z * C₂.multiplicity (ψ z) else 0
  have hm_comb_int : Integrable (fun z => (m_comb z : ℝ)) (volume.restrict A₁) := by
    have hm₁_int : Integrable (fun z => (C₁.multiplicity z : ℝ)) (volume.restrict A₁) :=
      C₁.integrable.mono_measure (Measure.restrict_mono hA₁sub le_rfl)
    have hdet_aem : AEStronglyMeasurable (fun z => (fderiv ℝ ψ z).det) (volume.restrict A₁') := by
      let eB := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      have hcoord_aem : ∀ i j : Fin k,
          AEStronglyMeasurable (fun z => (fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) i)
            (volume.restrict A₁') := by
        intro i j
        have hlim : ∀ᵐ z ∂(volume.restrict A₁'),
            Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((ψ (z + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j (1 : ℝ))) i - (ψ z) i))
              atTop (nhds ((fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) i)) := by
          filter_upwards [ae_restrict_mem hA₁'_meas] with z hz'
          have hdiff := (hA₁'_good z hz').2.1
          have hderiv : HasDerivAt (fun t : ℝ => ψ (z + t • EuclideanSpace.single j (1 : ℝ)))
              (fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) 0 := by
            have h1 : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single j (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add z
            have hfd : HasFDerivAt ψ (fderiv ℝ ψ z) (z + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
              simpa using hdiff.hasFDerivAt
            have hcomp := hfd.comp_hasDerivAt 0 h1
            simpa [Function.comp_def] using hcomp
          have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
          have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              (Eventually.of_forall fun n => by
                rw [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity)
          have hcomp := (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).continuousAt.tendsto.comp
            (hsl.comp hseq)
          exact hcomp.congr fun n => by simp [inv_inv]
        refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hlim
        have hcont_n : Continuous (fun z : EuclideanSpace ℝ (Fin k) =>
            ((n : ℝ) + 1) * ((ψ (z + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single j (1 : ℝ))) i - (ψ z) i)) :=
          continuous_const.mul
            (((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).comp
              (hψ_lip.continuous.comp (continuous_id.add continuous_const))).sub
              ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).comp hψ_lip.continuous))
        exact hcont_n.aestronglyMeasurable
      have hdet_eq : (fun z => (fderiv ℝ ψ z).det) = fun z =>
          Matrix.det (Matrix.of fun i j : Fin k => (fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) i) := by
        ext z
        change LinearMap.det (fderiv ℝ ψ z).toLinearMap = _
        rw [← LinearMap.det_toMatrix eB]
        congr 1
      rw [hdet_eq]
      simp_rw [Matrix.det_apply]
      refine Finset.aestronglyMeasurable_fun_sum _ fun σ _ => ?_
      refine (Finset.aestronglyMeasurable_fun_prod _ fun i _ => ?_).const_smul _
      exact hcoord_aem (σ i) i
    have hsgn_aem : AEStronglyMeasurable (fun z => (sgn z : ℝ)) (volume.restrict A₁') := by
      let f_mk := hdet_aem.mk _
      have hf_meas : Measurable f_mk := hdet_aem.stronglyMeasurable_mk.measurable
      have hmeas_sgn : Measurable (fun z => if 0 ≤ f_mk z then (1 : ℝ) else -1) :=
        Measurable.ite (measurableSet_le measurable_const hf_meas) measurable_const measurable_const
      refine hmeas_sgn.aestronglyMeasurable.congr ?_
      filter_upwards [hdet_aem.ae_eq_mk] with z hz
      simp only [sgn, hz]
      split_ifs <;> norm_num
    have hm₂_int_A₂ : Integrable (fun w => (C₂.multiplicity w : ℝ)) (volume.restrict A₂) :=
      C₂.integrable.mono_measure (Measure.restrict_mono hA₂sub le_rfl)
    let m₂_mk := hm₂_int_A₂.aestronglyMeasurable.mk _
    have hm₂_mk_meas : Measurable m₂_mk := hm₂_int_A₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hm₂_ae_A₂ : (fun w => (C₂.multiplicity w : ℝ)) =ᵐ[volume.restrict A₂] m₂_mk :=
      hm₂_int_A₂.aestronglyMeasurable.ae_eq_mk
    have hm₂_ae_A₁' : (fun z => (C₂.multiplicity (ψ z) : ℝ)) =ᵐ[volume.restrict A₁'] (fun z => m₂_mk (ψ z)) := by
      have hnull_w : volume {w ∈ A₂ | (C₂.multiplicity w : ℝ) ≠ m₂_mk w} = 0 := by
        have h1 : ∀ᵐ w ∂(volume.restrict A₂), (C₂.multiplicity w : ℝ) = m₂_mk w := hm₂_ae_A₂
        rw [ae_restrict_iff' hA₂, ae_iff] at h1
        simpa [not_imp] using h1
      have hsub : {z ∈ A₁' | (C₂.multiplicity (ψ z) : ℝ) ≠ m₂_mk (ψ z)} ⊆
          ψinv '' {w ∈ A₂ | (C₂.multiplicity w : ℝ) ≠ m₂_mk w} := by
        intro z ⟨hz', hne⟩
        exact ⟨ψ z, ⟨hψ_A₁_mem z hz'.1, hne⟩, hψ_left_inv z hz'.1⟩
      have hnull_z := measure_mono_null hsub (lipschitz_image_null hψinv_lip hnull_w)
      change ∀ᵐ z ∂(volume.restrict A₁'), (C₂.multiplicity (ψ z) : ℝ) = m₂_mk (ψ z)
      rw [ae_restrict_iff' hA₁'_meas, ae_iff]
      simpa [not_imp] using hnull_z
    have hm₂ψ_aem : AEStronglyMeasurable (fun z => (C₂.multiplicity (ψ z) : ℝ)) (volume.restrict A₁') :=
      (hm₂_mk_meas.comp hψ_lip.continuous.measurable).aestronglyMeasurable.congr hm₂_ae_A₁'.symm
    have hm₂ψ_fin : HasFiniteIntegral (fun z => (C₂.multiplicity (ψ z) : ℝ)) (volume.restrict A₁') := by
      rw [HasFiniteIntegral]
      let Binv : ℝ := (Nat.factorial k : ℝ) * (Kψinv : ℝ) ^ k
      have hBinv_nn : 0 ≤ Binv := by positivity
      have hle_pt : ∀ᵐ z ∂(volume.restrict A₁'),
          ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ ≤
            ENNReal.ofReal Binv * (ENNReal.ofReal |(fderiv ℝ ψ z).det| * ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ) := by
        filter_upwards [ae_restrict_mem hA₁'_meas] with z hz'
        obtain ⟨hdet1, hdet_le⟩ := hdet_inv z hz'
        have h1 : (1 : ℝ) ≤ Binv * |(fderiv ℝ ψ z).det| := by
          have habs1 : |(fderiv ℝ ψinv (ψ z)).det| * |(fderiv ℝ ψ z).det| = 1 := by
            rw [← abs_mul, hdet1, abs_one]
          nlinarith [abs_nonneg (fderiv ℝ ψ z).det]
        have h2 : (1 : ENNReal) ≤ ENNReal.ofReal Binv * ENNReal.ofReal |(fderiv ℝ ψ z).det| := by
          rw [← ENNReal.ofReal_mul hBinv_nn, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal h1
        calc ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ = 1 * ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ := (one_mul _).symm
          _ ≤ (ENNReal.ofReal Binv * ENNReal.ofReal |(fderiv ℝ ψ z).det|) * ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ :=
              mul_le_mul_of_nonneg_right h2 bot_le
          _ = ENNReal.ofReal Binv * (ENNReal.ofReal |(fderiv ℝ ψ z).det| * ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ) :=
              mul_assoc _ _ _
      have hchg : ∫⁻ z in A₁', ENNReal.ofReal |(fderiv ℝ ψ z).det| * ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ =
          ∫⁻ w in ψ '' A₁', ‖(C₂.multiplicity w : ℝ)‖ₑ :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA₁'_meas
          (fun z hz' => (hA₁'_good z hz').2.1.hasFDerivAt.hasFDerivWithinAt)
          (hψ_injOn.mono hA₁'_sub) (fun w => ‖(C₂.multiplicity w : ℝ)‖ₑ)).symm
      calc ∫⁻ z in A₁', ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ
          ≤ ∫⁻ z in A₁', ENNReal.ofReal Binv * (ENNReal.ofReal |(fderiv ℝ ψ z).det| * ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ) :=
            lintegral_mono_ae hle_pt
        _ = ENNReal.ofReal Binv * ∫⁻ z in A₁', ENNReal.ofReal |(fderiv ℝ ψ z).det| * ‖(C₂.multiplicity (ψ z) : ℝ)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal Binv * ∫⁻ w in ψ '' A₁', ‖(C₂.multiplicity w : ℝ)‖ₑ := by rw [hchg]
        _ ≤ ENNReal.ofReal Binv * ∫⁻ w in A₂, ‖(C₂.multiplicity w : ℝ)‖ₑ := by
            gcongr
            exact Set.image_subset_iff.mpr fun z hz' => hψ_A₁_mem z hz'.1
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₂_int_A₂.2
    have hm₂ψ_int : Integrable (fun z => (sgn z : ℝ) * (C₂.multiplicity (ψ z) : ℝ)) (volume.restrict A₁') := by
      have hm₂ψ_base : Integrable (fun z => (C₂.multiplicity (ψ z) : ℝ)) (volume.restrict A₁') :=
        ⟨hm₂ψ_aem, hm₂ψ_fin⟩
      refine hm₂ψ_base.norm.mono' (hsgn_aem.mul hm₂ψ_aem) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hs1 : |(sgn z : ℝ)| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      rw [hs1, one_mul]
    have hrest_eq_m : volume.restrict A₁ = volume.restrict A₁' := by
      refine Measure.restrict_congr_set ?_
      change ∀ᵐ z ∂volume, (z ∈ A₁) = (z ∈ A₁')
      rw [ae_iff]
      have hsymm : {z | ¬ (z ∈ A₁) = (z ∈ A₁')} = A₁ \ A₁' := by
        ext z; constructor
        · intro h; by_cases hz : z ∈ A₁
          · exact ⟨hz, fun h' => h (propext ⟨fun _ => h', fun _ => hz⟩)⟩
          · exfalso; exact h (propext ⟨fun h1 => absurd h1 hz, fun h' => absurd (hA₁'_sub h') hz⟩)
        · rintro ⟨hz, hz'⟩ h; exact hz' (Eq.mp h hz)
      rwa [hsymm]
    rw [hrest_eq_m]
    have hsum_int : Integrable (fun z => (C₁.multiplicity z : ℝ) + (sgn z : ℝ) * (C₂.multiplicity (ψ z) : ℝ))
        (volume.restrict A₁') :=
      (hm₁_int.mono_measure (Measure.restrict_mono hA₁'_sub le_rfl)).add hm₂ψ_int
    refine hsum_int.congr ?_
    filter_upwards [ae_restrict_mem hA₁'_meas] with z hz'
    simp [m_comb, hz']
  let C_comb : IntegerChart X k :=
    { domain := A₁
      borel := hA₁
      bounded := C₁.bounded.subset hA₁sub
      param := fun z => C₁.param ⟨z.1, hA₁sub z.2⟩
      bilipschitz := ⟨L₁, U₁,
        LipschitzWith.of_dist_le_mul fun x y => hL₁.dist_le_mul ⟨x.1, hA₁sub x.2⟩ ⟨y.1, hA₁sub y.2⟩,
        AntilipschitzWith.of_le_mul_dist fun x y => hU₁.le_mul_dist ⟨x.1, hA₁sub x.2⟩ ⟨y.1, hA₁sub y.2⟩⟩
      multiplicity := m_comb
      integrable := hm_comb_int }
  refine ⟨C_comb, ?_, fun b π => ?_⟩
  · ext x; constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩; exact ⟨⟨z, hA₁sub hz⟩, hz, rfl⟩
    · rintro ⟨⟨z, _⟩, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  · by_cases hadm : AdmissibleTuple b π
    · simp only [IntegerChart.action, hadm, ↓reduceIte]
      have hK_all : ∃ K : NNReal, ∀ i : Fin k, LipschitzWith K (π i) := by
        choose K_of hK_of using hadm.2
        refine ⟨Finset.univ.sup K_of, fun i => (hK_of i).weaken (Finset.le_sup (Finset.mem_univ i))⟩
      rcases hK_all with ⟨K, hK⟩
      have hsc_eq₁ : ∀ z, C_comb.scalar b z = (C₁.restrict A₁ hA₁ hA₁sub).scalar b z := fun _ => rfl
      have hjac_eq₁ : ∀ z, C_comb.jacobian π z = (C₁.restrict A₁ hA₁ hA₁sub).jacobian π z := fun _ => rfl
      have hA₂_congr : volume.restrict A₂ = volume.restrict (ψ '' A₁') := by
        refine Measure.restrict_congr_set ?_
        change ∀ᵐ w ∂volume, (w ∈ A₂) = (w ∈ ψ '' A₁')
        rw [ae_iff]
        have hsub : ψ '' A₁' ⊆ A₂ := Set.image_subset_iff.mpr fun z hz' => hψ_A₁_mem z hz'.1
        have hsymm : {w | ¬ (w ∈ A₂) = (w ∈ ψ '' A₁')} = A₂ \ (ψ '' A₁') := by
          ext w; constructor
          · intro h; by_cases hw : w ∈ A₂
            · exact ⟨hw, fun h' => h (propext ⟨fun _ => h', fun _ => hw⟩)⟩
            · exfalso; exact h (propext ⟨fun h1 => absurd h1 hw, fun h' => absurd (hsub h') hw⟩)
          · rintro ⟨hw, hw'⟩ h; exact hw' (Eq.mp h hw)
        rwa [hsymm]
      have hA₁_congr : volume.restrict A₁ = volume.restrict A₁' := by
        refine Measure.restrict_congr_set ?_
        change ∀ᵐ z ∂volume, (z ∈ A₁) = (z ∈ A₁')
        rw [ae_iff]
        have hsymm : {z | ¬ (z ∈ A₁) = (z ∈ A₁')} = A₁ \ A₁' := by
          ext z; constructor
          · intro h; by_cases hz : z ∈ A₁
            · exact ⟨hz, fun h' => h (propext ⟨fun _ => h', fun _ => hz⟩)⟩
            · exfalso; exact h (propext ⟨fun h1 => absurd h1 hz, fun h' => absurd (hA₁'_sub h') hz⟩)
          · rintro ⟨hz, hz'⟩ h; exact hz' (Eq.mp h hz)
        rwa [hsymm]
      have hex_g₂ : ∀ i : Fin k, ∃ g : EuclideanSpace ℝ (Fin k) → ℝ,
          LipschitzWith (K * L₂) g ∧ ∀ w ∈ A₂, g w = (C₂.restrict A₂ hA₂ hA₂sub).scalar (π i) w := by
        intro i
        have hlip_on : LipschitzOnWith (K * L₂) ((C₂.restrict A₂ hA₂ hA₂sub).scalar (π i)) A₂ :=
          LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
            simp only [IntegerChart.scalar, IntegerChart.restrict, hx, hy, ↓reduceDIte, NNReal.coe_mul]
            calc dist (π i (C₂.param ⟨x, hA₂sub hx⟩)) (π i (C₂.param ⟨y, hA₂sub hy⟩))
                ≤ (K : ℝ) * dist (C₂.param ⟨x, hA₂sub hx⟩) (C₂.param ⟨y, hA₂sub hy⟩) := (hK i).dist_le_mul _ _
              _ ≤ (K : ℝ) * ((L₂ : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hL₂.dist_le_mul _ _) K.coe_nonneg
              _ = (K : ℝ) * (L₂ : ℝ) * dist x y := by ring
        exact mcshane_extend hlip_on
      choose g₂ hg₂_lip hg₂_eq using hex_g₂
      have hdiff_g₂_ae : ∀ᵐ z ∂(volume.restrict A₁'), ∀ i : Fin k, DifferentiableAt ℝ (g₂ i) (ψ z) := by
        rw [ae_all_iff]
        intro i
        have hnull_w : volume {w | ¬ DifferentiableAt ℝ (g₂ i) w} = 0 := by
          have := rademacher_ae_differentiableAt (hg₂_lip i)
          rwa [ae_iff] at this
        have hsub : {z ∈ A₁' | ¬ DifferentiableAt ℝ (g₂ i) (ψ z)} ⊆
            ψinv '' {w | ¬ DifferentiableAt ℝ (g₂ i) w} := fun z ⟨hz', hnd⟩ =>
          ⟨ψ z, hnd, hψ_left_inv z hz'.1⟩
        have hnull_z := measure_mono_null hsub (lipschitz_image_null hψinv_lip hnull_w)
        rw [ae_restrict_iff' hA₁'_meas, ae_iff]
        simpa [not_imp] using hnull_z
      have hjac_chain : ∀ᵐ z ∂(volume.restrict A₁'),
          |(fderiv ℝ ψ z).det| * (C₂.restrict A₂ hA₂ hA₂sub).jacobian π (ψ z) =
            (sgn z : ℝ) * (C₁.restrict A₁ hA₁ hA₁sub).jacobian π z := by
        filter_upwards [ae_restrict_mem hA₁'_meas, hdiff_g₂_ae] with z hz' hdg₂
        obtain ⟨hud₁, hdiff_ψ, hud₂, _hdiff_ψinv⟩ := hA₁'_good z hz'
        have hfderiv_eq₂ : ∀ i : Fin k,
            fderivWithin ℝ ((C₂.restrict A₂ hA₂ hA₂sub).scalar (π i)) A₂ (ψ z) =
              fderiv ℝ (g₂ i) (ψ z) := by
          intro i
          have h1 : HasFDerivWithinAt ((C₂.restrict A₂ hA₂ hA₂sub).scalar (π i))
              (fderiv ℝ (g₂ i) (ψ z)) A₂ (ψ z) :=
            (hdg₂ i).hasFDerivAt.hasFDerivWithinAt.congr
              (fun w hw => (hg₂_eq i w hw).symm) (hg₂_eq i (ψ z) (hψ_A₁_mem z hz'.1)).symm
          exact h1.fderivWithin hud₂
        have hfderiv_eq₁ : ∀ i : Fin k,
            fderivWithin ℝ ((C₁.restrict A₁ hA₁ hA₁sub).scalar (π i)) A₁ z =
              (fderiv ℝ (g₂ i) (ψ z)).comp (fderiv ℝ ψ z) := by
          intro i
          have hcomp : HasFDerivAt (g₂ i ∘ ψ) ((fderiv ℝ (g₂ i) (ψ z)).comp (fderiv ℝ ψ z)) z :=
            (hdg₂ i).hasFDerivAt.comp z hdiff_ψ.hasFDerivAt
          have hagree : ∀ x ∈ A₁, (C₁.restrict A₁ hA₁ hA₁sub).scalar (π i) x = (g₂ i ∘ ψ) x := by
            intro x hx
            rw [Function.comp_apply, hg₂_eq i (ψ x) (hψ_A₁_mem x hx)]
            simp only [IntegerChart.scalar, IntegerChart.restrict, hx, hψ_A₁_mem x hx, ↓reduceDIte]
            rw [hψ_param' x hx]
          exact (hcomp.hasFDerivWithinAt.congr hagree (hagree z hz'.1)).fderivWithin hud₁
        let eB := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
        let M₂ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i l =>
          (fderiv ℝ (g₂ i) (ψ z)) (EuclideanSpace.single l (1 : ℝ))
        let J : Matrix (Fin k) (Fin k) ℝ :=
          LinearMap.toMatrix eB eB (fderiv ℝ ψ z).toLinearMap
        have hM₁_mul : (Matrix.of fun i j : Fin k =>
            (fderivWithin ℝ ((C₁.restrict A₁ hA₁ hA₁sub).scalar (π i)) A₁ z) (EuclideanSpace.single j (1 : ℝ))) =
            M₂ * J := by
          ext i j
          simp only [Matrix.of_apply, Matrix.mul_apply, M₂, J, eB, LinearMap.toMatrix_apply]
          rw [hfderiv_eq₁ i]
          simp only [ContinuousLinearMap.comp_apply]
          have hv : fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ)) =
              ∑ l : Fin k, ((fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) l) •
                EuclideanSpace.single l (1 : ℝ) := by
            simpa using (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr
              (fderiv ℝ ψ z (EuclideanSpace.single j (1 : ℝ))) |>.symm
          conv_lhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
          simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
        have hdet₁ : (C₁.restrict A₁ hA₁ hA₁sub).jacobian π z = M₂.det * (fderiv ℝ ψ z).det := by
          change (Matrix.of fun i j : Fin k =>
            (fderivWithin ℝ ((C₁.restrict A₁ hA₁ hA₁sub).scalar (π i)) A₁ z) (EuclideanSpace.single j (1 : ℝ))).det = _
          rw [hM₁_mul, Matrix.det_mul, LinearMap.det_toMatrix eB]
        have hdet₂ : (C₂.restrict A₂ hA₂ hA₂sub).jacobian π (ψ z) = M₂.det := by
          change (Matrix.of fun i j : Fin k =>
            (fderivWithin ℝ ((C₂.restrict A₂ hA₂ hA₂sub).scalar (π i)) A₂ (ψ z)) (EuclideanSpace.single j (1 : ℝ))).det = _
          simp_rw [hfderiv_eq₂]; rfl
        rw [hdet₁, hdet₂]
        dsimp [sgn]
        by_cases hpos : 0 ≤ (fderiv ℝ ψ z).det
        · simp only [hpos, ↓reduceIte, Int.cast_one, one_mul, abs_of_nonneg hpos]; ring
        · push Not at hpos
          simp only [not_le.mpr hpos, ↓reduceIte, Int.cast_neg, Int.cast_one, abs_of_neg hpos]; ring
      have hI₂ : ∫ w in A₂, (C₂.multiplicity w : ℝ) * (C₂.restrict A₂ hA₂ hA₂sub).scalar b w *
            (C₂.restrict A₂ hA₂ hA₂sub).jacobian π w =
          ∫ z in A₁', (sgn z : ℝ) * (C₂.multiplicity (ψ z) : ℝ) *
            (C₁.restrict A₁ hA₁ hA₁sub).scalar b z * (C₁.restrict A₁ hA₁ hA₁sub).jacobian π z := by
        rw [hA₂_congr, integral_image_eq_integral_abs_det_fderiv_smul volume hA₁'_meas
          (fun z hz' => (hA₁'_good z hz').2.1.hasFDerivAt.hasFDerivWithinAt)
          (hψ_injOn.mono hA₁'_sub)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hA₁'_meas, hjac_chain] with z hz' hchain
        rw [smul_eq_mul]
        have hsc_b : (C₂.restrict A₂ hA₂ hA₂sub).scalar b (ψ z) =
            (C₁.restrict A₁ hA₁ hA₁sub).scalar b z := by
          simp only [IntegerChart.scalar, IntegerChart.restrict, hz'.1, hψ_A₁_mem z hz'.1, ↓reduceDIte]
          rw [hψ_param' z hz'.1]
        rw [hsc_b]
        calc |(fderiv ℝ ψ z).det| * ((C₂.multiplicity (ψ z) : ℝ) *
                (C₁.restrict A₁ hA₁ hA₁sub).scalar b z * (C₂.restrict A₂ hA₂ hA₂sub).jacobian π (ψ z))
            = (C₂.multiplicity (ψ z) : ℝ) * (C₁.restrict A₁ hA₁ hA₁sub).scalar b z *
                (|(fderiv ℝ ψ z).det| * (C₂.restrict A₂ hA₂ hA₂sub).jacobian π (ψ z)) := by ring
          _ = (C₂.multiplicity (ψ z) : ℝ) * (C₁.restrict A₁ hA₁ hA₁sub).scalar b z *
                ((sgn z : ℝ) * (C₁.restrict A₁ hA₁ hA₁sub).jacobian π z) := by rw [hchain]
          _ = (sgn z : ℝ) * (C₂.multiplicity (ψ z) : ℝ) *
                (C₁.restrict A₁ hA₁ hA₁sub).scalar b z * (C₁.restrict A₁ hA₁ hA₁sub).jacobian π z := by ring
      have hint_term : ∀ (m : EuclideanSpace ℝ (Fin k) → ℝ),
          Integrable m (volume.restrict A₁') →
          Integrable (fun z => m z * (C₁.restrict A₁ hA₁ hA₁sub).scalar b z *
            (C₁.restrict A₁ hA₁ hA₁sub).jacobian π z) (volume.restrict A₁') := by
        intro m hm
        rcases hadm.1.2 with ⟨M, hM⟩
        have hprops := integerChart_jacobian_ae_props (C₁.restrict A₁ hA₁ hA₁sub)
          (LipschitzWith.of_dist_le_mul fun x y => hL₁.dist_le_mul ⟨x.1, hA₁sub x.2⟩ ⟨y.1, hA₁sub y.2⟩) hK
        have hmeas_b : AEStronglyMeasurable ((C₁.restrict A₁ hA₁ hA₁sub).scalar b) (volume.restrict A₁') := by
          rcases hadm.1.1 with ⟨Kb, hKb⟩
          have hlip_b : LipschitzOnWith (Kb * L₁) ((C₁.restrict A₁ hA₁ hA₁sub).scalar b) A₁ :=
            LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
              simp only [IntegerChart.scalar, IntegerChart.restrict, hx, hy, ↓reduceDIte, NNReal.coe_mul]
              calc dist (b (C₁.param ⟨x, hA₁sub hx⟩)) (b (C₁.param ⟨y, hA₁sub hy⟩))
                  ≤ (Kb : ℝ) * dist (C₁.param ⟨x, hA₁sub hx⟩) (C₁.param ⟨y, hA₁sub hy⟩) := hKb.dist_le_mul _ _
                _ ≤ (Kb : ℝ) * ((L₁ : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hL₁.dist_le_mul _ _) Kb.coe_nonneg
                _ = (Kb : ℝ) * (L₁ : ℝ) * dist x y := by ring
          obtain ⟨gb, hgb_lip, hgb_eq⟩ := mcshane_extend hlip_b
          refine hgb_lip.continuous.aestronglyMeasurable.restrict.congr ?_
          filter_upwards [ae_restrict_mem hA₁'_meas] with z hz'
          exact hgb_eq z hz'.1
        have hprops' : ∀ᵐ z ∂(volume.restrict A₁'),
            |(C₁.restrict A₁ hA₁ hA₁sub).jacobian π z| ≤
              (Nat.factorial k : ℝ) * ((K : ℝ) * (L₁ : ℝ)) ^ k := by
          have := hprops.1
          change ∀ᵐ z ∂(volume.restrict A₁), _ at this
          rwa [hA₁_congr] at this
        have hmeas_j : AEStronglyMeasurable ((C₁.restrict A₁ hA₁ hA₁sub).jacobian π) (volume.restrict A₁') := by
          have := hprops.2.2
          change AEStronglyMeasurable _ (volume.restrict A₁) at this
          rwa [hA₁_congr] at this
        let Cbd : ℝ := max M 0 * ((Nat.factorial k : ℝ) * ((K : ℝ) * (L₁ : ℝ)) ^ k)
        refine (hm.norm.const_mul Cbd).mono' ((hm.aestronglyMeasurable.mul hmeas_b).mul hmeas_j) ?_
        filter_upwards [hprops', ae_restrict_mem hA₁'_meas] with z hjac hz'
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        have hb_le : |(C₁.restrict A₁ hA₁ hA₁sub).scalar b z| ≤ max M 0 := by
          simp only [IntegerChart.scalar, IntegerChart.restrict, hz'.1, ↓reduceDIte]
          exact (hM _).trans (le_max_left _ _)
        have h1' : |(C₁.restrict A₁ hA₁ hA₁sub).scalar b z| * |(C₁.restrict A₁ hA₁ hA₁sub).jacobian π z| ≤ Cbd :=
          mul_le_mul hb_le hjac (abs_nonneg _) (le_max_right _ _)
        calc |m z| * |(C₁.restrict A₁ hA₁ hA₁sub).scalar b z| * |(C₁.restrict A₁ hA₁ hA₁sub).jacobian π z|
            = (|(C₁.restrict A₁ hA₁ hA₁sub).scalar b z| * |(C₁.restrict A₁ hA₁ hA₁sub).jacobian π z|) * |m z| := by ring
          _ ≤ Cbd * |m z| := mul_le_mul_of_nonneg_right h1' (abs_nonneg _)
      have hm₁_A₁' : Integrable (fun z => (C₁.multiplicity z : ℝ)) (volume.restrict A₁') :=
        C₁.integrable.mono_measure (Measure.restrict_mono (hA₁'_sub.trans hA₁sub) le_rfl)
      have hm_comb_A₁' : Integrable (fun z => (m_comb z : ℝ)) (volume.restrict A₁') := by
        rwa [hA₁_congr] at hm_comb_int
      have hm₂_A₁' : Integrable (fun z => (sgn z : ℝ) * (C₂.multiplicity (ψ z) : ℝ)) (volume.restrict A₁') := by
        refine (hm_comb_A₁'.sub hm₁_A₁').congr ?_
        filter_upwards [ae_restrict_mem hA₁'_meas] with z hz'
        simp [m_comb, hz']
      change ∫ z in A₁, (m_comb z : ℝ) * C_comb.scalar b z * C_comb.jacobian π z =
        (∫ z in A₁, (C₁.multiplicity z : ℝ) * (C₁.restrict A₁ hA₁ hA₁sub).scalar b z *
          (C₁.restrict A₁ hA₁ hA₁sub).jacobian π z) +
        (∫ w in A₂, (C₂.multiplicity w : ℝ) * (C₂.restrict A₂ hA₂ hA₂sub).scalar b w *
          (C₂.restrict A₂ hA₂ hA₂sub).jacobian π w)
      rw [hI₂, hA₁_congr, ← integral_add (hint_term _ hm₁_A₁') (hint_term _ hm₂_A₁')]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hA₁'_meas] with z hz'
      simp only [m_comb, hz', ↓reduceIte, Int.cast_add, Int.cast_mul, hsc_eq₁, hjac_eq₁]
      ring
    · simp only [IntegerChart.action, hadm, ↓reduceIte, add_zero]
/-- Difference of two integer-rectifiable currents in a complete metric space is integer-rectifiable. -/
lemma integerRectifiable_sub {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    {T₁ T₂ : MetricFunctional X k}
    (h₁ : IntegerRectifiable T₁) (h₂ : IntegerRectifiable T₂) :
    IntegerRectifiable (currentSub T₁ T₂) := by
  classical
  rcases h₁ with ⟨C₁, hdisj₁, hcurr₁, hsumm₁, hsum₁⟩
  rcases h₂ with ⟨C₂_raw, hdisj₂_raw, hcurr₂_raw, hsumm₂_raw, hsum₂_raw⟩
  let C₂ : ℕ → IntegerChart X k := fun j => (C₂_raw j).neg
  have hdisj₂ : Pairwise (fun i j => Disjoint (Set.range (C₂ i).param) (Set.range (C₂ j).param)) :=
    hdisj₂_raw
  have hcurr₂ : ∀ j, IsMetricCurrent (C₂ j).action := fun j => by
    have hneg : (C₂ j).action = currentSub 0 (C₂_raw j).action := by
      ext b π; simp [C₂, IntegerChart.neg_action, currentSub]
    rw [hneg]
    refine isMetricCurrent_sub ?_ (hcurr₂_raw j)
    exact
      { offDomain := fun _ _ _ => rfl
        linearFirst := fun _ _ _ _ _ _ _ _ => by simp
        linearCoord := fun _ _ _ _ _ _ _ _ => by simp
        sequentialContinuity := fun _ _ _ _ _ _ => tendsto_const_nhds
        locality := fun _ _ _ _ => rfl
        finiteMass := ⟨0, inferInstance, fun _ _ _ _ => by simp⟩ }
  have hmass₂_eq : ∀ j, currentMass (C₂ j).action = currentMass (C₂_raw j).action := fun j => by
    unfold currentMass
    congr 1; ext r
    refine exists_congr fun μ => and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor <;> intro h b π hb hπ <;> simpa [C₂, IntegerChart.neg_action, abs_neg] using h b π hb hπ
  have hsumm₂ : Summable (fun j => currentMass (C₂ j).action) := by
    simp_rw [hmass₂_eq]; exact hsumm₂_raw
  have hrange_meas : ∀ (C : IntegerChart X k), MeasurableSet (Set.range C.param) ∧
      ∀ S : Set X, MeasurableSet S → MeasurableSet {z : EuclideanSpace ℝ (Fin k) |
        ∃ hz : z ∈ C.domain, C.param ⟨z, hz⟩ ∈ S} := by
    intro C
    rcases C.bilipschitz with ⟨L, U, hL, hU⟩
    obtain ⟨ext, hL_ext, _hU_ext, hext_eq, _hmeas_emb, hB_meas⟩ := bilipschitz_closed_extension hL hU
    refine ⟨?_, fun S hS => ?_⟩
    · have heq : Set.range C.param = C.param '' {z : C.domain | z.1 ∈ C.domain} := by
        ext x; simp
      rw [heq]; exact hB_meas C.domain C.borel subset_rfl
    · by_cases hne : C.domain.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        let ext_all : EuclideanSpace ℝ (Fin k) → X := fun z =>
          if hz : z ∈ closure C.domain then ext ⟨z, hz⟩ else C.param ⟨z₀, hz₀⟩
        have hext_meas : Measurable ext_all :=
          Measurable.dite hL_ext.continuous.measurable measurable_const isClosed_closure.measurableSet
        have heq : {z : EuclideanSpace ℝ (Fin k) | ∃ hz : z ∈ C.domain, C.param ⟨z, hz⟩ ∈ S} =
            C.domain ∩ ext_all ⁻¹' S := by
          ext z; constructor
          · rintro ⟨hz, hmem⟩
            refine ⟨hz, ?_⟩
            simp only [Set.mem_preimage, ext_all, subset_closure hz, ↓reduceDIte]
            rwa [hext_eq ⟨z, hz⟩]
          · rintro ⟨hz, hmem⟩
            refine ⟨hz, ?_⟩
            simp only [Set.mem_preimage, ext_all, subset_closure hz, ↓reduceDIte] at hmem
            rwa [hext_eq ⟨z, hz⟩] at hmem
        rw [heq]; exact C.borel.inter (hext_meas hS)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have : {z : EuclideanSpace ℝ (Fin k) | ∃ hz : z ∈ C.domain, C.param ⟨z, hz⟩ ∈ S} = ∅ := by
          ext z; simp [hne]
        rw [this]; exact MeasurableSet.empty
  let R₁ : ℕ → Set X := fun i => Set.range (C₁ i).param
  let R₂ : ℕ → Set X := fun j => Set.range (C₂ j).param
  let U₁ : Set X := ⋃ i, R₁ i
  let U₂ : Set X := ⋃ j, R₂ j
  have hR₁_meas : ∀ i, MeasurableSet (R₁ i) := fun i => (hrange_meas (C₁ i)).1
  have hR₂_meas : ∀ j, MeasurableSet (R₂ j) := fun j => (hrange_meas (C₂ j)).1
  have hU₁_meas : MeasurableSet U₁ := MeasurableSet.iUnion hR₁_meas
  have hU₂_meas : MeasurableSet U₂ := MeasurableSet.iUnion hR₂_meas
  let A₁_out : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun i =>
    {z | ∃ hz : z ∈ (C₁ i).domain, (C₁ i).param ⟨z, hz⟩ ∈ U₂ᶜ}
  let A₂_out : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun j =>
    {w | ∃ hw : w ∈ (C₂ j).domain, (C₂ j).param ⟨w, hw⟩ ∈ U₁ᶜ}
  let A₁_in : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun i j =>
    {z | ∃ hz : z ∈ (C₁ i).domain, (C₁ i).param ⟨z, hz⟩ ∈ R₂ j}
  let A₂_in : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun i j =>
    {w | ∃ hw : w ∈ (C₂ j).domain, (C₂ j).param ⟨w, hw⟩ ∈ R₁ i}
  have hA₁_out_m : ∀ i, MeasurableSet (A₁_out i) := fun i => (hrange_meas (C₁ i)).2 _ hU₂_meas.compl
  have hA₂_out_m : ∀ j, MeasurableSet (A₂_out j) := fun j => (hrange_meas (C₂ j)).2 _ hU₁_meas.compl
  have hA₁_in_m : ∀ i j, MeasurableSet (A₁_in i j) := fun i j => (hrange_meas (C₁ i)).2 _ (hR₂_meas j)
  have hA₂_in_m : ∀ i j, MeasurableSet (A₂_in i j) := fun i j => (hrange_meas (C₂ j)).2 _ (hR₁_meas i)
  have hA₁_out_sub : ∀ i, A₁_out i ⊆ (C₁ i).domain := fun _ _ ⟨hz, _⟩ => hz
  have hA₂_out_sub : ∀ j, A₂_out j ⊆ (C₂ j).domain := fun _ _ ⟨hw, _⟩ => hw
  have hA₁_in_sub : ∀ i j, A₁_in i j ⊆ (C₁ i).domain := fun _ _ _ ⟨hz, _⟩ => hz
  have hA₂_in_sub : ∀ i j, A₂_in i j ⊆ (C₂ j).domain := fun _ _ _ ⟨hw, _⟩ => hw
  let D₁ : ℕ → IntegerChart X k := fun i => (C₁ i).restrict (A₁_out i) (hA₁_out_m i) (hA₁_out_sub i)
  let D₂ : ℕ → IntegerChart X k := fun j => (C₂ j).restrict (A₂_out j) (hA₂_out_m j) (hA₂_out_sub j)
  have h_overlap : ∀ i j,
      (C₁ i).param '' {z : (C₁ i).domain | z.1 ∈ A₁_in i j} =
      (C₂ j).param '' {w : (C₂ j).domain | w.1 ∈ A₂_in i j} := by
    intro i j; ext x; constructor
    · rintro ⟨z, ⟨hz, hxR₂⟩, rfl⟩
      rcases hxR₂ with ⟨w, hweq⟩
      exact ⟨w, ⟨w.2, ⟨z, hweq.symm⟩⟩, hweq⟩
    · rintro ⟨w, ⟨hw, hxR₁⟩, rfl⟩
      rcases hxR₁ with ⟨z, hzeq⟩
      exact ⟨z, ⟨z.2, ⟨w, hzeq.symm⟩⟩, hzeq⟩
  have hex_comb := fun i j => integerChart_overlap_combine (C₁ i) (C₂ j)
    (A₁_in i j) (A₂_in i j) (hA₁_in_m i j) (hA₁_in_sub i j) (hA₂_in_m i j) (hA₂_in_sub i j)
    (h_overlap i j)
  choose D₁₂ hD₁₂_range hD₁₂_act using hex_comb
  have hD₁_range : ∀ i, Set.range (D₁ i).param = R₁ i \ U₂ := by
    intro i; ext x; constructor
    · rintro ⟨⟨z, hz, hxU₂⟩, rfl⟩; exact ⟨⟨⟨z, hz⟩, rfl⟩, hxU₂⟩
    · rintro ⟨⟨⟨z, hz⟩, rfl⟩, hxU₂⟩; exact ⟨⟨z, hz, hxU₂⟩, rfl⟩
  have hD₂_range : ∀ j, Set.range (D₂ j).param = R₂ j \ U₁ := by
    intro j; ext x; constructor
    · rintro ⟨⟨w, hw, hxU₁⟩, rfl⟩; exact ⟨⟨⟨w, hw⟩, rfl⟩, hxU₁⟩
    · rintro ⟨⟨⟨w, hw⟩, rfl⟩, hxU₁⟩; exact ⟨⟨w, hw, hxU₁⟩, rfl⟩
  have hD₁₂_range' : ∀ i j, Set.range (D₁₂ i j).param = R₁ i ∩ R₂ j := by
    intro i j; rw [hD₁₂_range i j]; ext x; constructor
    · rintro ⟨z, ⟨hz, hxR₂⟩, rfl⟩; exact ⟨⟨z, rfl⟩, hxR₂⟩
    · rintro ⟨⟨z, rfl⟩, hxR₂⟩; exact ⟨z, ⟨z.2, hxR₂⟩, rfl⟩
  let R₁_in : ℕ → ℕ → IntegerChart X k := fun i j =>
    (C₁ i).restrict (A₁_in i j) (hA₁_in_m i j) (hA₁_in_sub i j)
  let R₂_in : ℕ → ℕ → IntegerChart X k := fun i j =>
    (C₂ j).restrict (A₂_in i j) (hA₂_in_m i j) (hA₂_in_sub i j)
  have hD₁_curr : ∀ i, IsMetricCurrent (D₁ i).action := fun i =>
    (integerChart_restrict_current_and_controls (C₁ i) (hcurr₁ i) _ _ _).2.1
  have hD₂_curr : ∀ j, IsMetricCurrent (D₂ j).action := fun j =>
    (integerChart_restrict_current_and_controls (C₂ j) (hcurr₂ j) _ _ _).2.1
  have hR₁_in_curr : ∀ i j, IsMetricCurrent (R₁_in i j).action := fun i j =>
    (integerChart_restrict_current_and_controls (C₁ i) (hcurr₁ i) _ _ _).2.1
  have hR₂_in_curr : ∀ i j, IsMetricCurrent (R₂_in i j).action := fun i j =>
    (integerChart_restrict_current_and_controls (C₂ j) (hcurr₂ j) _ _ _).2.1
  have hD₁₂_curr : ∀ i j, IsMetricCurrent (D₁₂ i j).action := fun i j => by
    have hact : (D₁₂ i j).action = currentSub (R₁_in i j).action (fun b π => -(R₂_in i j).action b π) := by
      ext b π; dsimp only [currentSub, R₁_in, R₂_in]; rw [hD₁₂_act i j]; ring
    rw [hact]
    refine isMetricCurrent_sub (hR₁_in_curr i j) ?_
    have hneg : (fun b π => -(R₂_in i j).action b π) = currentSub 0 (R₂_in i j).action := by
      ext b π; simp [currentSub]
    rw [hneg]
    refine isMetricCurrent_sub ?_ (hR₂_in_curr i j)
    exact
      { offDomain := fun _ _ _ => rfl
        linearFirst := fun _ _ _ _ _ _ _ _ => by simp
        linearCoord := fun _ _ _ _ _ _ _ _ => by simp
        sequentialContinuity := fun _ _ _ _ _ _ => tendsto_const_nhds
        locality := fun _ _ _ _ => rfl
        finiteMass := ⟨0, inferInstance, fun _ _ _ _ => by simp⟩ }
  have hmass_part₁ : ∀ i,
      Summable (fun j => currentMass (R₁_in i j).action) ∧
      currentMass (D₁ i).action + ∑' j, currentMass (R₁_in i j).action ≤ currentMass (C₁ i).action := by
    intro i
    let seq : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun n =>
      match n with
      | 0 => A₁_out i
      | j + 1 => A₁_in i j
    have hseq_m : ∀ n, MeasurableSet (seq n) := fun n => by cases n <;> simp [seq, hA₁_out_m, hA₁_in_m]
    have hseq_sub : ∀ n, seq n ⊆ (C₁ i).domain := fun n => by cases n <;> simp [seq, hA₁_out_sub, hA₁_in_sub]
    have hseq_disj : Pairwise (fun n₁ n₂ => Disjoint (seq n₁) (seq n₂)) := by
      intro n₁ n₂ hne
      rw [Set.disjoint_left]
      cases n₁ <;> cases n₂
      · exact absurd rfl hne
      · rename_i j; rintro z ⟨hz, hxU₂⟩ ⟨_, hxR₂⟩
        exact hxU₂ (Set.mem_iUnion.mpr ⟨j, hxR₂⟩)
      · rename_i j; rintro z ⟨hz, hxR₂⟩ ⟨_, hxU₂⟩
        exact hxU₂ (Set.mem_iUnion.mpr ⟨j, hxR₂⟩)
      · rename_i j₁ j₂; rintro z ⟨hz, hx1⟩ ⟨_, hx2⟩
        exact Set.disjoint_left.mp (hdisj₂ (fun h => hne (congrArg Nat.succ h))) hx1 hx2
    obtain ⟨hs, hle⟩ := integerChart_restrict_mass_tsum_le (C₁ i) (hcurr₁ i) seq hseq_m hseq_sub hseq_disj
    rw [hs.tsum_eq_zero_add] at hle
    have hs1 : Summable (fun j => currentMass (R₁_in i j).action) := by
      have := (summable_nat_add_iff 1).mpr hs
      simpa only [seq, R₁_in] using this
    have hle1 : currentMass (D₁ i).action + ∑' j, currentMass (R₁_in i j).action ≤ currentMass (C₁ i).action := by
      simpa only [seq, D₁, R₁_in] using hle
    exact ⟨hs1, hle1⟩
  have hmass_part₂ : ∀ j,
      Summable (fun i => currentMass (R₂_in i j).action) ∧
      currentMass (D₂ j).action + ∑' i, currentMass (R₂_in i j).action ≤ currentMass (C₂ j).action := by
    intro j
    let seq : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun n =>
      match n with
      | 0 => A₂_out j
      | i + 1 => A₂_in i j
    have hseq_m : ∀ n, MeasurableSet (seq n) := fun n => by cases n <;> simp [seq, hA₂_out_m, hA₂_in_m]
    have hseq_sub : ∀ n, seq n ⊆ (C₂ j).domain := fun n => by cases n <;> simp [seq, hA₂_out_sub, hA₂_in_sub]
    have hseq_disj : Pairwise (fun n₁ n₂ => Disjoint (seq n₁) (seq n₂)) := by
      intro n₁ n₂ hne
      rw [Set.disjoint_left]
      cases n₁ <;> cases n₂
      · exact absurd rfl hne
      · rename_i i; rintro w ⟨hw, hxU₁⟩ ⟨_, hxR₁⟩
        exact hxU₁ (Set.mem_iUnion.mpr ⟨i, hxR₁⟩)
      · rename_i i; rintro w ⟨hw, hxR₁⟩ ⟨_, hxU₁⟩
        exact hxU₁ (Set.mem_iUnion.mpr ⟨i, hxR₁⟩)
      · rename_i i₁ i₂; rintro w ⟨hw, hx1⟩ ⟨_, hx2⟩
        exact Set.disjoint_left.mp (hdisj₁ (fun h => hne (congrArg Nat.succ h))) hx1 hx2
    obtain ⟨hs, hle⟩ := integerChart_restrict_mass_tsum_le (C₂ j) (hcurr₂ j) seq hseq_m hseq_sub hseq_disj
    rw [hs.tsum_eq_zero_add] at hle
    have hs1 : Summable (fun i => currentMass (R₂_in i j).action) := by
      have := (summable_nat_add_iff 1).mpr hs
      simpa only [seq, R₂_in] using this
    have hle1 : currentMass (D₂ j).action + ∑' i, currentMass (R₂_in i j).action ≤ currentMass (C₂ j).action := by
      simpa only [seq, D₂, R₂_in] using hle
    exact ⟨hs1, hle1⟩
  have hD₁_summ : Summable (fun i => currentMass (D₁ i).action) :=
    hsumm₁.of_nonneg_of_le (fun _ => currentMass_nonneg _) fun i =>
      le_trans (le_add_of_nonneg_right (tsum_nonneg fun _ => currentMass_nonneg _)) (hmass_part₁ i).2
  have hD₂_summ : Summable (fun j => currentMass (D₂ j).action) :=
    hsumm₂.of_nonneg_of_le (fun _ => currentMass_nonneg _) fun j =>
      le_trans (le_add_of_nonneg_right (tsum_nonneg fun _ => currentMass_nonneg _)) (hmass_part₂ j).2
  have hR₁_in_summ : Summable (fun p : ℕ × ℕ => currentMass (R₁_in p.1 p.2).action) := by
    refine (summable_prod_of_nonneg (fun _ => currentMass_nonneg _)).mpr ⟨fun i => (hmass_part₁ i).1, ?_⟩
    exact hsumm₁.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => currentMass_nonneg _) fun i =>
      le_trans (le_add_of_nonneg_left (currentMass_nonneg _)) (hmass_part₁ i).2
  have hR₂_in_summ : Summable (fun p : ℕ × ℕ => currentMass (R₂_in p.1 p.2).action) := by
    have hsw : Summable (fun p : ℕ × ℕ => currentMass (R₂_in p.2 p.1).action) := by
      refine (summable_prod_of_nonneg (fun _ => currentMass_nonneg _)).mpr ⟨fun j => (hmass_part₂ j).1, ?_⟩
      exact hsumm₂.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => currentMass_nonneg _) fun j =>
        le_trans (le_add_of_nonneg_left (currentMass_nonneg _)) (hmass_part₂ j).2
    have hcomp : Summable ((fun p : ℕ × ℕ => currentMass (R₂_in p.2 p.1).action) ∘ Prod.swap) :=
      hsw.comp_injective Prod.swap_injective
    exact hcomp
  have hD₁₂_mass_le : ∀ p : ℕ × ℕ,
      currentMass (D₁₂ p.1 p.2).action ≤ currentMass (R₁_in p.1 p.2).action + currentMass (R₂_in p.1 p.2).action := by
    intro p
    have hact : (D₁₂ p.1 p.2).action =
        currentSub (R₁_in p.1 p.2).action (fun b π => -(R₂_in p.1 p.2).action b π) := by
      ext b π; dsimp only [currentSub, R₁_in, R₂_in]; rw [hD₁₂_act p.1 p.2]; ring
    rw [hact]
    have hmass_neg : currentMass (fun b π => -(R₂_in p.1 p.2).action b π) = currentMass (R₂_in p.1 p.2).action := by
      unfold currentMass
      congr 1; ext r
      refine exists_congr fun μ => and_congr_right fun _ => and_congr_left fun _ => ?_
      constructor <;> intro h b π hb hπ <;> simpa [abs_neg] using h b π hb hπ
    have hneg_curr : IsMetricCurrent (fun b π => -(R₂_in p.1 p.2).action b π) := by
      have hneg : (fun b π => -(R₂_in p.1 p.2).action b π) = currentSub 0 (R₂_in p.1 p.2).action := by
        ext b π; simp [currentSub]
      rw [hneg]
      refine isMetricCurrent_sub ?_ (hR₂_in_curr p.1 p.2)
      exact
        { offDomain := fun _ _ _ => rfl
          linearFirst := fun _ _ _ _ _ _ _ _ => by simp
          linearCoord := fun _ _ _ _ _ _ _ _ => by simp
          sequentialContinuity := fun _ _ _ _ _ _ => tendsto_const_nhds
          locality := fun _ _ _ _ => rfl
          finiteMass := ⟨0, inferInstance, fun _ _ _ _ => by simp⟩ }
    have hsub := currentMass_sub_le (hR₁_in_curr p.1 p.2) hneg_curr
    rwa [hmass_neg] at hsub
  have hD₁₂_summ : Summable (fun p : ℕ × ℕ => currentMass (D₁₂ p.1 p.2).action) :=
    (hR₁_in_summ.add hR₂_in_summ).of_nonneg_of_le (fun _ => currentMass_nonneg _) hD₁₂_mass_le
  have hhasSum_sum : ∀ {α β : Type} {f : α ⊕ β → ℝ} {a b : ℝ},
      HasSum (fun x => f (Sum.inl x)) a → HasSum (fun y => f (Sum.inr y)) b → HasSum f (a + b) := by
    intro α β f a b ha hb
    let f₁ : α ⊕ β → ℝ := fun s => Sum.elim (fun x => f (Sum.inl x)) (fun _ => 0) s
    let f₂ : α ⊕ β → ℝ := fun s => Sum.elim (fun _ => 0) (fun y => f (Sum.inr y)) s
    have h1 : HasSum f₁ a :=
      (Function.Injective.hasSum_iff Sum.inl_injective (f := f₁) (by
        intro s hs; rcases s with x | y
        · exact (hs ⟨x, rfl⟩).elim
        · rfl)).mp ha
    have h2 : HasSum f₂ b :=
      (Function.Injective.hasSum_iff Sum.inr_injective (f := f₂) (by
        intro s hs; rcases s with x | y
        · rfl
        · exact (hs ⟨y, rfl⟩).elim)).mp hb
    have hsum_eq : (fun s => f₁ s + f₂ s) = f :=
      funext fun s => by rcases s with x | y <;> simp [f₁, f₂]
    rw [← hsum_eq]
    exact h1.add h2
  let ι : ℕ ≃ (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) := (Denumerable.eqv ((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ))).symm
  let D_all : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) → IntegerChart X k := fun s =>
    match s with
    | Sum.inl (Sum.inl i) => D₁ i
    | Sum.inl (Sum.inr j) => D₂ j
    | Sum.inr p => D₁₂ p.1 p.2
  refine ⟨fun n => D_all (ι n), ?_, ?_, ?_, fun b π => ?_⟩
  · -- Pairwise disjointness of ranges
    have hdisj_all : Pairwise (fun s₁ s₂ => Disjoint (Set.range (D_all s₁).param) (Set.range (D_all s₂).param)) := by
      intro s₁ s₂ hne
      rw [Set.disjoint_left]
      rcases s₁ with (i₁ | j₁) | ⟨i₁, j₁⟩ <;> rcases s₂ with (i₂ | j₂) | ⟨i₂, j₂⟩
      · intro x hx1 hx2
        rw [hD₁_range] at hx1 hx2
        exact Set.disjoint_left.mp (hdisj₁ fun h => hne (by subst h; rfl)) hx1.1 hx2.1
      · intro x hx1 hx2
        rw [hD₁_range] at hx1; rw [hD₂_range] at hx2
        exact hx1.2 (Set.mem_iUnion.mpr ⟨j₂, hx2.1⟩)
      · intro x hx1 hx2
        rw [hD₁_range] at hx1; rw [hD₁₂_range'] at hx2
        exact hx1.2 (Set.mem_iUnion.mpr ⟨j₂, hx2.2⟩)
      · intro x hx1 hx2
        rw [hD₂_range] at hx1; rw [hD₁_range] at hx2
        exact hx1.2 (Set.mem_iUnion.mpr ⟨i₂, hx2.1⟩)
      · intro x hx1 hx2
        rw [hD₂_range] at hx1 hx2
        exact Set.disjoint_left.mp (hdisj₂ fun h => hne (by subst h; rfl)) hx1.1 hx2.1
      · intro x hx1 hx2
        rw [hD₂_range] at hx1; rw [hD₁₂_range'] at hx2
        exact hx1.2 (Set.mem_iUnion.mpr ⟨i₂, hx2.1⟩)
      · intro x hx1 hx2
        rw [hD₁₂_range'] at hx1; rw [hD₁_range] at hx2
        exact hx2.2 (Set.mem_iUnion.mpr ⟨j₁, hx1.2⟩)
      · intro x hx1 hx2
        rw [hD₁₂_range'] at hx1; rw [hD₂_range] at hx2
        exact hx2.2 (Set.mem_iUnion.mpr ⟨i₁, hx1.1⟩)
      · intro x hx1 hx2
        rw [hD₁₂_range'] at hx1 hx2
        by_cases hi : i₁ = i₂
        · subst hi
          have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
          exact Set.disjoint_left.mp (hdisj₂ hj) hx1.2 hx2.2
        · exact Set.disjoint_left.mp (hdisj₁ hi) hx1.1 hx2.1
    exact fun n₁ n₂ hne => hdisj_all (fun h => hne (ι.injective h))
  · -- Each chart action is a metric current
    intro n
    dsimp only
    rcases hι : ι n with (i | j) | ⟨i, j⟩
    · exact hD₁_curr i
    · exact hD₂_curr j
    · exact hD₁₂_curr i j
  · -- Summability of masses
    have hsumm_inl : Summable (fun s : ℕ ⊕ ℕ => currentMass (D_all (Sum.inl s)).action) :=
      (hhasSum_sum (f := fun s : ℕ ⊕ ℕ => currentMass (D_all (Sum.inl s)).action)
        hD₁_summ.hasSum hD₂_summ.hasSum).summable
    have hsumm_all : Summable (fun s => currentMass (D_all s).action) :=
      (hhasSum_sum (f := fun s => currentMass (D_all s).action)
        hsumm_inl.hasSum hD₁₂_summ.hasSum).summable
    exact hsumm_all.comp_injective ι.injective
  · -- Pointwise identity `currentSub T₁ T₂ b π = ∑' n, (D_all (ι n)).action b π`
    by_cases hadm : AdmissibleTuple b π
    · rcases hadm.1.2 with ⟨M, hM⟩
      have hK_all : ∃ K : NNReal, ∀ i : Fin k, LipschitzWith K (π i) := by
        choose K_of hK_of using hadm.2
        refine ⟨Finset.univ.sup K_of, fun i => (hK_of i).weaken (Finset.le_sup (Finset.mem_univ i))⟩
      rcases hK_all with ⟨K, hK⟩
      let Cfac : ℝ := max M 0 * (max (K : ℝ) 1) ^ k
      have heval_le : ∀ {T : MetricFunctional X k}, IsMetricCurrent T → |T b π| ≤ Cfac * currentMass T :=
        fun hT => isMetricCurrent_eval_le hT b π M K hadm.1 hM hK
      have hs_D₁ : Summable (fun i => (D₁ i).action b π) :=
        Summable.of_norm ((hD₁_summ.mul_left Cfac).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun i => by simpa [Real.norm_eq_abs] using heval_le (hD₁_curr i))
      have hs_D₂ : Summable (fun j => (D₂ j).action b π) :=
        Summable.of_norm ((hD₂_summ.mul_left Cfac).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun j => by simpa [Real.norm_eq_abs] using heval_le (hD₂_curr j))
      have hs_R₁ : Summable (fun p : ℕ × ℕ => (R₁_in p.1 p.2).action b π) :=
        Summable.of_norm ((hR₁_in_summ.mul_left Cfac).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun p => by simpa [Real.norm_eq_abs] using heval_le (hR₁_in_curr p.1 p.2))
      have hs_R₂ : Summable (fun p : ℕ × ℕ => (R₂_in p.1 p.2).action b π) :=
        Summable.of_norm ((hR₂_in_summ.mul_left Cfac).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun p => by simpa [Real.norm_eq_abs] using heval_le (hR₂_in_curr p.1 p.2))
      have hs_D₁₂ : Summable (fun p : ℕ × ℕ => (D₁₂ p.1 p.2).action b π) := by
        have hact_eq : (fun p : ℕ × ℕ => (D₁₂ p.1 p.2).action b π) =
            fun p => (R₁_in p.1 p.2).action b π + (R₂_in p.1 p.2).action b π :=
          funext fun p => hD₁₂_act p.1 p.2 b π
        rw [hact_eq]; exact hs_R₁.add hs_R₂
      have hdecomp₁ : ∀ i, (C₁ i).action b π = (D₁ i).action b π + ∑' j, (R₁_in i j).action b π := by
        intro i
        rcases (C₁ i).bilipschitz with ⟨L, _U, hL, _hU⟩
        have hprops := integerChart_jacobian_ae_props (C₁ i) hL hK
        let f : EuclideanSpace ℝ (Fin k) → ℝ := fun z =>
          ((C₁ i).multiplicity z : ℝ) * (C₁ i).scalar b z * (C₁ i).jacobian π z
        have hf_int : Integrable f (volume.restrict (C₁ i).domain) := by
          rcases hadm.1.1 with ⟨Kb, hKb⟩
          have hmeas_b : AEStronglyMeasurable ((C₁ i).scalar b) (volume.restrict (C₁ i).domain) := by
            have hlip_b : LipschitzOnWith (Kb * L) ((C₁ i).scalar b) (C₁ i).domain :=
              LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
                simp only [IntegerChart.scalar, hx, hy, ↓reduceDIte, NNReal.coe_mul]
                calc dist (b ((C₁ i).param ⟨x, hx⟩)) (b ((C₁ i).param ⟨y, hy⟩))
                    ≤ (Kb : ℝ) * dist ((C₁ i).param ⟨x, hx⟩) ((C₁ i).param ⟨y, hy⟩) := hKb.dist_le_mul _ _
                  _ ≤ (Kb : ℝ) * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hL.dist_le_mul _ _) Kb.coe_nonneg
                  _ = (Kb : ℝ) * (L : ℝ) * dist x y := by ring
            obtain ⟨gb, hgb_lip, hgb_eq⟩ := mcshane_extend hlip_b
            refine hgb_lip.continuous.aestronglyMeasurable.restrict.congr ?_
            filter_upwards [ae_restrict_mem (C₁ i).borel] with z hz; exact hgb_eq z hz
          let Cbd : ℝ := max M 0 * ((Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k)
          refine ((C₁ i).integrable.norm.const_mul Cbd).mono'
            (((C₁ i).integrable.aestronglyMeasurable.mul hmeas_b).mul hprops.2.2) ?_
          filter_upwards [hprops.1, ae_restrict_mem (C₁ i).borel] with z hjac hz
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
          have hb_le : |(C₁ i).scalar b z| ≤ max M 0 := by
            simp only [IntegerChart.scalar, hz, ↓reduceDIte]; exact (hM _).trans (le_max_left _ _)
          have h1' : |(C₁ i).scalar b z| * |(C₁ i).jacobian π z| ≤ Cbd :=
            mul_le_mul hb_le hjac (abs_nonneg _) (le_max_right _ _)
          calc |((C₁ i).multiplicity z : ℝ)| * |(C₁ i).scalar b z| * |(C₁ i).jacobian π z|
              = (|(C₁ i).scalar b z| * |(C₁ i).jacobian π z|) * |((C₁ i).multiplicity z : ℝ)| := by ring
            _ ≤ Cbd * |((C₁ i).multiplicity z : ℝ)| := mul_le_mul_of_nonneg_right h1' (abs_nonneg _)
        have hrest_f : ∀ (A : Set (EuclideanSpace ℝ (Fin k))) (hA : MeasurableSet A) (hAsub : A ⊆ (C₁ i).domain),
            ((C₁ i).restrict A hA hAsub).action b π = ∫ z in A, f z := by
          intro A hA hAsub
          simp only [IntegerChart.action, hadm, ↓reduceIte]
          refine setIntegral_congr_ae hA ?_
          filter_upwards [ae_restrict_iff' hA |>.mp (hprops.2.1 A hA hAsub)] with z hz hzA
          change z ∈ A at hzA
          have hsc : ((C₁ i).restrict A hA hAsub).scalar b z = (C₁ i).scalar b z := by
            simp only [IntegerChart.scalar, IntegerChart.restrict, hzA, hAsub hzA, ↓reduceDIte]
          simp only [f, hsc, hz hzA]
          rfl
        let seq : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun n =>
          match n with | 0 => A₁_out i | j + 1 => A₁_in i j
        have hseq_m : ∀ n, MeasurableSet (seq n) := fun n => by cases n <;> simp [seq, hA₁_out_m, hA₁_in_m]
        have hseq_disj : Pairwise (fun n₁ n₂ => Disjoint (seq n₁) (seq n₂)) := by
          intro n₁ n₂ hne; rw [Set.disjoint_left]
          cases n₁ <;> cases n₂
          · exact absurd rfl hne
          · rename_i j; rintro z ⟨hz, hxU₂⟩ ⟨_, hxR₂⟩; exact hxU₂ (Set.mem_iUnion.mpr ⟨j, hxR₂⟩)
          · rename_i j; rintro z ⟨hz, hxR₂⟩ ⟨_, hxU₂⟩; exact hxU₂ (Set.mem_iUnion.mpr ⟨j, hxR₂⟩)
          · rename_i j₁ j₂; rintro z ⟨hz, hx1⟩ ⟨_, hx2⟩
            exact Set.disjoint_left.mp (hdisj₂ (fun h => hne (congrArg Nat.succ h))) hx1 hx2
        have hseq_union : (⋃ n, seq n) = (C₁ i).domain := by
          ext z; constructor
          · rintro ⟨_, ⟨n, rfl⟩, hz⟩; cases n
            · exact hA₁_out_sub i hz
            · exact hA₁_in_sub i _ hz
          · intro hz
            by_cases hxU₂ : (C₁ i).param ⟨z, hz⟩ ∈ U₂
            · rcases Set.mem_iUnion.mp hxU₂ with ⟨j, hj⟩
              exact Set.mem_iUnion.mpr ⟨j + 1, ⟨hz, hj⟩⟩
            · exact Set.mem_iUnion.mpr ⟨0, ⟨hz, hxU₂⟩⟩
        have hint_sum : IntegrableOn f (⋃ n, seq n) volume := by rwa [hseq_union]
        have hhas := hasSum_integral_iUnion hseq_m hseq_disj hint_sum
        have h1 : (C₁ i).action b π = ∑' n, ∫ z in seq n, f z := by
          simp only [IntegerChart.action, hadm, ↓reduceIte]
          rw [← hseq_union]; exact hhas.tsum_eq.symm
        rw [h1, hhas.summable.tsum_eq_zero_add]
        simp only [seq]
        rw [← hrest_f (A₁_out i) (hA₁_out_m i) (hA₁_out_sub i)]
        change (D₁ i).action b π + _ = (D₁ i).action b π + _
        congr 1
        refine tsum_congr fun j => ?_
        exact (hrest_f (A₁_in i j) (hA₁_in_m i j) (hA₁_in_sub i j)).symm
      have hdecomp₂ : ∀ j, (C₂ j).action b π = (D₂ j).action b π + ∑' i, (R₂_in i j).action b π := by
        intro j
        rcases (C₂ j).bilipschitz with ⟨L, _U, hL, _hU⟩
        have hprops := integerChart_jacobian_ae_props (C₂ j) hL hK
        let f : EuclideanSpace ℝ (Fin k) → ℝ := fun w =>
          ((C₂ j).multiplicity w : ℝ) * (C₂ j).scalar b w * (C₂ j).jacobian π w
        have hf_int : Integrable f (volume.restrict (C₂ j).domain) := by
          rcases hadm.1.1 with ⟨Kb, hKb⟩
          have hmeas_b : AEStronglyMeasurable ((C₂ j).scalar b) (volume.restrict (C₂ j).domain) := by
            have hlip_b : LipschitzOnWith (Kb * L) ((C₂ j).scalar b) (C₂ j).domain :=
              LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
                simp only [IntegerChart.scalar, hx, hy, ↓reduceDIte, NNReal.coe_mul]
                calc dist (b ((C₂ j).param ⟨x, hx⟩)) (b ((C₂ j).param ⟨y, hy⟩))
                    ≤ (Kb : ℝ) * dist ((C₂ j).param ⟨x, hx⟩) ((C₂ j).param ⟨y, hy⟩) := hKb.dist_le_mul _ _
                  _ ≤ (Kb : ℝ) * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hL.dist_le_mul _ _) Kb.coe_nonneg
                  _ = (Kb : ℝ) * (L : ℝ) * dist x y := by ring
            obtain ⟨gb, hgb_lip, hgb_eq⟩ := mcshane_extend hlip_b
            refine hgb_lip.continuous.aestronglyMeasurable.restrict.congr ?_
            filter_upwards [ae_restrict_mem (C₂ j).borel] with w hw; exact hgb_eq w hw
          let Cbd : ℝ := max M 0 * ((Nat.factorial k : ℝ) * ((K : ℝ) * (L : ℝ)) ^ k)
          refine ((C₂ j).integrable.norm.const_mul Cbd).mono'
            (((C₂ j).integrable.aestronglyMeasurable.mul hmeas_b).mul hprops.2.2) ?_
          filter_upwards [hprops.1, ae_restrict_mem (C₂ j).borel] with w hjac hw
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
          have hb_le : |(C₂ j).scalar b w| ≤ max M 0 := by
            simp only [IntegerChart.scalar, hw, ↓reduceDIte]; exact (hM _).trans (le_max_left _ _)
          have h1' : |(C₂ j).scalar b w| * |(C₂ j).jacobian π w| ≤ Cbd :=
            mul_le_mul hb_le hjac (abs_nonneg _) (le_max_right _ _)
          calc |((C₂ j).multiplicity w : ℝ)| * |(C₂ j).scalar b w| * |(C₂ j).jacobian π w|
              = (|(C₂ j).scalar b w| * |(C₂ j).jacobian π w|) * |((C₂ j).multiplicity w : ℝ)| := by ring
            _ ≤ Cbd * |((C₂ j).multiplicity w : ℝ)| := mul_le_mul_of_nonneg_right h1' (abs_nonneg _)
        have hrest_f : ∀ (A : Set (EuclideanSpace ℝ (Fin k))) (hA : MeasurableSet A) (hAsub : A ⊆ (C₂ j).domain),
            ((C₂ j).restrict A hA hAsub).action b π = ∫ w in A, f w := by
          intro A hA hAsub
          simp only [IntegerChart.action, hadm, ↓reduceIte]
          refine setIntegral_congr_ae hA ?_
          filter_upwards [ae_restrict_iff' hA |>.mp (hprops.2.1 A hA hAsub)] with w hw hwA
          change w ∈ A at hwA
          have hsc : ((C₂ j).restrict A hA hAsub).scalar b w = (C₂ j).scalar b w := by
            simp only [IntegerChart.scalar, IntegerChart.restrict, hwA, hAsub hwA, ↓reduceDIte]
          simp only [f, hsc, hw hwA]
          rfl
        let seq : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun n =>
          match n with | 0 => A₂_out j | i + 1 => A₂_in i j
        have hseq_m : ∀ n, MeasurableSet (seq n) := fun n => by cases n <;> simp [seq, hA₂_out_m, hA₂_in_m]
        have hseq_disj : Pairwise (fun n₁ n₂ => Disjoint (seq n₁) (seq n₂)) := by
          intro n₁ n₂ hne; rw [Set.disjoint_left]
          cases n₁ <;> cases n₂
          · exact absurd rfl hne
          · rename_i i; rintro w ⟨hw, hxU₁⟩ ⟨_, hxR₁⟩; exact hxU₁ (Set.mem_iUnion.mpr ⟨i, hxR₁⟩)
          · rename_i i; rintro w ⟨hw, hxR₁⟩ ⟨_, hxU₁⟩; exact hxU₁ (Set.mem_iUnion.mpr ⟨i, hxR₁⟩)
          · rename_i i₁ i₂; rintro w ⟨hw, hx1⟩ ⟨_, hx2⟩
            exact Set.disjoint_left.mp (hdisj₁ (fun h => hne (congrArg Nat.succ h))) hx1 hx2
        have hseq_union : (⋃ n, seq n) = (C₂ j).domain := by
          ext w; constructor
          · rintro ⟨_, ⟨n, rfl⟩, hw⟩; cases n
            · exact hA₂_out_sub j hw
            · exact hA₂_in_sub _ j hw
          · intro hw
            by_cases hxU₁ : (C₂ j).param ⟨w, hw⟩ ∈ U₁
            · rcases Set.mem_iUnion.mp hxU₁ with ⟨i, hi⟩
              exact Set.mem_iUnion.mpr ⟨i + 1, ⟨hw, hi⟩⟩
            · exact Set.mem_iUnion.mpr ⟨0, ⟨hw, hxU₁⟩⟩
        have hint_sum : IntegrableOn f (⋃ n, seq n) volume := by rwa [hseq_union]
        have hhas := hasSum_integral_iUnion hseq_m hseq_disj hint_sum
        have h1 : (C₂ j).action b π = ∑' n, ∫ w in seq n, f w := by
          simp only [IntegerChart.action, hadm, ↓reduceIte]
          rw [← hseq_union]; exact hhas.tsum_eq.symm
        rw [h1, hhas.summable.tsum_eq_zero_add]
        simp only [seq]
        rw [← hrest_f (A₂_out j) (hA₂_out_m j) (hA₂_out_sub j)]
        change (D₂ j).action b π + _ = (D₂ j).action b π + _
        congr 1
        refine tsum_congr fun i => ?_
        exact (hrest_f (A₂_in i j) (hA₂_in_m i j) (hA₂_in_sub i j)).symm
      have hs_R₁_inner : ∀ i, Summable (fun j => (R₁_in i j).action b π) := fun i =>
        hs_R₁.prod_factor i
      have hs_R₂_swap : Summable (fun p : ℕ × ℕ => (R₂_in p.2 p.1).action b π) :=
        hs_R₂.comp_injective (i := Prod.swap) Prod.swap_injective
      have hs_R₂_inner : ∀ j, Summable (fun i => (R₂_in i j).action b π) := fun j =>
        hs_R₂_swap.prod_factor j
      have hs_R₁_row : Summable (fun i => ∑' j, (R₁_in i j).action b π) := by
        refine Summable.of_norm ((hsumm₁.mul_left Cfac).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_)
        have hle1 : ‖∑' j, (R₁_in i j).action b π‖ ≤ ∑' j, ‖(R₁_in i j).action b π‖ :=
          norm_tsum_le_tsum_norm (hs_R₁_inner i).norm
        have hle2 : ∑' j, ‖(R₁_in i j).action b π‖ ≤ ∑' j, Cfac * currentMass (R₁_in i j).action :=
          Summable.tsum_le_tsum (fun j => by simpa [Real.norm_eq_abs] using heval_le (hR₁_in_curr i j))
            (hs_R₁_inner i).norm ((hmass_part₁ i).1.mul_left Cfac)
        rw [tsum_mul_left] at hle2
        exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left
          (le_trans (le_add_of_nonneg_left (currentMass_nonneg _)) (hmass_part₁ i).2) (by dsimp [Cfac]; positivity)))
      have hs_R₂_col : Summable (fun j => ∑' i, (R₂_in i j).action b π) := by
        refine Summable.of_norm ((hsumm₂.mul_left Cfac).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_)
        have hle1 : ‖∑' i, (R₂_in i j).action b π‖ ≤ ∑' i, ‖(R₂_in i j).action b π‖ :=
          norm_tsum_le_tsum_norm (hs_R₂_inner j).norm
        have hle2 : ∑' i, ‖(R₂_in i j).action b π‖ ≤ ∑' i, Cfac * currentMass (R₂_in i j).action :=
          Summable.tsum_le_tsum (fun i => by simpa [Real.norm_eq_abs] using heval_le (hR₂_in_curr i j))
            (hs_R₂_inner j).norm ((hmass_part₂ j).1.mul_left Cfac)
        rw [tsum_mul_left] at hle2
        exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left
          (le_trans (le_add_of_nonneg_left (currentMass_nonneg _)) (hmass_part₂ j).2) (by dsimp [Cfac]; positivity)))
      have htsum_ι : (∑' n, (D_all (ι n)).action b π) =
          (∑' i, (D₁ i).action b π) + (∑' j, (D₂ j).action b π) + (∑' p : ℕ × ℕ, (D₁₂ p.1 p.2).action b π) := by
        rw [Equiv.tsum_eq ι (fun s => (D_all s).action b π)]
        have hhas_inl : HasSum (fun s : ℕ ⊕ ℕ => (D_all (Sum.inl s)).action b π)
            ((∑' i, (D₁ i).action b π) + (∑' j, (D₂ j).action b π)) :=
          hhasSum_sum (f := fun s : ℕ ⊕ ℕ => (D_all (Sum.inl s)).action b π)
            hs_D₁.hasSum hs_D₂.hasSum
        exact (hhasSum_sum (f := fun s => (D_all s).action b π) hhas_inl hs_D₁₂.hasSum).tsum_eq
      rw [htsum_ι, currentSub, hsum₁ b π, hsum₂_raw b π, sub_eq_add_neg, ← tsum_neg]
      have hC₂_neg : (fun j => -(C₂_raw j).action b π) = fun j => (C₂ j).action b π := by
        ext j; exact (IntegerChart.neg_action (C₂_raw j) b π).symm
      rw [hC₂_neg]
      simp_rw [hdecomp₁, hdecomp₂]
      rw [hs_D₁.tsum_add hs_R₁_row, hs_D₂.tsum_add hs_R₂_col]
      have hR₁_prod : (∑' i, ∑' j, (R₁_in i j).action b π) = ∑' p : ℕ × ℕ, (R₁_in p.1 p.2).action b π :=
        (hs_R₁.tsum_prod' hs_R₁_inner).symm
      have hR₂_prod : (∑' j, ∑' i, (R₂_in i j).action b π) = ∑' p : ℕ × ℕ, (R₂_in p.1 p.2).action b π := by
        rw [← hs_R₂_swap.tsum_prod' hs_R₂_inner]
        exact Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (fun p : ℕ × ℕ => (R₂_in p.1 p.2).action b π)
      have hD₁₂_split : (∑' p : ℕ × ℕ, (D₁₂ p.1 p.2).action b π) =
          (∑' p : ℕ × ℕ, (R₁_in p.1 p.2).action b π) + (∑' p : ℕ × ℕ, (R₂_in p.1 p.2).action b π) := by
        have hact_eq : (fun p : ℕ × ℕ => (D₁₂ p.1 p.2).action b π) =
            fun p => (R₁_in p.1 p.2).action b π + (R₂_in p.1 p.2).action b π :=
          funext fun p => hD₁₂_act p.1 p.2 b π
        rw [hact_eq]; exact hs_R₁.tsum_add hs_R₂
      rw [hR₁_prod, hR₂_prod, hD₁₂_split]
      ring
    · -- Off-domain: both sides are `0`.
      have h1 : ∀ i, (C₁ i).action b π = 0 := fun i => by simp [IntegerChart.action, hadm]
      have h2 : ∀ j, (C₂_raw j).action b π = 0 := fun j => by simp [IntegerChart.action, hadm]
      have h3 : ∀ n, (D_all (ι n)).action b π = 0 := fun n => by simp [IntegerChart.action, hadm]
      simp [currentSub, hsum₁, hsum₂_raw, h1, h2, h3]
/-- Difference of two integral currents in a complete metric space is an integral current. -/
lemma isIntegralCurrent_sub {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    {T₁ T₂ : MetricFunctional X k}
    (h₁ : IsIntegralCurrent k T₁) (h₂ : IsIntegralCurrent k T₂) :
    IsIntegralCurrent k (currentSub T₁ T₂) := by
  cases k with
  | zero =>
    exact ⟨isMetricCurrent_sub h₁.1 h₂.1, integerRectifiable_sub h₁.2 h₂.2⟩
  | succ k =>
    refine ⟨isMetricCurrent_sub h₁.1 h₂.1, integerRectifiable_sub h₁.2.1 h₂.2.1, ?_, ?_⟩
    · rw [currentBoundarySucc_sub]
      exact isMetricCurrent_sub h₁.2.2.1 h₂.2.2.1
    · rw [currentBoundarySucc_sub]
      exact integerRectifiable_sub h₁.2.2.2 h₂.2.2.2
/-- Triangle inequality for Kleiner–Lang filling density (`ENNReal`-valued, unconditional). -/
theorem fillingDensity_sub_triangle {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (p : X) (r : ℝ) (hr : 0 < r) (T₁ T₂ : MetricFunctional X 2) :
    fillingDensity p r (currentSub T₁ T₂) ≤ fillingDensity p r T₁ + fillingDensity p r T₂ := by
  by_cases h1 : fillingDensity p r T₁ = ⊤
  · rw [h1, top_add]; exact le_top
  by_cases h2 : fillingDensity p r T₂ = ⊤
  · rw [h2, add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ENNReal) < (ε : ENNReal) / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
  have hlt1 : fillingDensity p r T₁ < fillingDensity p r T₁ + (ε : ENNReal) / 2 :=
    ENNReal.lt_add_right h1 hε2.ne'
  have hlt2 : fillingDensity p r T₂ < fillingDensity p r T₂ + (ε : ENNReal) / 2 :=
    ENNReal.lt_add_right h2 hε2.ne'
  obtain ⟨V₁, hV₁_int, hV₁_cs, hV₁_fill, hV₁_lt⟩ := exists_filling_lt hlt1
  obtain ⟨V₂, hV₂_int, hV₂_cs, hV₂_fill, hV₂_lt⟩ := exists_filling_lt hlt2
  have hsub_int : IsIntegralCurrent 3 (currentSub V₁ V₂) := isIntegralCurrent_sub hV₁_int hV₂_int
  have hsub_cs : CompactlySupportedCurrent (currentSub V₁ V₂) := compactlySupported_sub hV₁_cs hV₂_cs
  have hsub_fill : ∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r →
      currentSub T₁ T₂ b π = currentBoundarySucc (currentSub V₁ V₂) b π := by
    intro b π hadm hsupp
    rw [currentBoundarySucc_sub, currentSub, currentSub,
        hV₁_fill b π hadm hsupp, hV₂_fill b π hadm hsupp]
  have hle := fillingDensity_le_of_filling hsub_int hsub_cs hsub_fill
  have hmass := currentMass_sub_le hV₁_int.1 hV₂_int.1
  have hdiv : currentMass (currentSub V₁ V₂) / r ^ 3 ≤
      currentMass V₁ / r ^ 3 + currentMass V₂ / r ^ 3 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hmass (by positivity)
  calc fillingDensity p r (currentSub T₁ T₂)
      ≤ ENNReal.ofReal (currentMass (currentSub V₁ V₂) / r ^ 3) := hle
    _ ≤ ENNReal.ofReal (currentMass V₁ / r ^ 3 + currentMass V₂ / r ^ 3) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ = ENNReal.ofReal (currentMass V₁ / r ^ 3) + ENNReal.ofReal (currentMass V₂ / r ^ 3) :=
        ENNReal.ofReal_add (div_nonneg (currentMass_nonneg _) (by positivity))
          (div_nonneg (currentMass_nonneg _) (by positivity))
    _ ≤ (fillingDensity p r T₁ + (ε : ENNReal) / 2) + (fillingDensity p r T₂ + (ε : ENNReal) / 2) :=
        add_le_add hV₁_lt.le hV₂_lt.le
    _ = fillingDensity p r T₁ + fillingDensity p r T₂ + ((ε : ENNReal) / 2 + (ε : ENNReal) / 2) := by ring
    _ = fillingDensity p r T₁ + fillingDensity p r T₂ + (ε : ENNReal) := by rw [ENNReal.add_halves]
end FillingDensity
/-! ### Section 5: Flat Half-Plane Criterion and `prop:rt_half_plane` -/
section HalfPlaneProp
/-- Elementary CAT(0) flat half-plane criterion (proved directly from `IsCAT0 X` alone, with zero
external inputs): if `Ψ : ℍ → X` is `1`-Lipschitz, preserves radial distances from `0` to `p`,
and maps `∂ℍ = ℝ × {0}` isometrically onto a geodesic line, then `Ψ` is an isometric embedding
(`IsFlatHalfPlane Ψ`). -/
theorem isFlatHalfPlane_of_lip_radial_line {X : Type*} [MetricSpace X]
    (hcat : IsCAT0 X) (p : X) (Ψ : HalfPlane → X)
    (hlip : LipschitzWith 1 Ψ)
    (hrad : ∀ z : HalfPlane, dist p (Ψ z) = ‖z.1‖)
    (hline : ∀ s t : ℝ,
      dist (Ψ ⟨EuclideanSpace.single 0 s, by simp [EuclideanSpace.single]⟩)
           (Ψ ⟨EuclideanSpace.single 0 t, by simp [EuclideanSpace.single]⟩) = |s - t|) :
    IsFlatHalfPlane Ψ := by
  let bdy : ℝ → HalfPlane := fun s => ⟨EuclideanSpace.single 0 s, by simp [EuclideanSpace.single]⟩
  have h0_eq : Ψ (bdy 0) = p := by
    have h1 := hrad (bdy 0)
    have hnorm0 : ‖(bdy 0).1‖ = 0 := by
      simp [bdy, EuclideanSpace.single]
    rw [hnorm0, dist_eq_zero] at h1
    exact h1.symm
  have hdist_bdy_sq : ∀ (s : ℝ) (z : HalfPlane),
      dist (bdy s) z ^ 2 = (z.1 0 - s) ^ 2 + (z.1 1) ^ 2 := by
    intro s z
    change dist (bdy s).1 z.1 ^ 2 = _
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : (bdy s).1 0 = s := by simp [bdy, EuclideanSpace.single]
    have h1 : (bdy s).1 1 = 0 := by simp [bdy, EuclideanSpace.single]
    rw [h0, h1]
    simp only [Real.dist_eq, sq_abs, zero_sub, neg_sq]
    ring
  have hnorm_sq : ∀ z : HalfPlane, ‖z.1‖ ^ 2 = (z.1 0) ^ 2 + (z.1 1) ^ 2 := by
    intro z
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hfrom_bdy : ∀ (s : ℝ) (z : HalfPlane), dist (Ψ (bdy s)) (Ψ z) = dist (bdy s) z := by
    intro s z
    by_cases hs : s = 0
    · subst hs
      rw [h0_eq, hrad z]
      have hsq : dist (bdy 0) z ^ 2 = ‖z.1‖ ^ 2 := by
        rw [hdist_bdy_sq, hnorm_sq]; ring
      nlinarith [dist_nonneg (x := bdy 0) (y := z), norm_nonneg z.1]
    · let γ : ℝ → X := fun t => Ψ (bdy ((2 * t - 1) * s))
      have hγ : IsGeodesicSegment (Ψ (bdy (-s))) (Ψ (bdy s)) γ := by
        refine ⟨by simp [γ], by dsimp only [γ]; congr 2; ring, fun t₁ _ t₂ _ => ?_⟩
        dsimp only [γ]
        rw [hline, hline]
        have hsub : (2 * t₁ - 1) * s - (2 * t₂ - 1) * s = (t₁ - t₂) * (2 * s) := by ring
        have hsub2 : -s - s = -(2 * s) := by ring
        rw [hsub, hsub2, abs_mul, abs_neg]
      obtain ⟨η, hη⟩ := hcat.1 (Ψ (bdy (-s))) (Ψ z)
      have hcn := hcat.2 (Ψ (bdy (-s))) (Ψ (bdy s)) (Ψ z) γ η hγ hη
        (1 / 2) (by constructor <;> norm_num) 1 (by constructor <;> norm_num)
      have hmid : γ (1 / 2) = p := by
        dsimp only [γ]
        have : (2 * (1 / 2 : ℝ) - 1) * s = 0 := by ring
        rw [this, h0_eq]
      rw [hmid, hη.2.1, hrad z] at hcn
      have hseg_d : dist (Ψ (bdy (-s))) (Ψ (bdy s)) ^ 2 = 4 * s ^ 2 := by
        rw [hline]
        have : -s - s = -(2 * s) := by ring
        rw [this, abs_neg, sq_abs]; ring
      have hlip_neg : dist (Ψ (bdy (-s))) (Ψ z) ≤ dist (bdy (-s)) z := by
        simpa using hlip.dist_le_mul (bdy (-s)) z
      have hlip_pos : dist (Ψ (bdy s)) (Ψ z) ≤ dist (bdy s) z := by
        simpa using hlip.dist_le_mul (bdy s) z
      have hsq_neg : dist (Ψ (bdy (-s))) (Ψ z) ^ 2 ≤ dist (bdy (-s)) z ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hlip_neg 2
      have hsq_pos : dist (Ψ (bdy s)) (Ψ z) ^ 2 ≤ dist (bdy s) z ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hlip_pos 2
      have h_id : (dist (bdy (-s)) z ^ 2 + dist (bdy s) z ^ 2) / 2 - s ^ 2 = ‖z.1‖ ^ 2 := by
        rw [hdist_bdy_sq (-s) z, hdist_bdy_sq s z, hnorm_sq z]; ring
      have hsq_eq : dist (Ψ (bdy s)) (Ψ z) ^ 2 = dist (bdy s) z ^ 2 := by
        nlinarith
      nlinarith [dist_nonneg (x := Ψ (bdy s)) (y := Ψ z), dist_nonneg (x := bdy s) (y := z)]
  have hlt_y : ∀ z₁ z₂ : HalfPlane, z₁.1 1 < z₂.1 1 → dist (Ψ z₁) (Ψ z₂) = dist z₁ z₂ := by
    intro z₁ z₂ hlt
    have hdy_pos : 0 < z₂.1 1 - z₁.1 1 := sub_pos.mpr hlt
    let t : ℝ := z₁.1 1 / (z₂.1 1 - z₁.1 1)
    have ht_nn : 0 ≤ t := div_nonneg z₁.2 hdy_pos.le
    let s₀ : ℝ := z₁.1 0 - t * (z₂.1 0 - z₁.1 0)
    let w : HalfPlane := bdy s₀
    have hvec1 : z₁.1 - w.1 = t • (z₂.1 - z₁.1) := by
      have hw0 : w.1 0 = s₀ := by simp [w, bdy, EuclideanSpace.single]
      have hw1 : w.1 1 = 0 := by simp [w, bdy, EuclideanSpace.single]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw0, s₀]
        ring
      · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw1, sub_zero, t]
        rw [div_mul_cancel₀ _ hdy_pos.ne']
    have hvec2 : z₂.1 - w.1 = (1 + t) • (z₂.1 - z₁.1) := by
      have : z₂.1 - w.1 = (z₂.1 - z₁.1) + (z₁.1 - w.1) := by abel
      rw [this, hvec1, add_smul, one_smul]
    have hd1 : dist w z₁ = t * dist z₁ z₂ := by
      change dist w.1 z₁.1 = t * dist z₁.1 z₂.1
      rw [dist_comm w.1 z₁.1, dist_eq_norm, hvec1, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht_nn, dist_comm z₁.1 z₂.1, dist_eq_norm]
    have hd2 : dist w z₂ = (1 + t) * dist z₁ z₂ := by
      change dist w.1 z₂.1 = (1 + t) * dist z₁.1 z₂.1
      rw [dist_comm w.1 z₂.1, dist_eq_norm, hvec2, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), dist_comm z₁.1 z₂.1, dist_eq_norm]
    have hcollin : dist w z₂ = dist w z₁ + dist z₁ z₂ := by
      rw [hd1, hd2]; ring
    have hle_lip : dist (Ψ z₁) (Ψ z₂) ≤ dist z₁ z₂ := by
      simpa using hlip.dist_le_mul z₁ z₂
    have htri := dist_triangle (Ψ w) (Ψ z₁) (Ψ z₂)
    rw [hfrom_bdy s₀ z₂, hfrom_bdy s₀ z₁] at htri
    linarith
  refine Isometry.of_dist_eq fun z₁ z₂ => ?_
  rcases lt_trichotomy (z₁.1 1) (z₂.1 1) with hlt | heq | hgt
  · exact hlt_y z₁ z₂ hlt
  · let z₂_seq : ℕ → HalfPlane := fun n =>
      ⟨z₂.1 + (1 / ((n : ℝ) + 1)) • EuclideanSpace.single 1 1, by
        have hs1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by
          simp [EuclideanSpace.single]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs1, mul_one]
        linarith [z₂.2, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    have hlim_z : Tendsto z₂_seq atTop (nhds z₂) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop N] with n hn
      change dist (z₂_seq n).1 z₂.1 < ε
      rw [dist_eq_norm]
      have hsub : (z₂_seq n).1 - z₂.1 = (1 / ((n : ℝ) + 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        simp [z₂_seq]
      rw [hsub, norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity),
          norm_one, mul_one]
      have hn_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hmul := (div_lt_iff₀ hε).mp (hN.trans_le hn_le)
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
    have hlim_lhs : Tendsto (fun n => dist (Ψ z₁) (Ψ (z₂_seq n))) atTop (nhds (dist (Ψ z₁) (Ψ z₂))) :=
      tendsto_const_nhds.dist (hlip.continuous.continuousAt.tendsto.comp hlim_z)
    have hlim_rhs : Tendsto (fun n => dist z₁ (z₂_seq n)) atTop (nhds (dist z₁ z₂)) :=
      tendsto_const_nhds.dist hlim_z
    have heq_n : ∀ n, dist (Ψ z₁) (Ψ (z₂_seq n)) = dist z₁ (z₂_seq n) := fun n =>
      hlt_y z₁ (z₂_seq n) (by
        have hs1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by
          simp [EuclideanSpace.single]
        simp only [z₂_seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs1, mul_one, ← heq]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    exact tendsto_nhds_unique (hlim_lhs.congr heq_n) hlim_rhs
  · rw [dist_comm (Ψ z₁), dist_comm z₁]; exact hlt_y z₂ z₁ hgt
/-- Sturm's 4-point inequality in any CAT(0) space:
`d(p, y)² + d(q, x)² ≤ d(p, x)² + d(q, y)² + 2 d(p, q) d(x, y)`. -/
lemma cat0_quadrilateral {X : Type*} [MetricSpace X] (hcat : IsCAT0 X) (p q x y : X) :
    dist p y ^ 2 + dist q x ^ 2 ≤
      dist p x ^ 2 + dist q y ^ 2 + 2 * dist p q * dist x y := by
  by_cases hpq : dist p q = 0
  · have := dist_eq_zero.mp hpq; subst this; simp [add_comm]
  by_cases hxy : dist x y = 0
  · have := dist_eq_zero.mp hxy; subst this; simp
  have hpq_pos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm hpq)
  have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
  let t : ℝ := dist p q / (dist p q + dist x y)
  have ht_pos : 0 < t := div_pos hpq_pos (add_pos hpq_pos hxy_pos)
  have ht_lt1 : t < 1 := (div_lt_one (add_pos hpq_pos hxy_pos)).mpr (by linarith)
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  obtain ⟨γ, hγ⟩ := hcat.1 p y
  obtain ⟨ηx, hηx⟩ := hcat.1 p x
  obtain ⟨ηq, hηq⟩ := hcat.1 p q
  have h1 := hcat.2 p y x γ ηx hγ hηx t ⟨ht_pos.le, ht_lt1.le⟩ 1 ⟨zero_le_one, le_rfl⟩
  have h2 := hcat.2 p y q γ ηq hγ hηq t ⟨ht_pos.le, ht_lt1.le⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [hηx.2.1] at h1
  rw [hηq.2.1] at h2
  have htri : dist q x ≤ dist (γ t) q + dist (γ t) x := by
    rw [dist_comm (γ t) q]; exact dist_triangle q (γ t) x
  have hcs : dist q x ^ 2 ≤ (1 / t) * dist (γ t) q ^ 2 + (1 / (1 - t)) * dist (γ t) x ^ 2 := by
    have hsq : dist q x ^ 2 ≤ (dist (γ t) q + dist (γ t) x) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hdiff : 0 ≤ (1 / t) * dist (γ t) q ^ 2 + (1 / (1 - t)) * dist (γ t) x ^ 2 -
        (dist (γ t) q + dist (γ t) x) ^ 2 := by
      have hid : (1 / t) * dist (γ t) q ^ 2 + (1 / (1 - t)) * dist (γ t) x ^ 2 -
          (dist (γ t) q + dist (γ t) x) ^ 2 =
          ((1 - t) * dist (γ t) q - t * dist (γ t) x) ^ 2 / (t * (1 - t)) := by
        field_simp [ht_pos.ne', h1mt_pos.ne']; ring
      rw [hid]
      exact div_nonneg (sq_nonneg _) (mul_pos ht_pos h1mt_pos).le
    linarith
  have hcomb1 : (1 / t) * dist (γ t) q ^ 2 ≤
      (t - 1) * dist p y ^ 2 + ((1 - t) / t) * dist p q ^ 2 + dist q y ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one ht_pos.le)
    rw [dist_comm y q] at this
    have hrhs : (1 / t) * ((t ^ 2 - t * 1) * dist p y ^ 2 + (1 ^ 2 - t * 1) * dist p q ^ 2 +
        t * 1 * dist q y ^ 2) =
        (t - 1) * dist p y ^ 2 + ((1 - t) / t) * dist p q ^ 2 + dist q y ^ 2 := by
      field_simp [ht_pos.ne']
    linarith
  have hcomb2 : (1 / (1 - t)) * dist (γ t) x ^ 2 ≤
      (-t) * dist p y ^ 2 + dist p x ^ 2 + (t / (1 - t)) * dist x y ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one h1mt_pos.le)
    rw [dist_comm y x] at this
    have hrhs : (1 / (1 - t)) * ((t ^ 2 - t * 1) * dist p y ^ 2 + (1 ^ 2 - t * 1) * dist p x ^ 2 +
        t * 1 * dist x y ^ 2) =
        (-t) * dist p y ^ 2 + dist p x ^ 2 + (t / (1 - t)) * dist x y ^ 2 := by
      field_simp [h1mt_pos.ne']; ring
    linarith
  have hrat : ((1 - t) / t) * dist p q ^ 2 + (t / (1 - t)) * dist x y ^ 2 =
      2 * dist p q * dist x y := by
    have h1mt : 1 - t = dist x y / (dist p q + dist x y) := by
      dsimp only [t]; field_simp [(add_pos hpq_pos hxy_pos).ne']; ring
    rw [h1mt]
    dsimp only [t]
    field_simp [hpq_pos.ne', hxy_pos.ne', (add_pos hpq_pos hxy_pos).ne']
    ring
  linarith
/-- Nearest-point projection onto a nonempty closed convex subset of a proper CAT(0) space. -/
noncomputable def projClosedConvex {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) : X :=
  Classical.choose (exists_nearest_point_in_closed x C hC_closed hC_ne)
lemma projClosedConvex_mem {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) :
    projClosedConvex hC_closed hC_ne x ∈ C :=
  (Classical.choose_spec (exists_nearest_point_in_closed x C hC_closed hC_ne)).1
lemma projClosedConvex_min {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (x : X) :
    ∀ y ∈ C, dist x (projClosedConvex hC_closed hC_ne x) ≤ dist x y :=
  (Classical.choose_spec (exists_nearest_point_in_closed x C hC_closed hC_ne)).2
lemma projClosedConvex_eq_self {X : Type*} [MetricSpace X] [ProperSpace X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) {x : X} (hx : x ∈ C) :
    projClosedConvex hC_closed hC_ne x = x := by
  have hle := projClosedConvex_min hC_closed hC_ne x x hx
  rw [dist_self] at hle
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm
/-- Nearest-point projection onto a closed convex set in a proper CAT(0) space is `1`-Lipschitz. -/
lemma projClosedConvex_lipschitz {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {C : Set X} (hC_conv : IsClosedConvex C) (hC_ne : C.Nonempty) :
    LipschitzWith 1 (projClosedConvex hC_conv.1 hC_ne) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  let p := projClosedConvex hC_conv.1 hC_ne x
  let q := projClosedConvex hC_conv.1 hC_ne y
  have hp : p ∈ C := projClosedConvex_mem hC_conv.1 hC_ne x
  have hq : q ∈ C := projClosedConvex_mem hC_conv.1 hC_ne y
  have hmin_x := projClosedConvex_min hC_conv.1 hC_ne x
  have hmin_y := projClosedConvex_min hC_conv.1 hC_ne y
  have hA := nearest_proj_sq_add_le hcat hC_conv hp hmin_x hq
  have hB := nearest_proj_sq_add_le hcat hC_conv hq hmin_y hp
  have hQ := cat0_quadrilateral hcat p q x y
  rw [dist_comm x p, dist_comm x q] at hA
  rw [dist_comm y q, dist_comm y p, dist_comm q p] at hB
  by_cases hpq : dist p q = 0
  · rw [hpq]; exact dist_nonneg
  · have hpq_pos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm hpq)
    have h2 : 2 * dist p q ^ 2 ≤ 2 * dist p q * dist x y := by linarith
    nlinarith
/-- The range of an isometric `d`-flat in a CAT(0) space is closed and geodesically convex. -/
lemma rthp_isClosedConvex_range_flat {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → X} (hF : IsFlat d F) :
    IsClosedConvex (Set.range F) := by
  refine ⟨hF.isClosedEmbedding.isClosed_range, ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ γ hγ t ht
  refine ⟨(1 - t) • u + t • v, ?_⟩
  let η : ℝ → X := fun s => F ((1 - s) • u + s • v)
  have hη : IsGeodesicSegment (F u) (F v) η := by
    refine ⟨by simp [η], by simp [η], fun s₁ _ s₂ _ => ?_⟩
    dsimp only [η]
    rw [hF.dist_eq, hF.dist_eq, dist_eq_norm, dist_eq_norm]
    have hdiff : ((1 - s₁) • u + s₁ • v) - ((1 - s₂) • u + s₂ • v) = (s₁ - s₂) • (v - u) := by
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  have h0 := hcat.2 (F u) (F v) (F v) γ η hγ hη t ht t ht
  rw [dist_self] at h0
  have hsq_le : dist (γ t) (η t) ^ 2 ≤ 0 := by nlinarith
  have hd0 : dist (γ t) (η t) = 0 := by nlinarith [dist_nonneg (x := γ t) (y := η t)]
  exact (dist_eq_zero.mp hd0).symm
/-- Polar angle `φ(z) ∈ [0, π]` of a point `z ∈ ℍ`, equal to `0` at the origin. -/
noncomputable def polarAngle (z : HalfPlane) : ℝ :=
  if ‖z.1‖ = 0 then 0 else Real.arccos (z.1 0 / ‖z.1‖)
lemma polarAngle_mem_Icc (z : HalfPlane) : polarAngle z ∈ Set.Icc (0 : ℝ) Real.pi := by
  unfold polarAngle
  split_ifs
  · exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
lemma polarAngle_polar_eq (r : ℝ) (hr : 0 < r) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) :
    let z : HalfPlane := ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos φ, r * Real.sin φ], by
      change 0 ≤ r * Real.sin φ
      exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)⟩
    ‖z.1‖ = r ∧ polarAngle z = φ := by
  intro z
  have hnorm_sq : ‖z.1‖ ^ 2 = r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [z, Real.norm_eq_abs, sq_abs, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq φ
    nlinarith
  have hnorm : ‖z.1‖ = r := by nlinarith [norm_nonneg z.1]
  refine ⟨hnorm, ?_⟩
  unfold polarAngle
  simp only [hnorm, hr.ne', ↓reduceIte]
  have hz0 : z.1 0 = r * Real.cos φ := by simp [z]
  rw [hz0, mul_div_cancel_left₀ _ hr.ne', Real.arccos_cos hφ0 hφpi]
lemma halfPlane_polar_coords (z : HalfPlane) :
    z.1 0 = ‖z.1‖ * Real.cos (polarAngle z) ∧ z.1 1 = ‖z.1‖ * Real.sin (polarAngle z) := by
  by_cases hr : ‖z.1‖ = 0
  · have hz0 : z.1 = 0 := norm_eq_zero.mp hr
    simp [hz0]
  · have hr_pos : 0 < ‖z.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hnorm_sq : (z.1 0) ^ 2 + (z.1 1) ^ 2 = ‖z.1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have habs_le : |z.1 0 / ‖z.1‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      have : |z.1 0| ^ 2 ≤ ‖z.1‖ ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (z.1 0), norm_nonneg z.1]
    have hcos : Real.cos (polarAngle z) = z.1 0 / ‖z.1‖ := by
      simp only [polarAngle, hr, ↓reduceIte]
      exact Real.cos_arccos (abs_le.mp habs_le).1 (abs_le.mp habs_le).2
    have hsin : Real.sin (polarAngle z) = z.1 1 / ‖z.1‖ := by
      simp only [polarAngle, hr, ↓reduceIte]
      rw [Real.sin_arccos]
      have hsq : 1 - (z.1 0 / ‖z.1‖) ^ 2 = (z.1 1 / ‖z.1‖) ^ 2 := by
        field_simp [hr_pos.ne']; linarith
      rw [hsq, Real.sqrt_sq (div_nonneg z.2 hr_pos.le)]
    exact ⟨by rw [hcos, mul_div_cancel₀ _ hr_pos.ne'], by rw [hsin, mul_div_cancel₀ _ hr_pos.ne']⟩
/-- Euclidean squared distance in `ℍ` in polar coordinates:
`dist z₁ z₂ ^ 2 = (r₂ - r₁)^2 + 4 r₁ r₂ sin(|φ₁ - φ₂| / 2)^2`. -/
lemma halfPlane_dist_sq_polar (z₁ z₂ : HalfPlane) :
    dist z₁ z₂ ^ 2 = (‖z₂.1‖ - ‖z₁.1‖) ^ 2 +
      4 * ‖z₁.1‖ * ‖z₂.1‖ * Real.sin (|polarAngle z₁ - polarAngle z₂| / 2) ^ 2 := by
  change dist z₁.1 z₂.1 ^ 2 = _
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  obtain ⟨hx1, hy1⟩ := halfPlane_polar_coords z₁
  obtain ⟨hx2, hy2⟩ := halfPlane_polar_coords z₂
  rw [hx1, hy1, hx2, hy2]
  have h1 := Real.cos_sq_add_sin_sq (polarAngle z₁)
  have h2 := Real.cos_sq_add_sin_sq (polarAngle z₂)
  have hdiff : Real.cos (polarAngle z₁ - polarAngle z₂) =
      Real.cos (polarAngle z₁) * Real.cos (polarAngle z₂) +
      Real.sin (polarAngle z₁) * Real.sin (polarAngle z₂) := Real.cos_sub _ _
  have hhalf : 2 * Real.sin (|polarAngle z₁ - polarAngle z₂| / 2) ^ 2 =
      1 - Real.cos (polarAngle z₁ - polarAngle z₂) := by
    have hcos_abs : Real.cos |polarAngle z₁ - polarAngle z₂| = Real.cos (polarAngle z₁ - polarAngle z₂) :=
      Real.cos_abs _
    rw [← hcos_abs]
    have hdouble := Real.cos_two_mul (|polarAngle z₁ - polarAngle z₂| / 2)
    have h2m : 2 * (|polarAngle z₁ - polarAngle z₂| / 2) = |polarAngle z₁ - polarAngle z₂| := by ring
    rw [h2m] at hdouble
    have hsq := Real.cos_sq_add_sin_sq (|polarAngle z₁ - polarAngle z₂| / 2)
    nlinarith
  calc (‖z₁.1‖ * Real.cos (polarAngle z₁) - ‖z₂.1‖ * Real.cos (polarAngle z₂)) ^ 2 +
        (‖z₁.1‖ * Real.sin (polarAngle z₁) - ‖z₂.1‖ * Real.sin (polarAngle z₂)) ^ 2
      = ‖z₁.1‖ ^ 2 * (Real.cos (polarAngle z₁) ^ 2 + Real.sin (polarAngle z₁) ^ 2) +
        ‖z₂.1‖ ^ 2 * (Real.cos (polarAngle z₂) ^ 2 + Real.sin (polarAngle z₂) ^ 2) -
        2 * ‖z₁.1‖ * ‖z₂.1‖ * (Real.cos (polarAngle z₁) * Real.cos (polarAngle z₂) +
          Real.sin (polarAngle z₁) * Real.sin (polarAngle z₂)) := by ring
    _ = ‖z₁.1‖ ^ 2 + ‖z₂.1‖ ^ 2 - 2 * ‖z₁.1‖ * ‖z₂.1‖ * Real.cos (polarAngle z₁ - polarAngle z₂) := by
        rw [h1, h2, ← hdiff]; ring
    _ = (‖z₂.1‖ - ‖z₁.1‖) ^ 2 + 4 * ‖z₁.1‖ * ‖z₂.1‖ * Real.sin (|polarAngle z₁ - polarAngle z₂| / 2) ^ 2 := by
        nlinarith [hhalf]
/-- For `λ ≥ 1`, `x ∈ [0, π/2]`, and `y ∈ [0, min (π/2) (λ x)]`, we have `sin y ≤ λ * sin x`. -/
lemma sin_le_mul_sin_of_ge_one {lam x y : ℝ} (hlam : 1 ≤ lam)
    (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2)
    (hy0 : 0 ≤ y) (_hypi : y ≤ Real.pi / 2) (hy_le : y ≤ lam * x) :
    Real.sin y ≤ lam * Real.sin x := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hmid_sin : ∀ a b : ℝ, a ∈ Set.Icc 0 Real.pi → b ∈ Set.Icc 0 Real.pi →
      (Real.sin a + Real.sin b) / 2 ≤ Real.sin ((a + b) / 2) := by
    intro a b ha hb
    have hsum := Real.sin_add_sin a b
    have hsin_nn : 0 ≤ Real.sin ((a + b) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1, hb.1]) (by linarith [ha.2, hb.2])
    have hcos_le : Real.cos ((a - b) / 2) ≤ 1 := Real.cos_le_one _
    nlinarith
  have hdyadic : ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n → ∀ a b : ℝ,
      a ∈ Set.Icc 0 Real.pi → b ∈ Set.Icc 0 Real.pi →
      (1 - (k : ℝ) / (2 : ℝ) ^ n) * Real.sin a + ((k : ℝ) / (2 : ℝ) ^ n) * Real.sin b ≤
        Real.sin ((1 - (k : ℝ) / (2 : ℝ) ^ n) * a + ((k : ℝ) / (2 : ℝ) ^ n) * b) := by
    intro n
    induction n with
    | zero =>
      intro k hk a b _ _
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk a b ha hb
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2ns_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : m ≤ 2 ^ n := by omega
        have hfrac : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ]; field_simp [h2n_pos.ne']; ring
        rw [hfrac]; exact ih m hm a b ha hb
      · have hm1 : m ≤ 2 ^ n := by omega
        have hm2 : m + 1 ≤ 2 ^ n := by omega
        let α₁ : ℝ := (m : ℝ) / (2 : ℝ) ^ n
        let α₂ : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        let x₁ : ℝ := (1 - α₁) * a + α₁ * b
        let x₂ : ℝ := (1 - α₂) * a + α₂ * b
        have hα₁_mem : α₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by dsimp [α₁]; positivity, (div_le_one h2n_pos).mpr (by exact_mod_cast hm1)⟩
        have hα₂_mem : α₂ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by dsimp [α₂]; positivity, (div_le_one h2n_pos).mpr (by exact_mod_cast hm2)⟩
        have hx₁_mem : x₁ ∈ Set.Icc 0 Real.pi :=
          ⟨by dsimp [x₁]; nlinarith [ha.1, hb.1, hα₁_mem.1, hα₁_mem.2],
           by dsimp [x₁]; nlinarith [ha.2, hb.2, hα₁_mem.1, hα₁_mem.2]⟩
        have hx₂_mem : x₂ ∈ Set.Icc 0 Real.pi :=
          ⟨by dsimp [x₂]; nlinarith [ha.1, hb.1, hα₂_mem.1, hα₂_mem.2],
           by dsimp [x₂]; nlinarith [ha.2, hb.2, hα₂_mem.1, hα₂_mem.2]⟩
        have h1 := ih m hm1 a b ha hb
        have h2 := ih (m + 1) hm2 a b ha hb
        have hmid := hmid_sin x₁ x₂ hx₁_mem hx₂_mem
        have havg_coeff : ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (α₁ + α₂) / 2 := by
          dsimp [α₁, α₂]; push_cast; rw [pow_succ]; field_simp [h2n_pos.ne']; ring
        have havg_x : (1 - (α₁ + α₂) / 2) * a + ((α₁ + α₂) / 2) * b = (x₁ + x₂) / 2 := by
          dsimp [x₁, x₂]; ring
        rw [havg_coeff, havg_x]
        linarith
  have hsub_le : ∀ t : ℝ, 0 ≤ t → lam * t ≤ Real.pi / 2 → Real.sin (lam * t) ≤ lam * Real.sin t := by
    intro t ht0 hlt
    let θ : ℝ := 1 / lam
    have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ1 : θ ≤ 1 := by dsimp [θ]; rw [div_le_one hlam_pos]; exact hlam
    let q : ℕ → ℝ := fun n => (Nat.floor (θ * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
    have hq_lim : Tendsto q atTop (nhds θ) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [Real.dist_eq]
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl1 : (Nat.floor (θ * (2 : ℝ) ^ n) : ℝ) ≤ θ * (2 : ℝ) ^ n :=
        Nat.floor_le (by positivity)
      have hfl2 : θ * (2 : ℝ) ^ n < (Nat.floor (θ * (2 : ℝ) ^ n) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiff : |q n - θ| ≤ 1 / (2 : ℝ) ^ n := by
        dsimp only [q]
        rw [abs_le]
        constructor
        · have := (div_le_div_iff_of_pos_right h2n_pos).mpr (show θ * (2 : ℝ) ^ n - 1 ≤ (Nat.floor (θ * (2 : ℝ) ^ n) : ℝ) by linarith)
          have hl : (θ * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = θ - 1 / (2 : ℝ) ^ n := by field_simp [h2n_pos.ne']
          linarith
        · have := (div_le_div_iff_of_pos_right h2n_pos).mpr hfl1
          rw [mul_div_cancel_right₀ _ h2n_pos.ne'] at this
          linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n by positivity]
      have h2n_gt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h1e : 1 / (2 : ℝ) ^ n < ε := by
        rw [div_lt_iff₀ h2n_pos]
        have := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact hdiff.trans_lt h1e
    have hconc : θ * Real.sin (lam * t) ≤ Real.sin (θ * (lam * t)) := by
      refine le_of_tendsto_of_tendsto (hq_lim.mul tendsto_const_nhds)
        (Real.continuous_sin.continuousAt.tendsto.comp (hq_lim.mul tendsto_const_nhds))
        (Eventually.of_forall fun n => ?_)
      have hk_le : Nat.floor (θ * (2 : ℝ) ^ n) ≤ 2 ^ n := by
        refine Nat.floor_le_of_le ?_
        have h1 : θ * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hθ1 (by positivity)
        simpa using h1
      have hdy := hdyadic n (Nat.floor (θ * (2 : ℝ) ^ n)) hk_le 0 (lam * t)
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      simpa [q] using hdy
    have hθ_mul : θ * (lam * t) = t := by dsimp [θ]; field_simp [hlam_pos.ne']
    rw [hθ_mul] at hconc
    have := mul_le_mul_of_nonneg_left hconc hlam_pos.le
    have hl : lam * (θ * Real.sin (lam * t)) = Real.sin (lam * t) := by dsimp [θ]; field_simp [hlam_pos.ne']
    linarith
  by_cases hcase : lam * x ≤ Real.pi / 2
  · have h1 : Real.sin y ≤ Real.sin (lam * x) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hcase hy_le
    exact h1.trans (hsub_le x hx0 hcase)
  · push Not at hcase
    let x₀ : ℝ := (Real.pi / 2) / lam
    have hx₀_le : x₀ ≤ x := by
      dsimp only [x₀]; rw [div_le_iff₀ hlam_pos]; linarith
    have h1 : Real.sin y ≤ 1 := Real.sin_le_one y
    have h2 : (1 : ℝ) ≤ lam * Real.sin x₀ := by
      have := hsub_le x₀ (by dsimp only [x₀]; positivity) (by dsimp only [x₀]; rw [mul_div_cancel₀ _ hlam_pos.ne'])
      rw [show lam * x₀ = Real.pi / 2 by dsimp only [x₀]; exact mul_div_cancel₀ _ hlam_pos.ne',
          Real.sin_pi_div_two] at this
      exact this
    have h3 : Real.sin x₀ ≤ Real.sin x :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by dsimp only [x₀]; linarith [Real.pi_pos, div_nonneg (half_pos Real.pi_pos).le hlam_pos.le])
        hxpi hx₀_le
    nlinarith
/-- Two pairs of rays in a CAT(0) space (possibly with different basepoints) that stay at
pairwise bounded distance have the exact same Tits angle. -/
lemma rthp_titsAngle_eq_of_bdd_dist {X : Type*} [MetricSpace X] (hcat : IsCAT0 X) {o₁ o₂ : X}
    {ξ₁ η₁ : GeodesicRay o₁} {ξ₂ η₂ : GeodesicRay o₂}
    (hξ : ∃ C : ℝ, ∀ t : NNReal, dist (ξ₁ t) (ξ₂ t) ≤ C)
    (hη : ∃ C : ℝ, ∀ t : NNReal, dist (η₁ t) (η₂ t) ≤ C) :
    titsAngle ξ₁ η₁ = titsAngle ξ₂ η₂ := by
  have hle : ∀ {p₁ p₂ : X} {u₁ v₁ : GeodesicRay p₁} {u₂ v₂ : GeodesicRay p₂},
      (∃ C : ℝ, ∀ t : NNReal, dist (u₁ t) (u₂ t) ≤ C) →
      (∃ C : ℝ, ∀ t : NNReal, dist (v₁ t) (v₂ t) ≤ C) →
      titsAngle u₁ v₁ ≤ titsAngle u₂ v₂ := by
    intro p₁ p₂ u₁ v₁ u₂ v₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    unfold titsAngle
    refine mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin ?_) (by norm_num)
    have hbdd₂ : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
        dist (u₂ ⟨t.1, t.2.le⟩) (v₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
      refine ⟨1, ?_⟩; rintro _ ⟨t, rfl⟩
      have ht_pos : 0 < t.1 := t.2
      have h1 : dist (u₂ ⟨t.1, t.2.le⟩) p₂ = t.1 := ray_dist_base u₂ (⟨t.1, t.2.le⟩ : NNReal)
      have h2 : dist p₂ (v₂ ⟨t.1, t.2.le⟩) = t.1 := by
        rw [dist_comm]; exact ray_dist_base v₂ (⟨t.1, t.2.le⟩ : NNReal)
      exact (div_le_one (by linarith)).mpr (by linarith [h1, h2, dist_triangle (u₂ ⟨t.1, t.2.le⟩) p₂ (v₂ ⟨t.1, t.2.le⟩)])
    refine ciSup_le fun t => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let S₂ := ⨆ s : Set.Ioi (0 : ℝ), dist (u₂ ⟨s.1, s.2.le⟩) (v₂ ⟨s.1, s.2.le⟩) / (2 * s.1)
    let R : ℝ := max t.1 ((max C₁ 0 + max C₂ 0 + 1) / (2 * ε))
    have hR_pos : 0 < R := lt_of_lt_of_le t.2 (le_max_left _ _)
    have hR_ge : t.1 ≤ R := le_max_left _ _
    let R_nn : NNReal := ⟨R, hR_pos.le⟩
    let seg_u : ℝ → X := fun s => u₁ (Real.toNNReal (s * R))
    let seg_v : ℝ → X := fun s => v₁ (Real.toNNReal (s * R))
    have hseg_u : IsGeodesicSegment p₁ (u₁ R_nn) seg_u := by
      refine ⟨by simp [seg_u, u₁.map_zero'],
        by dsimp only [seg_u]; rw [one_mul]; congr 1; exact NNReal.eq (Real.coe_toNNReal R hR_pos.le),
        fun s₁ hs₁ s₂ hs₂ => ?_⟩
      dsimp only [seg_u]
      rw [u₁.dist_eq, dist_comm p₁, ray_dist_base u₁ R_nn,
          Real.coe_toNNReal _ (mul_nonneg hs₁.1 hR_pos.le),
          Real.coe_toNNReal _ (mul_nonneg hs₂.1 hR_pos.le)]
      have : s₁ * R - s₂ * R = (s₁ - s₂) * R := by ring
      rw [this, abs_mul, abs_of_pos hR_pos]; rfl
    have hseg_v : IsGeodesicSegment p₁ (v₁ R_nn) seg_v := by
      refine ⟨by simp [seg_v, v₁.map_zero'],
        by dsimp only [seg_v]; rw [one_mul]; congr 1; exact NNReal.eq (Real.coe_toNNReal R hR_pos.le),
        fun s₁ hs₁ s₂ hs₂ => ?_⟩
      dsimp only [seg_v]
      rw [v₁.dist_eq, dist_comm p₁, ray_dist_base v₁ R_nn,
          Real.coe_toNNReal _ (mul_nonneg hs₁.1 hR_pos.le),
          Real.coe_toNNReal _ (mul_nonneg hs₂.1 hR_pos.le)]
      have : s₁ * R - s₂ * R = (s₁ - s₂) * R := by ring
      rw [this, abs_mul, abs_of_pos hR_pos]; rfl
    have hratio_mem : t.1 / R ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.2.le hR_pos.le, (div_le_one hR_pos).mpr hR_ge⟩
    have hcn := hcat.2 p₁ (u₁ R_nn) (v₁ R_nn) seg_u seg_v hseg_u hseg_v
      (t.1 / R) hratio_mem (t.1 / R) hratio_mem
    have hsu_t : seg_u (t.1 / R) = u₁ ⟨t.1, t.2.le⟩ := by
      dsimp only [seg_u]
      rw [div_mul_cancel₀ _ hR_pos.ne']
      congr 1; exact NNReal.eq (Real.coe_toNNReal _ t.2.le)
    have hsv_t : seg_v (t.1 / R) = v₁ ⟨t.1, t.2.le⟩ := by
      dsimp only [seg_v]
      rw [div_mul_cancel₀ _ hR_pos.ne']
      congr 1; exact NNReal.eq (Real.coe_toNNReal _ t.2.le)
    rw [hsu_t, hsv_t] at hcn
    have hmon_sq : dist (u₁ ⟨t.1, t.2.le⟩) (v₁ ⟨t.1, t.2.le⟩) ^ 2 ≤
        (t.1 / R) ^ 2 * dist (u₁ R_nn) (v₁ R_nn) ^ 2 := by
      have : ((t.1 / R) ^ 2 - (t.1 / R) * (t.1 / R)) = 0 := by ring
      nlinarith
    have hmon : dist (u₁ ⟨t.1, t.2.le⟩) (v₁ ⟨t.1, t.2.le⟩) / (2 * t.1) ≤
        dist (u₁ R_nn) (v₁ R_nn) / (2 * R) := by
      have h1 : dist (u₁ ⟨t.1, t.2.le⟩) (v₁ ⟨t.1, t.2.le⟩) ≤
          (t.1 / R) * dist (u₁ R_nn) (v₁ R_nn) := by
        have hmul_sq : dist (u₁ ⟨t.1, t.2.le⟩) (v₁ ⟨t.1, t.2.le⟩) ^ 2 ≤
            ((t.1 / R) * dist (u₁ R_nn) (v₁ R_nn)) ^ 2 := by
          rwa [mul_pow]
        nlinarith [dist_nonneg (x := u₁ ⟨t.1, t.2.le⟩) (y := v₁ ⟨t.1, t.2.le⟩),
          mul_nonneg (div_nonneg t.2.le hR_pos.le) (dist_nonneg (x := u₁ R_nn) (y := v₁ R_nn))]
      have ht_pos : 0 < t.1 := t.2
      have ht2_pos : (0 : ℝ) < 2 * t.1 := by linarith
      have hR2_pos : (0 : ℝ) < 2 * R := by linarith
      rw [div_le_div_iff₀ ht2_pos hR2_pos]
      have := mul_le_mul_of_nonneg_right h1 hR2_pos.le
      have hsimp : (t.1 / R) * dist (u₁ R_nn) (v₁ R_nn) * (2 * R) =
          dist (u₁ R_nn) (v₁ R_nn) * (2 * t.1) := by
        field_simp [hR_pos.ne']
      linarith
    have htri : dist (u₁ R_nn) (v₁ R_nn) ≤
        dist (u₂ R_nn) (v₂ R_nn) + (max C₁ 0 + max C₂ 0) := by
      have h1 := dist_triangle (u₁ R_nn) (u₂ R_nn) (v₁ R_nn)
      have h2 := dist_triangle (u₂ R_nn) (v₂ R_nn) (v₁ R_nn)
      rw [dist_comm (v₂ R_nn) (v₁ R_nn)] at h2
      have h3 := (hC₁ R_nn).trans (le_max_left C₁ 0)
      have h4 := (hC₂ R_nn).trans (le_max_left C₂ 0)
      linarith
    have hS₂_ge : dist (u₂ R_nn) (v₂ R_nn) / (2 * R) ≤ S₂ :=
      le_ciSup_of_le hbdd₂ ⟨R, hR_pos⟩ le_rfl
    have herr_le : (max C₁ 0 + max C₂ 0) / (2 * R) ≤ ε := by
      have hR_ge2 : (max C₁ 0 + max C₂ 0 + 1) / (2 * ε) ≤ R := le_max_right _ _
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hR_ge2
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)]
      linarith
    have hdiv_tri : dist (u₁ R_nn) (v₁ R_nn) / (2 * R) ≤
        dist (u₂ R_nn) (v₂ R_nn) / (2 * R) + (max C₁ 0 + max C₂ 0) / (2 * R) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri (by positivity)
    linarith
  exact le_antisymm (hle hξ hη)
    (hle (by rcases hξ with ⟨C, hC⟩; exact ⟨C, fun t => by rw [dist_comm]; exact hC t⟩)
      (by rcases hη with ⟨C, hC⟩; exact ⟨C, fun t => by rw [dist_comm]; exact hC t⟩))
/-- A unit-speed Tits local geodesic `α : [0, L] → ∂X` is `1`-Lipschitz for `titsAngle`. -/
lemma titsAngle_le_of_localGeodesic {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hcat : IsCAT0 X) (inp : RankTwoPublishedInputs)
    {L : ℝ} {α : ℝ → GeodesicRay o} (hα : IsTitsLocalGeodesic L α)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) L) (hb : b ∈ Set.Icc (0 : ℝ) L) :
    titsAngle (α a) (α b) ≤ |a - b| := by
  have hcat1 := inp.bh99_cat1_tits o hcat
  have htri := hcat1.2.2.2.2.2.1
  have hrel := hcat1.2.2.2.2.1
  suffices hle : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) L → y ∈ Set.Icc (0 : ℝ) L → x ≤ y →
      titsAngle (α x) (α y) ≤ y - x by
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hle a b ha hb hab
    · rw [titsAngle_symm, abs_of_nonneg (sub_nonneg.mpr hba)]; exact hle b a hb ha hba
  intro x y hx hy hxy
  have hopen_cov : ∀ t ∈ Set.Icc x y, ∃ δ > 0,
      ∀ s₁ ∈ Set.Icc (0 : ℝ) L, ∀ s₂ ∈ Set.Icc (0 : ℝ) L,
        |s₁ - t| < δ → |s₂ - t| < δ → titsDist (α s₁) (α s₂) = ENNReal.ofReal |s₁ - s₂| :=
    fun t ht => hα.2 t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  choose δ_of hδ_pos hδ_spec using fun t : Set.Icc x y => hopen_cov t.1 t.2
  have hcov : Set.Icc x y ⊆ ⋃ t : Set.Icc x y, Metric.ball t.1 (δ_of t) := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ_pos ⟨s, hs⟩)⟩
  obtain ⟨η, hη_pos, hη_leb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_Icc (fun t : Set.Icc x y => Metric.isOpen_ball) hcov
  let step_lim : ℝ := min (η / 2) (Real.pi / 2)
  have hstep_pos : 0 < step_lim := lt_min (half_pos hη_pos) (half_pos Real.pi_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt ((y - x) / step_lim)
  have hN_pos : 0 < (N : ℝ) + 1 := by positivity
  let M : ℕ := N + 1
  let h : ℝ := (y - x) / (M : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hxy) (by dsimp [M]; positivity)
  have hh_lt : h < step_lim := by
    dsimp only [h, M]
    have hmul := (div_lt_iff₀ hstep_pos).mp hN
    rw [div_lt_iff₀ (by positivity)]
    push_cast; nlinarith
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_left _ _).trans (by linarith))
  have hh_lt_pi : h < Real.pi := hh_lt.trans_le ((min_le_right _ _).trans (by linarith [Real.pi_pos]))
  have hind : ∀ k : ℕ, k ≤ M → titsAngle (α x) (α (x + (k : ℝ) * h)) ≤ (k : ℝ) * h := by
    intro k hk
    induction k with
    | zero => simp [titsAngle_self]
    | succ k ih =>
      have hk_le : k ≤ M := Nat.le_of_succ_le hk
      let s₁ : ℝ := x + (k : ℝ) * h
      let s₂ : ℝ := x + ((k + 1 : ℕ) : ℝ) * h
      have hs₁_Icc : s₁ ∈ Set.Icc x y := by
        refine ⟨by dsimp [s₁]; nlinarith, ?_⟩
        dsimp [s₁, h]
        have hk_real : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk_le
        have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
        have : (k : ℝ) * ((y - x) / (M : ℝ)) ≤ (M : ℝ) * ((y - x) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_real (div_nonneg (sub_nonneg.mpr hxy) hM_pos.le)
        rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
      have hs₂_Icc : s₂ ∈ Set.Icc x y := by
        refine ⟨by dsimp [s₂]; nlinarith, ?_⟩
        dsimp [s₂, h]
        have hk_real : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
        have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
        have : ((k + 1 : ℕ) : ℝ) * ((y - x) / (M : ℝ)) ≤ (M : ℝ) * ((y - x) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_real (div_nonneg (sub_nonneg.mpr hxy) hM_pos.le)
        rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
      obtain ⟨t, ht_ball⟩ := hη_leb s₁ hs₁_Icc
      have hs₁_in : |s₁ - t.1| < δ_of t := by
        have := ht_ball (Metric.mem_ball_self hη_pos)
        simpa [Metric.mem_ball, Real.dist_eq] using this
      have hs₂_in : |s₂ - t.1| < δ_of t := by
        have hdist : dist s₂ s₁ < η := by
          rw [Real.dist_eq]
          have : s₂ - s₁ = h := by dsimp [s₁, s₂]; push_cast; ring
          rw [this, abs_of_nonneg hh_nn]; exact hh_lt_η
        have := ht_ball (Metric.mem_ball.mpr hdist)
        simpa [Metric.mem_ball, Real.dist_eq] using this
      have htd := hδ_spec t s₁ ⟨hx.1.trans hs₁_Icc.1, hs₁_Icc.2.trans hy.2⟩
        s₂ ⟨hx.1.trans hs₂_Icc.1, hs₂_Icc.2.trans hy.2⟩ hs₁_in hs₂_in
      have hsub_s : |s₁ - s₂| = h := by
        have : s₁ - s₂ = -h := by dsimp [s₁, s₂]; push_cast; ring
        rw [this, abs_neg, abs_of_nonneg hh_nn]
      rw [hsub_s] at htd
      have htd_lt : titsDist (α s₁) (α s₂) < ENNReal.ofReal Real.pi := by
        rw [htd]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr hh_lt_pi
      have hang_step : titsAngle (α s₁) (α s₂) = h := by
        have h1 := (hrel (α s₁) (α s₂)).1 htd_lt
        rw [htd] at h1
        exact (ENNReal.ofReal_eq_ofReal_iff hh_nn (titsAngle_nonneg _ _)).mp h1 |>.symm
      have htri_step := htri (α x) (α s₁) (α s₂)
      have hih := ih hk_le
      have hcast : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      linarith
  have hM_eq : x + (M : ℝ) * h = y := by
    dsimp only [h]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    rw [mul_div_cancel₀ _ hM_pos.ne']; ring
  have hMh : (M : ℝ) * h = y - x := by
    dsimp only [h]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    exact mul_div_cancel₀ _ hM_pos.ne'
  have hfinal := hind M le_rfl
  rwa [hM_eq, hMh] at hfinal
/-- Existence of the canonical geodesic cone map `Ψ_of p : ℍ → X` from every basepoint `p : X`
over a Tits local geodesic `α : [0, L] → ∂X`. -/
lemma exists_canonicalGeodCone {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hcat : IsCAT0 X) (inp : RankTwoPublishedInputs)
    {L : ℝ} (hL : 0 < L) {α : ℝ → GeodesicRay o} (hα : IsTitsLocalGeodesic L α) :
    ∃ Ψ_of : X → HalfPlane → X, ∀ p : X, IsCanonicalGeodCone p L α (Ψ_of p) := by
  have hex_ρ : ∀ (p : X) (θ : ℝ), ∃ ρ : GeodesicRay p, ∀ t : NNReal, dist (ρ t) (α θ t) ≤ dist p o := by
    intro p θ
    obtain ⟨ρ, _, _, _, _, hdist, _⟩ := exists_ray_from_asymptotic hcat p (α θ)
    exact ⟨ρ, hdist⟩
  choose ρ_of hρ_spec using hex_ρ
  let Ψ_of : X → HalfPlane → X := fun p z =>
    ρ_of p (L / Real.pi * polarAngle z) ⟨‖z.1‖, norm_nonneg _⟩
  refine ⟨Ψ_of, fun p => ⟨?_, ?_, ?_, ?_⟩⟩
  · -- Radial distances from `p`
    intro z
    dsimp only [Ψ_of]
    rw [dist_comm]
    exact ray_dist_base (ρ_of p (L / Real.pi * polarAngle z)) ⟨‖z.1‖, norm_nonneg _⟩
  · -- `max 1 (L / π)`-Lipschitzness
    let lam : ℝ := max 1 (L / Real.pi)
    have hlam_ge1 : 1 ≤ lam := le_max_left _ _
    have hlam_nn : 0 ≤ lam := by linarith
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [Real.coe_toNNReal lam hlam_nn]
    suffices hle_r : ∀ a b : HalfPlane, ‖a.1‖ ≤ ‖b.1‖ →
        dist (Ψ_of p a) (Ψ_of p b) ≤ lam * dist a b by
      rcases le_total ‖z₁.1‖ ‖z₂.1‖ with h12 | h21
      · exact hle_r z₁ z₂ h12
      · rw [dist_comm (Ψ_of p z₁), dist_comm z₁]; exact hle_r z₂ z₁ h21
    intro a b hab
    let r₁ : ℝ := ‖a.1‖
    let r₂ : ℝ := ‖b.1‖
    let φ₁ : ℝ := polarAngle a
    let φ₂ : ℝ := polarAngle b
    let ρ₁ : GeodesicRay p := ρ_of p (L / Real.pi * φ₁)
    let ρ₂ : GeodesicRay p := ρ_of p (L / Real.pi * φ₂)
    by_cases hr₂ : r₂ = 0
    · have hr₁ : r₁ = 0 := le_antisymm (hab.trans_eq hr₂) (norm_nonneg _)
      have h1 : Ψ_of p a = p := by
        dsimp only [Ψ_of]
        have hnn : (⟨‖a.1‖, norm_nonneg _⟩ : NNReal) = (0 : NNReal) := NNReal.eq hr₁
        change ρ₁ ⟨‖a.1‖, norm_nonneg _⟩ = p
        rw [hnn]; exact ρ₁.map_zero'
      have h2 : Ψ_of p b = p := by
        dsimp only [Ψ_of]
        have hnn : (⟨‖b.1‖, norm_nonneg _⟩ : NNReal) = (0 : NNReal) := NNReal.eq hr₂
        change ρ₂ ⟨‖b.1‖, norm_nonneg _⟩ = p
        rw [hnn]; exact ρ₂.map_zero'
      rw [h1, h2, dist_self]
      exact mul_nonneg hlam_nn dist_nonneg
    · have hr₂_pos : 0 < r₂ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr₂)
      let r₂_nn : NNReal := ⟨r₂, hr₂_pos.le⟩
      let seg₁ : ℝ → X := fun s => ρ₁ (Real.toNNReal (s * r₂))
      let seg₂ : ℝ → X := fun s => ρ₂ (Real.toNNReal (s * r₂))
      have hseg₁ : IsGeodesicSegment p (ρ₁ r₂_nn) seg₁ := by
        refine ⟨by simp [seg₁, ρ₁.map_zero'],
          by dsimp only [seg₁]; rw [one_mul]; congr 1; exact NNReal.eq (Real.coe_toNNReal r₂ hr₂_pos.le),
          fun s₁ hs₁ s₂ hs₂ => ?_⟩
        dsimp only [seg₁]
        rw [ρ₁.dist_eq, dist_comm p, ray_dist_base ρ₁ r₂_nn,
            Real.coe_toNNReal _ (mul_nonneg hs₁.1 hr₂_pos.le),
            Real.coe_toNNReal _ (mul_nonneg hs₂.1 hr₂_pos.le)]
        have : s₁ * r₂ - s₂ * r₂ = (s₁ - s₂) * r₂ := by ring
        rw [this, abs_mul, abs_of_pos hr₂_pos]; rfl
      have hseg₂ : IsGeodesicSegment p (ρ₂ r₂_nn) seg₂ := by
        refine ⟨by simp [seg₂, ρ₂.map_zero'],
          by dsimp only [seg₂]; rw [one_mul]; congr 1; exact NNReal.eq (Real.coe_toNNReal r₂ hr₂_pos.le),
          fun s₁ hs₁ s₂ hs₂ => ?_⟩
        dsimp only [seg₂]
        rw [ρ₂.dist_eq, dist_comm p, ray_dist_base ρ₂ r₂_nn,
            Real.coe_toNNReal _ (mul_nonneg hs₁.1 hr₂_pos.le),
            Real.coe_toNNReal _ (mul_nonneg hs₂.1 hr₂_pos.le)]
        have : s₁ * r₂ - s₂ * r₂ = (s₁ - s₂) * r₂ := by ring
        rw [this, abs_mul, abs_of_pos hr₂_pos]; rfl
      have ht_mem : r₁ / r₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (norm_nonneg _) hr₂_pos.le, (div_le_one hr₂_pos).mpr hab⟩
      have hcn := hcat.2 p (ρ₁ r₂_nn) (ρ₂ r₂_nn) seg₁ seg₂ hseg₁ hseg₂
        (r₁ / r₂) ht_mem 1 ⟨zero_le_one, le_rfl⟩
      have hseg₁_t : seg₁ (r₁ / r₂) = Ψ_of p a := by
        dsimp only [seg₁, Ψ_of, ρ₁, r₁, φ₁]
        rw [div_mul_cancel₀ _ hr₂_pos.ne']
        congr 1; exact NNReal.eq (Real.coe_toNNReal _ (norm_nonneg _))
      have hseg₂_1 : seg₂ 1 = Ψ_of p b := by
        dsimp only [seg₂, Ψ_of, ρ₂, r₂, φ₂]
        rw [one_mul]; congr 1; exact NNReal.eq (Real.coe_toNNReal _ hr₂_pos.le)
      have hr₁_eq : dist p (ρ₁ r₂_nn) = r₂ := by rw [dist_comm]; exact ray_dist_base ρ₁ r₂_nn
      have hr₂_eq : dist p (ρ₂ r₂_nn) = r₂ := by rw [dist_comm]; exact ray_dist_base ρ₂ r₂_nn
      rw [hseg₁_t, hseg₂_1, hr₁_eq, hr₂_eq] at hcn
      have hd_r₂ : dist (ρ₁ r₂_nn) (ρ₂ r₂_nn) ≤
          2 * r₂ * Real.sin (titsAngle ρ₁ ρ₂ / 2) :=
        dist_rays_le_two_mul_sin_half_titsAngle ρ₁ ρ₂ r₂_nn
      have hd_r₂_sq : dist (ρ₁ r₂_nn) (ρ₂ r₂_nn) ^ 2 ≤
          (2 * r₂ * Real.sin (titsAngle ρ₁ ρ₂ / 2)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hd_r₂ 2
      have hcn' : dist (Ψ_of p a) (Ψ_of p b) ^ 2 ≤
          (r₂ - r₁) ^ 2 + 4 * r₁ * r₂ * Real.sin (titsAngle ρ₁ ρ₂ / 2) ^ 2 := by
        have hcoeff : ((r₁ / r₂) ^ 2 - (r₁ / r₂) * 1) * r₂ ^ 2 + (1 ^ 2 - (r₁ / r₂) * 1) * r₂ ^ 2 =
            (r₂ - r₁) ^ 2 := by
          field_simp [hr₂_pos.ne']; ring
        have hterm : (r₁ / r₂) * 1 * dist (ρ₁ r₂_nn) (ρ₂ r₂_nn) ^ 2 ≤
            (r₁ / r₂) * (2 * r₂ * Real.sin (titsAngle ρ₁ ρ₂ / 2)) ^ 2 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hd_r₂_sq (div_nonneg (norm_nonneg _) hr₂_pos.le)
        have hterm_eq : (r₁ / r₂) * (2 * r₂ * Real.sin (titsAngle ρ₁ ρ₂ / 2)) ^ 2 =
            4 * r₁ * r₂ * Real.sin (titsAngle ρ₁ ρ₂ / 2) ^ 2 := by
          field_simp [hr₂_pos.ne']; ring
        linarith
      have hφ₁_mem := polarAngle_mem_Icc a
      have hφ₂_mem := polarAngle_mem_Icc b
      have hθ₁_mem : L / Real.pi * φ₁ ∈ Set.Icc (0 : ℝ) L := by
        refine ⟨mul_nonneg (div_nonneg hL.le Real.pi_pos.le) hφ₁_mem.1, ?_⟩
        calc L / Real.pi * φ₁ ≤ L / Real.pi * Real.pi :=
              mul_le_mul_of_nonneg_left hφ₁_mem.2 (div_nonneg hL.le Real.pi_pos.le)
          _ = L := div_mul_cancel₀ L Real.pi_pos.ne'
      have hθ₂_mem : L / Real.pi * φ₂ ∈ Set.Icc (0 : ℝ) L := by
        refine ⟨mul_nonneg (div_nonneg hL.le Real.pi_pos.le) hφ₂_mem.1, ?_⟩
        calc L / Real.pi * φ₂ ≤ L / Real.pi * Real.pi :=
              mul_le_mul_of_nonneg_left hφ₂_mem.2 (div_nonneg hL.le Real.pi_pos.le)
          _ = L := div_mul_cancel₀ L Real.pi_pos.ne'
      have hang_eq : titsAngle ρ₁ ρ₂ = titsAngle (α (L / Real.pi * φ₁)) (α (L / Real.pi * φ₂)) :=
        rthp_titsAngle_eq_of_bdd_dist hcat ⟨dist p o, hρ_spec p _⟩ ⟨dist p o, hρ_spec p _⟩
      have hang_le : titsAngle ρ₁ ρ₂ ≤ lam * |φ₁ - φ₂| := by
        rw [hang_eq]
        have h1 := titsAngle_le_of_localGeodesic hcat inp hα hθ₁_mem hθ₂_mem
        have h2 : |L / Real.pi * φ₁ - L / Real.pi * φ₂| = (L / Real.pi) * |φ₁ - φ₂| := by
          rw [← mul_sub, abs_mul, abs_of_pos (div_pos hL Real.pi_pos)]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (L / Real.pi)) (abs_nonneg _))
      have hsin_le : Real.sin (titsAngle ρ₁ ρ₂ / 2) ≤ lam * Real.sin (|φ₁ - φ₂| / 2) := by
        refine sin_le_mul_sin_of_ge_one hlam_ge1 (div_nonneg (abs_nonneg _) zero_le_two) ?_
          (div_nonneg (titsAngle_nonneg _ _) zero_le_two) ?_ ?_
        · have : |φ₁ - φ₂| ≤ Real.pi := abs_le.mpr ⟨by linarith [hφ₁_mem.1, hφ₂_mem.2], by linarith [hφ₁_mem.2, hφ₂_mem.1]⟩
          linarith
        · linarith [titsAngle_le_pi ρ₁ ρ₂]
        · linarith
      have hsin_sq : Real.sin (titsAngle ρ₁ ρ₂ / 2) ^ 2 ≤ (lam * Real.sin (|φ₁ - φ₂| / 2)) ^ 2 :=
        pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi
          (div_nonneg (titsAngle_nonneg _ _) zero_le_two) (by linarith [titsAngle_le_pi ρ₁ ρ₂, Real.pi_pos]))
          hsin_le 2
      have hpol := halfPlane_dist_sq_polar a b
      have hsq_final : dist (Ψ_of p a) (Ψ_of p b) ^ 2 ≤ (lam * dist a b) ^ 2 := by
        rw [mul_pow, hpol]
        have hr_nn : 0 ≤ 4 * r₁ * r₂ := by positivity
        have h1 : (r₂ - r₁) ^ 2 ≤ lam ^ 2 * (r₂ - r₁) ^ 2 := by
          have : 1 ≤ lam ^ 2 := by nlinarith
          nlinarith [sq_nonneg (r₂ - r₁)]
        have h2 : 4 * r₁ * r₂ * Real.sin (titsAngle ρ₁ ρ₂ / 2) ^ 2 ≤
            lam ^ 2 * (4 * r₁ * r₂ * Real.sin (|φ₁ - φ₂| / 2) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hsin_sq hr_nn
          nlinarith
        linarith
      nlinarith [dist_nonneg (x := Ψ_of p a) (y := Ψ_of p b), mul_nonneg hlam_nn (dist_nonneg (x := a) (y := b))]
  · -- Unit-speed geodesic along every polar ray `φ ∈ [0, π]`
    intro φ hφ0 hφpi r₁ r₂
    let z : NNReal → HalfPlane := fun r =>
      ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos φ, r * Real.sin φ], by
        change 0 ≤ (r : ℝ) * Real.sin φ
        exact mul_nonneg r.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)⟩
    have hz_eq : ∀ r : NNReal, Ψ_of p (z r) = ρ_of p (L / Real.pi * φ) r := by
      intro r
      by_cases hr0 : (r : ℝ) = 0
      · have hr : r = 0 := NNReal.eq hr0
        subst hr
        have hn0 : ‖(z 0).1‖ = 0 := by
          rw [norm_eq_zero]; ext i; fin_cases i <;> simp [z]
        dsimp only [Ψ_of]
        have hsub : (⟨‖(z 0).1‖, norm_nonneg _⟩ : NNReal) = (0 : NNReal) := NNReal.eq hn0
        have h1 : (ρ_of p (L / Real.pi * polarAngle (z 0))) ⟨‖(z 0).1‖, norm_nonneg _⟩ = p := by
          rw [hsub]; exact (ρ_of p _).map_zero'
        have h2 : (ρ_of p (L / Real.pi * φ)) (0 : NNReal) = p := (ρ_of p _).map_zero'
        exact h1.trans h2.symm
      · have hr_pos : 0 < (r : ℝ) := lt_of_le_of_ne r.coe_nonneg (Ne.symm hr0)
        obtain ⟨hn, hpa⟩ := polarAngle_polar_eq (r : ℝ) hr_pos φ hφ0 hφpi
        dsimp only [Ψ_of]
        have hpa' : polarAngle (z r) = φ := hpa
        have hnn : (⟨‖(z r).1‖, norm_nonneg _⟩ : NNReal) = r := NNReal.eq hn
        rw [hpa', hnn]
    change dist (Ψ_of p (z r₁)) (Ψ_of p (z r₂)) = |(r₁ : ℝ) - (r₂ : ℝ)|
    rw [hz_eq r₁, hz_eq r₂, (ρ_of p _).dist_eq]
  · -- Asymptotic along each polar ray `φ ∈ [0, π]` to `α((L / π) φ)`
    intro φ hφ0 hφpi
    refine ⟨dist p o, fun r => ?_⟩
    let zr : HalfPlane :=
      ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos φ, r * Real.sin φ], by
        change 0 ≤ (r : ℝ) * Real.sin φ
        exact mul_nonneg r.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)⟩
    have hzr_eq : Ψ_of p zr = ρ_of p (L / Real.pi * φ) r := by
      by_cases hr0 : (r : ℝ) = 0
      · have hr : r = 0 := NNReal.eq hr0
        subst hr
        have hn0 : ‖zr.1‖ = 0 := by
          rw [norm_eq_zero]; ext i; fin_cases i <;> simp [zr]
        dsimp only [Ψ_of]
        have hsub : (⟨‖zr.1‖, norm_nonneg _⟩ : NNReal) = (0 : NNReal) := NNReal.eq hn0
        have h1 : (ρ_of p (L / Real.pi * polarAngle zr)) ⟨‖zr.1‖, norm_nonneg _⟩ = p := by
          rw [hsub]; exact (ρ_of p _).map_zero'
        have h2 : (ρ_of p (L / Real.pi * φ)) (0 : NNReal) = p := (ρ_of p _).map_zero'
        exact h1.trans h2.symm
      · have hr_pos : 0 < (r : ℝ) := lt_of_le_of_ne r.coe_nonneg (Ne.symm hr0)
        obtain ⟨hn, hpa⟩ := polarAngle_polar_eq (r : ℝ) hr_pos φ hφ0 hφpi
        dsimp only [Ψ_of]
        have hpa' : polarAngle zr = φ := hpa
        have hnn : (⟨‖zr.1‖, norm_nonneg _⟩ : NNReal) = r := NNReal.eq hn
        rw [hpa', hnn]
    change dist (Ψ_of p zr) (α (L / Real.pi * φ) r) ≤ dist p o
    rw [hzr_eq]
    exact hρ_spec p (L / Real.pi * φ) r
/-- For two rays inside an isometric `d`-flat `F : ℝ^d → X` along unit vectors `u, v : SphereVec d`,
their Tits angle equals `sphereDist u v = arccos ⟪u, v⟫`. -/
lemma flat_ray_titsAngle_eq_sphereDist {X : Type*} [MetricSpace X] {d : ℕ}
    (hcat : IsCAT0 X) {F : EuclideanSpace ℝ (Fin d) → X} (hF : IsFlat d F)
    {o : X} {ξ η : GeodesicRay o} {u v : SphereVec d}
    (hξ : ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u.1)) (ξ t) ≤ C)
    (hη : ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • v.1)) (η t) ≤ C) :
    titsAngle ξ η = sphereDist u v := by
  let ρu : GeodesicRay (F 0) :=
    { toFun := fun t => F ((t : ℝ) • u.1)
      map_zero' := by simp
      dist_eq := fun s t => by
        rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, u.2, mul_one] }
  let ρv : GeodesicRay (F 0) :=
    { toFun := fun t => F ((t : ℝ) • v.1)
      map_zero' := by simp
      dist_eq := fun s t => by
        rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, v.2, mul_one] }
  have heq : titsAngle ξ η = titsAngle ρu ρv :=
    rthp_titsAngle_eq_of_bdd_dist hcat
      (by rcases hξ with ⟨C, hC⟩; exact ⟨C, fun t => by rw [dist_comm]; exact hC t⟩)
      (by rcases hη with ⟨C, hC⟩; exact ⟨C, fun t => by rw [dist_comm]; exact hC t⟩)
  rw [heq]
  unfold titsAngle sphereDist
  have hconst : ∀ t : Set.Ioi (0 : ℝ),
      dist (ρu ⟨t.1, t.2.le⟩) (ρv ⟨t.1, t.2.le⟩) / (2 * t.1) = ‖u.1 - v.1‖ / 2 := by
    intro t
    change dist (F (t.1 • u.1)) (F (t.1 • v.1)) / (2 * t.1) = _
    rw [hF.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos t.2]
    field_simp [t.2.ne']
  have hsup : (⨆ t : Set.Ioi (0 : ℝ), dist (ρu ⟨t.1, t.2.le⟩) (ρv ⟨t.1, t.2.le⟩) / (2 * t.1)) =
      ‖u.1 - v.1‖ / 2 := by
    simp_rw [hconst]
    have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
    exact ciSup_const
  rw [hsup]
  have hnorm_uv : ‖u.1 - v.1‖ ^ 2 = 2 - 2 * inner ℝ u.1 v.1 := by
    rw [norm_sub_sq_real, u.2, v.2]; ring
  have hhalf_le1 : ‖u.1 - v.1‖ / 2 ≤ 1 := by
    have : ‖u.1 - v.1‖ ≤ ‖u.1‖ + ‖v.1‖ := norm_sub_le _ _
    rw [u.2, v.2] at this; linarith
  have hhalf_ge0 : 0 ≤ ‖u.1 - v.1‖ / 2 := div_nonneg (norm_nonneg _) zero_le_two
  have hθ_mem : 2 * Real.arcsin (‖u.1 - v.1‖ / 2) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.arcsin_nonneg.mpr hhalf_ge0], by linarith [Real.arcsin_le_pi_div_two (‖u.1 - v.1‖ / 2)]⟩
  have hcos_eq : Real.cos (2 * Real.arcsin (‖u.1 - v.1‖ / 2)) = inner ℝ u.1 v.1 := by
    have hsq := Real.cos_sq_add_sin_sq (Real.arcsin (‖u.1 - v.1‖ / 2))
    rw [Real.sin_arcsin (by linarith) hhalf_le1] at hsq
    rw [Real.cos_two_mul]
    nlinarith
  rw [← hcos_eq, Real.arccos_cos hθ_mem.1 hθ_mem.2]
/-- If a geodesic line `c : ℝ → X` stays within distance `a` of an isometric `2`-flat `F`, then
there exist `v₀ : ℝ²` and a unit vector `e₀ : SphereVec 2` such that the Euclidean line
`g₀(t) = F (v₀ + t • e₀)` stays within distance `a` of `c` (i.e. `∀ t, dist (c t) (g₀ t) ≤ a`). -/
lemma flat_line_parallel_to_geodesicLine {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {F : EuclideanSpace ℝ (Fin 2) → X} (hF : IsFlat 2 F)
    {c : ℝ → X} (hc : IsGeodesicLine c) {a : ℝ} (ha : 0 ≤ a)
    (hc_near : ∀ t : ℝ, ∃ u : EuclideanSpace ℝ (Fin 2), dist (c t) (F u) ≤ a) :
    ∃ (v₀ : EuclideanSpace ℝ (Fin 2)) (e₀ : SphereVec 2),
      ∀ t : ℝ, dist (c t) (F (v₀ + t • e₀.1)) ≤ a := by
  choose u hu using hc_near
  let v₀ : EuclideanSpace ℝ (Fin 2) := u 0
  have hnorm_pos : ∀ n : ℕ, 1 ≤ n →
      |‖((n : ℝ)⁻¹ • (u (n : ℝ) - v₀))‖ - 1| ≤ 2 * a / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdist_u : dist (F (u (n : ℝ))) (F v₀) = ‖u (n : ℝ) - v₀‖ := by
      rw [hF.dist_eq, dist_eq_norm]
    have hdist_c : dist (c (n : ℝ)) (c 0) = (n : ℝ) := by
      rw [hc, sub_zero, abs_of_pos hn_pos]
    have htri1 : dist (F (u (n : ℝ))) (F v₀) ≤ (n : ℝ) + 2 * a := by
      have h1 := dist_triangle (F (u (n : ℝ))) (c (n : ℝ)) (F v₀)
      have h2 := dist_triangle (c (n : ℝ)) (c 0) (F v₀)
      rw [dist_comm (F (u (n : ℝ))) (c (n : ℝ))] at h1
      linarith [hu (n : ℝ), hu 0]
    have htri2 : (n : ℝ) ≤ dist (F (u (n : ℝ))) (F v₀) + 2 * a := by
      have h1 := dist_triangle (c (n : ℝ)) (F (u (n : ℝ))) (c 0)
      have h2 := dist_triangle (F (u (n : ℝ))) (F v₀) (c 0)
      rw [dist_comm (F v₀) (c 0)] at h2
      linarith [hu (n : ℝ), hu 0]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos, ← hdist_u]
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 2 * a ≤ dist (F (u (n : ℝ))) (F v₀) by linarith)
        (inv_nonneg.mpr hn_pos.le)
      have hsimp : (n : ℝ)⁻¹ * ((n : ℝ) - 2 * a) = 1 - 2 * a / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    · have := mul_le_mul_of_nonneg_left htri1 (inv_nonneg.mpr hn_pos.le)
      have hsimp : (n : ℝ)⁻¹ * ((n : ℝ) + 2 * a) = 1 + 2 * a / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
  have hnorm_neg : ∀ n : ℕ, 1 ≤ n →
      |‖((n : ℝ)⁻¹ • (u (-(n : ℝ)) - v₀))‖ - 1| ≤ 2 * a / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdist_u : dist (F (u (-(n : ℝ)))) (F v₀) = ‖u (-(n : ℝ)) - v₀‖ := by
      rw [hF.dist_eq, dist_eq_norm]
    have hdist_c : dist (c (-(n : ℝ))) (c 0) = (n : ℝ) := by
      rw [hc, sub_zero, abs_neg, abs_of_pos hn_pos]
    have htri1 : dist (F (u (-(n : ℝ)))) (F v₀) ≤ (n : ℝ) + 2 * a := by
      have h1 := dist_triangle (F (u (-(n : ℝ)))) (c (-(n : ℝ))) (F v₀)
      have h2 := dist_triangle (c (-(n : ℝ))) (c 0) (F v₀)
      rw [dist_comm (F (u (-(n : ℝ)))) (c (-(n : ℝ)))] at h1
      linarith [hu (-(n : ℝ)), hu 0]
    have htri2 : (n : ℝ) ≤ dist (F (u (-(n : ℝ)))) (F v₀) + 2 * a := by
      have h1 := dist_triangle (c (-(n : ℝ))) (F (u (-(n : ℝ)))) (c 0)
      have h2 := dist_triangle (F (u (-(n : ℝ)))) (F v₀) (c 0)
      rw [dist_comm (F v₀) (c 0)] at h2
      linarith [hu (-(n : ℝ)), hu 0]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos, ← hdist_u]
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 2 * a ≤ dist (F (u (-(n : ℝ)))) (F v₀) by linarith)
        (inv_nonneg.mpr hn_pos.le)
      have hsimp : (n : ℝ)⁻¹ * ((n : ℝ) - 2 * a) = 1 - 2 * a / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    · have := mul_le_mul_of_nonneg_left htri1 (inv_nonneg.mpr hn_pos.le)
      have hsimp : (n : ℝ)⁻¹ * ((n : ℝ) + 2 * a) = 1 + 2 * a / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
  let wp : ℕ → EuclideanSpace ℝ (Fin 2) := fun n => ((n + 1 : ℕ) : ℝ)⁻¹ • (u ((n + 1 : ℕ) : ℝ) - v₀)
  let wn : ℕ → EuclideanSpace ℝ (Fin 2) := fun n => ((n + 1 : ℕ) : ℝ)⁻¹ • (u (-((n + 1 : ℕ) : ℝ)) - v₀)
  have hwp_mem : ∀ n, wp n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + 2 * a) := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (abs_le.mp (hnorm_pos (n + 1) (Nat.succ_pos n))).2
    have h2 : 2 * a / ((n + 1 : ℕ) : ℝ) ≤ 2 * a :=
      div_le_self (by linarith) (by exact_mod_cast Nat.succ_pos n)
    linarith
  have hwn_mem : ∀ n, wn n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + 2 * a) := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (abs_le.mp (hnorm_neg (n + 1) (Nat.succ_pos n))).2
    have h2 : 2 * a / ((n + 1 : ℕ) : ℝ) ≤ 2 * a :=
      div_le_self (by linarith) (by exact_mod_cast Nat.succ_pos n)
    linarith
  obtain ⟨e₀_vec, _, φ₁, hφ₁_mono, hwp_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + 2 * a)).tendsto_subseq hwp_mem
  obtain ⟨e₀'_vec, _, φ₂, hφ₂_mono, hwn_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + 2 * a)).tendsto_subseq
      (fun k => hwn_mem (φ₁ k))
  have he₀_norm : ‖e₀_vec‖ = 1 := by
    have hlim_n : Tendsto (fun k => ‖wp (φ₁ k)‖) atTop (nhds ‖e₀_vec‖) := hwp_lim.norm
    have hlim_1 : Tendsto (fun k => ‖wp (φ₁ k)‖) atTop (nhds 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (2 * a / ε)
      filter_upwards [eventually_ge_atTop K] with k hk
      rw [Real.dist_eq]
      have hge : (K : ℝ) < ((φ₁ k + 1 : ℕ) : ℝ) := by
        have := hφ₁_mono.id_le k
        exact_mod_cast (Nat.lt_succ_of_le (hk.trans this))
      have h1 := hnorm_pos (φ₁ k + 1) (Nat.succ_pos _)
      have h2 : 2 * a / ((φ₁ k + 1 : ℕ) : ℝ) < ε := by
        have hpos : (0 : ℝ) < ((φ₁ k + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have hmul := (div_lt_iff₀ hε).mp hK
        nlinarith
      exact h1.trans_lt h2
    exact tendsto_nhds_unique hlim_n hlim_1
  have he₀'_norm : ‖e₀'_vec‖ = 1 := by
    have hlim_n : Tendsto (fun k => ‖wn (φ₁ (φ₂ k))‖) atTop (nhds ‖e₀'_vec‖) := hwn_lim.norm
    have hlim_1 : Tendsto (fun k => ‖wn (φ₁ (φ₂ k))‖) atTop (nhds 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (2 * a / ε)
      filter_upwards [eventually_ge_atTop K] with k hk
      rw [Real.dist_eq]
      have hge : (K : ℝ) < ((φ₁ (φ₂ k) + 1 : ℕ) : ℝ) := by
        have := (hφ₁_mono.comp hφ₂_mono).id_le k
        exact_mod_cast (Nat.lt_succ_of_le (hk.trans this))
      have h1 := hnorm_neg (φ₁ (φ₂ k) + 1) (Nat.succ_pos _)
      have h2 : 2 * a / ((φ₁ (φ₂ k) + 1 : ℕ) : ℝ) < ε := by
        have hpos : (0 : ℝ) < ((φ₁ (φ₂ k) + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have hmul := (div_lt_iff₀ hε).mp hK
        nlinarith
      exact h1.trans_lt h2
    exact tendsto_nhds_unique hlim_n hlim_1
  have hpos_near : ∀ t : ℝ, 0 ≤ t → dist (c t) (F (v₀ + t • e₀_vec)) ≤ a := by
    intro t ht
    have hlim : Tendsto (fun k => dist (c t) (F (v₀ + t • wp (φ₁ k)))) atTop
        (nhds (dist (c t) (F (v₀ + t • e₀_vec)))) :=
      tendsto_const_nhds.dist (hF.continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.smul hwp_lim)))
    refine le_of_tendsto hlim ?_
    obtain ⟨K, hK⟩ := exists_nat_gt t
    filter_upwards [eventually_ge_atTop K] with k hk
    let N : ℝ := ((φ₁ k + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have ht_le : t ≤ N := by
      have := hφ₁_mono.id_le k
      have h1 : (K : ℝ) ≤ (φ₁ k + 1 : ℕ) := by exact_mod_cast (hk.trans (this.trans (Nat.le_succ _)))
      linarith
    let γc : ℝ → X := fun s => c (s * N)
    let γF : ℝ → X := fun s => F (v₀ + s • (u N - v₀))
    have hγc : IsGeodesicSegment (c 0) (c N) γc := by
      refine ⟨by simp [γc], by simp [γc], fun s₁ _ s₂ _ => ?_⟩
      dsimp only [γc]; rw [hc, hc, zero_sub, abs_neg, abs_of_pos hN_pos]
      have : s₁ * N - s₂ * N = (s₁ - s₂) * N := by ring
      rw [this, abs_mul, abs_of_pos hN_pos]
    have hγF : IsGeodesicSegment (F v₀) (F (u N)) γF := by
      refine ⟨by simp [γF], by simp [γF], fun s₁ _ s₂ _ => ?_⟩
      dsimp only [γF]; rw [hF.dist_eq, hF.dist_eq, dist_eq_norm, dist_eq_norm]
      have h1 : (v₀ + s₁ • (u N - v₀)) - (v₀ + s₂ • (u N - v₀)) = (s₁ - s₂) • (u N - v₀) := by module
      have h2 : v₀ - u N = -(u N - v₀) := by abel
      rw [h1, h2, norm_smul, Real.norm_eq_abs, norm_neg]
    have hconv := cat0_dist_convex hcat hγc hγF ⟨div_nonneg ht hN_pos.le, (div_le_one hN_pos).mpr ht_le⟩
    have hγc_t : γc (t / N) = c t := by dsimp [γc]; rw [div_mul_cancel₀ _ hN_pos.ne']
    have hγF_t : γF (t / N) = F (v₀ + t • wp (φ₁ k)) := by
      dsimp only [γF, wp, N]
      rw [smul_smul, div_eq_mul_inv]
    rw [hγc_t, hγF_t] at hconv
    have h0 := hu 0
    have hN' := hu N
    nlinarith [div_nonneg ht hN_pos.le, (div_le_one hN_pos).mpr ht_le]
  have hneg_near : ∀ t : ℝ, 0 ≤ t → dist (c (-t)) (F (v₀ + t • e₀'_vec)) ≤ a := by
    intro t ht
    have hlim : Tendsto (fun k => dist (c (-t)) (F (v₀ + t • wn (φ₁ (φ₂ k))))) atTop
        (nhds (dist (c (-t)) (F (v₀ + t • e₀'_vec)))) :=
      tendsto_const_nhds.dist (hF.continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.smul hwn_lim)))
    refine le_of_tendsto hlim ?_
    obtain ⟨K, hK⟩ := exists_nat_gt t
    filter_upwards [eventually_ge_atTop K] with k hk
    let N : ℝ := ((φ₁ (φ₂ k) + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have ht_le : t ≤ N := by
      have := (hφ₁_mono.comp hφ₂_mono).id_le k
      have h1 : (K : ℝ) ≤ (φ₁ (φ₂ k) + 1 : ℕ) := by exact_mod_cast (hk.trans (this.trans (Nat.le_succ _)))
      linarith
    let γc : ℝ → X := fun s => c (-(s * N))
    let γF : ℝ → X := fun s => F (v₀ + s • (u (-N) - v₀))
    have hγc : IsGeodesicSegment (c 0) (c (-N)) γc := by
      refine ⟨by simp [γc], by simp [γc], fun s₁ _ s₂ _ => ?_⟩
      dsimp only [γc]; rw [hc, hc, zero_sub, neg_neg, abs_of_pos hN_pos]
      have : -(s₁ * N) - -(s₂ * N) = -((s₁ - s₂) * N) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos hN_pos]
    have hγF : IsGeodesicSegment (F v₀) (F (u (-N))) γF := by
      refine ⟨by simp [γF], by simp [γF], fun s₁ _ s₂ _ => ?_⟩
      dsimp only [γF]; rw [hF.dist_eq, hF.dist_eq, dist_eq_norm, dist_eq_norm]
      have h1 : (v₀ + s₁ • (u (-N) - v₀)) - (v₀ + s₂ • (u (-N) - v₀)) = (s₁ - s₂) • (u (-N) - v₀) := by module
      have h2 : v₀ - u (-N) = -(u (-N) - v₀) := by abel
      rw [h1, h2, norm_smul, Real.norm_eq_abs, norm_neg]
    have hconv := cat0_dist_convex hcat hγc hγF ⟨div_nonneg ht hN_pos.le, (div_le_one hN_pos).mpr ht_le⟩
    have hγc_t : γc (t / N) = c (-t) := by dsimp [γc]; rw [div_mul_cancel₀ _ hN_pos.ne']
    have hγF_t : γF (t / N) = F (v₀ + t • wn (φ₁ (φ₂ k))) := by
      dsimp only [γF, wn, N]
      rw [smul_smul, div_eq_mul_inv]
    rw [hγc_t, hγF_t] at hconv
    have h0 := hu 0
    have hN' := hu (-N)
    nlinarith [div_nonneg ht hN_pos.le, (div_le_one hN_pos).mpr ht_le]
  have he_opp : e₀'_vec = -e₀_vec := by
    have hge2 : 2 ≤ ‖e₀_vec - e₀'_vec‖ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let t : ℝ := max 1 (2 * a / ε + 1)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 : dist (c t) (c (-t)) = 2 * t := by
        rw [hc]; have : t - -t = 2 * t := by ring
        rw [this, abs_of_pos (by linarith)]
      have h2 : dist (F (v₀ + t • e₀_vec)) (F (v₀ + t • e₀'_vec)) = t * ‖e₀_vec - e₀'_vec‖ := by
        rw [hF.dist_eq, dist_eq_norm]
        have : (v₀ + t • e₀_vec) - (v₀ + t • e₀'_vec) = t • (e₀_vec - e₀'_vec) := by module
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have htri := dist_triangle (c t) (F (v₀ + t • e₀_vec)) (c (-t))
      have htri2 := dist_triangle (F (v₀ + t • e₀_vec)) (F (v₀ + t • e₀'_vec)) (c (-t))
      rw [dist_comm (F (v₀ + t • e₀'_vec)) (c (-t))] at htri2
      have hcomb : 2 * t ≤ t * ‖e₀_vec - e₀'_vec‖ + 2 * a := by
        linarith [hpos_near t ht_pos.le, hneg_near t ht_pos.le]
      have h2a_lt : 2 * a ≤ t * ε := by
        have hgt : 2 * a / ε < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have := (div_lt_iff₀ hε).mp hgt; linarith
      nlinarith
    have hsq : ‖e₀_vec + e₀'_vec‖ ^ 2 = 0 := by
      have hpar := parallelogram_law_with_norm ℝ e₀_vec e₀'_vec
      rw [he₀_norm, he₀'_norm] at hpar
      have hsub_sq : 4 ≤ ‖e₀_vec - e₀'_vec‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖e₀_vec + e₀'_vec‖]
    have hadd0 : e₀_vec + e₀'_vec = 0 := by
      rw [← norm_eq_zero]; nlinarith [norm_nonneg (e₀_vec + e₀'_vec)]
    exact eq_neg_of_add_eq_zero_right hadd0
  refine ⟨v₀, ⟨e₀_vec, he₀_norm⟩, fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · exact hpos_near t ht
  · have h1 := hneg_near (-t) (neg_nonneg.mpr ht)
    rw [neg_neg, he_opp, smul_neg, neg_smul, neg_neg] at h1
    exact h1
/-- Diagonal Arzelà–Ascoli extraction for uniformly Lipschitz maps from a separable metric space
`Z` into a proper metric space `X` bounded at one basepoint `z₀`. -/
lemma exists_subseq_tendsto_of_lipschitz {Z X : Type*} [MetricSpace Z] [TopologicalSpace.SeparableSpace Z]
    [MetricSpace X] [ProperSpace X] (z₀ : Z) (K : NNReal) (R : ℝ)
    (f : ℕ → Z → X) (x₀ : X)
    (hlip : ∀ n, LipschitzWith K (f n))
    (hbdd : ∀ n, dist x₀ (f n z₀) ≤ R) :
    ∃ (φ : ℕ → ℕ) (f_lim : Z → X),
      StrictMono φ ∧ LipschitzWith K f_lim ∧
      ∀ z : Z, Tendsto (fun k => f (φ k) z) atTop (nhds (f_lim z)) := by
  classical
  have : Nonempty Z := ⟨z₀⟩
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq Z
  have hmem_ball : ∀ (i n : ℕ), f n (d i) ∈ Metric.closedBall x₀ (R + (K : ℝ) * dist z₀ (d i)) := by
    intro i n
    rw [Metric.mem_closedBall, dist_comm]
    calc dist x₀ (f n (d i)) ≤ dist x₀ (f n z₀) + dist (f n z₀) (f n (d i)) := dist_triangle _ _ _
      _ ≤ R + (K : ℝ) * dist z₀ (d i) := add_le_add (hbdd n) ((hlip n).dist_le_mul z₀ (d i))
  have hstep : ∀ (i : ℕ) (σ : ℕ → ℕ),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ y : X, Tendsto (fun k => f (σ (τ k)) (d i)) atTop (nhds y) := by
    intro i σ
    obtain ⟨y, _, τ, hτ_mono, hτ_lim⟩ :=
      (isCompact_closedBall x₀ (R + (K : ℝ) * dist z₀ (d i))).tendsto_subseq (fun k => hmem_ball i (σ k))
    exact ⟨τ, hτ_mono, y, hτ_lim⟩
  let step_sub : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun i σ => Classical.choose (hstep i σ)
  have hstep_mono : ∀ i σ, StrictMono (step_sub i σ) := fun i σ =>
    (Classical.choose_spec (hstep i σ)).1
  have hstep_lim : ∀ (i : ℕ) (σ : ℕ → ℕ), ∃ y : X, Tendsto (fun k => f (σ (step_sub i σ k)) (d i)) atTop (nhds y) :=
    fun i σ => (Classical.choose_spec (hstep i σ)).2
  let build : ℕ → ℕ → ℕ :=
    Nat.rec (step_sub 0 id) (fun m prev => prev ∘ step_sub (m + 1) prev)
  have hbuild_mono : ∀ m, StrictMono (build m) := by
    intro m
    induction m with
    | zero => exact hstep_mono 0 id
    | succ m ih => exact ih.comp (hstep_mono (m + 1) (build m))
  have hbuild_lim : ∀ m : ℕ, ∃ y : X, Tendsto (fun k => f (build m k) (d m)) atTop (nhds y) := by
    intro m
    cases m with
    | zero => exact hstep_lim 0 id
    | succ m => exact hstep_lim (m + 1) (build m)
  have hfactor : ∀ m n : ℕ, m ≤ n → ∃ α : ℕ → ℕ, StrictMono α ∧ build n = build m ∘ α := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n' _ ih =>
      rcases ih with ⟨α, hα_mono, hα_eq⟩
      refine ⟨α ∘ step_sub (n' + 1) (build n'), hα_mono.comp (hstep_mono (n' + 1) (build n')), ?_⟩
      change build n' ∘ step_sub (n' + 1) (build n') = build m ∘ (α ∘ step_sub (n' + 1) (build n'))
      rw [hα_eq]; rfl
  let φ : ℕ → ℕ := fun k => build k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨α, hα_mono, hα_eq⟩ := hfactor k (k + 1) (Nat.le_succ k)
    change build k k < build (k + 1) (k + 1)
    rw [hα_eq, Function.comp_apply]
    exact hbuild_mono k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hα_mono.id_le (k + 1)))
  have hd_conv : ∀ m : ℕ, ∃ y : X, Tendsto (fun k => f (φ k) (d m)) atTop (nhds y) := by
    intro m
    obtain ⟨y, hy⟩ := hbuild_lim m
    refine ⟨y, ?_⟩
    have hex_β : ∀ k ≥ m, ∃ j ≥ k, φ k = build m j := by
      intro k hk
      obtain ⟨α, hα_mono, hα_eq⟩ := hfactor m k hk
      exact ⟨α k, hα_mono.id_le k, by dsimp [φ]; rw [hα_eq]; rfl⟩
    rw [Metric.tendsto_nhds] at hy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hy ε hε)
    filter_upwards [eventually_ge_atTop (max m N)] with k hk
    obtain ⟨j, hjk, hjeq⟩ := hex_β k ((le_max_left m N).trans hk)
    rw [hjeq]
    exact hN j (((le_max_right m N).trans hk).trans hjk)
  have hall_cauchy : ∀ z : Z, CauchySeq (fun k => f (φ k) z) := by
    intro z
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (3 * ((K : ℝ) + 1))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hne : (Metric.ball z δ ∩ Set.range d).Nonempty :=
      hd_dense.inter_open_nonempty _ Metric.isOpen_ball ⟨z, Metric.mem_ball_self hδ_pos⟩
    rcases hne with ⟨_, hball, ⟨m, rfl⟩⟩
    obtain ⟨y, hy⟩ := hd_conv m
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hy (ε / 6) (by positivity))
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    have hd_lt : dist (d m) z < δ := Metric.mem_ball.mp hball
    have hK_lt : (K : ℝ) * dist (d m) z < ε / 3 := by
      have h1 : (K : ℝ) * dist (d m) z ≤ ((K : ℝ) + 1) * dist (d m) z :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      have h2 : ((K : ℝ) + 1) * dist (d m) z < ((K : ℝ) + 1) * δ :=
        mul_lt_mul_of_pos_left hd_lt (by positivity)
      have h3 : ((K : ℝ) + 1) * δ = ε / 3 := by
        dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < (K : ℝ) + 1).ne']
      linarith
    have h1 : dist (f (φ k₁) z) (f (φ k₁) (d m)) ≤ (K : ℝ) * dist (d m) z := by
      rw [dist_comm (d m) z]; exact (hlip (φ k₁)).dist_le_mul z (d m)
    have h2 : dist (f (φ k₂) (d m)) (f (φ k₂) z) ≤ (K : ℝ) * dist (d m) z :=
      (hlip (φ k₂)).dist_le_mul (d m) z
    have h3 : dist (f (φ k₁) (d m)) (f (φ k₂) (d m)) < ε / 3 := by
      have := dist_triangle (f (φ k₁) (d m)) y (f (φ k₂) (d m))
      rw [dist_comm y (f (φ k₂) (d m))] at this
      linarith [hN k₁ hk₁, hN k₂ hk₂]
    have htri1 := dist_triangle (f (φ k₁) z) (f (φ k₁) (d m)) (f (φ k₂) z)
    have htri2 := dist_triangle (f (φ k₁) (d m)) (f (φ k₂) (d m)) (f (φ k₂) z)
    linarith
  choose f_lim hf_lim using fun z => cauchySeq_tendsto_of_complete (hall_cauchy z)
  have hf_lip : LipschitzWith K f_lim :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ =>
      le_of_tendsto ((hf_lim z₁).dist (hf_lim z₂))
        (Eventually.of_forall fun k => (hlip (φ k)).dist_le_mul z₁ z₂)
  exact ⟨φ, f_lim, hφ_mono, hf_lip, hf_lim⟩
/-- Canonical basepoint change map `GeodesicRay o → GeodesicRay o'` in a proper CAT(0) space. -/
noncomputable def changeBasepoint {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {o : X} (o' : X) (ξ : GeodesicRay o) : GeodesicRay o' :=
  Classical.choose (exists_ray_from_asymptotic hcat o' ξ)
lemma changeBasepoint_dist_le {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {o : X} (o' : X) (ξ : GeodesicRay o) (t : NNReal) :
    dist (changeBasepoint hcat o' ξ t) (ξ t) ≤ dist o' o := by
  rcases Classical.choose_spec (exists_ray_from_asymptotic hcat o' ξ) with ⟨_, _, _, _, hdist, _⟩
  exact hdist t
lemma changeBasepoint_inv {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {o : X} (o' : X) (ξ : GeodesicRay o) :
    changeBasepoint hcat o (changeBasepoint hcat o' ξ) = ξ := by
  refine ray_eq_of_bdd_dist hcat ⟨dist o o' + dist o' o, fun t => ?_⟩
  linarith [dist_triangle (changeBasepoint hcat o (changeBasepoint hcat o' ξ) t)
    (changeBasepoint hcat o' ξ t) (ξ t),
    changeBasepoint_dist_le hcat o (changeBasepoint hcat o' ξ) t,
    changeBasepoint_dist_le hcat o' ξ t]
lemma changeBasepoint_titsAngle {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {o : X} (o' : X) (ξ η : GeodesicRay o) :
    titsAngle (changeBasepoint hcat o' ξ) (changeBasepoint hcat o' η) = titsAngle ξ η :=
  rthp_titsAngle_eq_of_bdd_dist hcat ⟨dist o' o, changeBasepoint_dist_le hcat o' ξ⟩
    ⟨dist o' o, changeBasepoint_dist_le hcat o' η⟩
lemma changeBasepoint_titsDist {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {o : X} (o' : X) (ξ η : GeodesicRay o) :
    titsDist (changeBasepoint hcat o' ξ) (changeBasepoint hcat o' η) = titsDist ξ η := by
  have hle : ∀ {p q : X} (u v : GeodesicRay p),
      titsDist (changeBasepoint hcat q u) (changeBasepoint hcat q v) ≤ titsDist u v := by
    intro p q u v
    unfold titsDist
    refine le_iInf fun γ => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hcont => ?_
    let γ' : ℝ → GeodesicRay q := fun s => changeBasepoint hcat q (γ s)
    refine iInf_le_of_le γ' (iInf_le_of_le (by simp [γ', h0]) (iInf_le_of_le (by simp [γ', h1])
      (iInf_le_of_le ?_ ?_)))
    · intro t ht ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := hcont t ht ε hε
      exact ⟨δ, hδ, fun s hs hst => by
        dsimp only [γ']; rw [changeBasepoint_titsAngle]; exact hδ_spec s hs hst⟩
    · unfold titsCurveLength
      refine iSup_le fun n => iSup_le fun P => iSup_le fun hP => iSup_le fun hP0 => iSup_le fun hPn => ?_
      refine le_iSup_of_le n (le_iSup_of_le P (le_iSup_of_le hP (le_iSup_of_le hP0 (le_iSup_of_le hPn ?_))))
      simp only [γ', changeBasepoint_titsAngle]
      exact le_rfl
  refine le_antisymm (hle ξ η) ?_
  have h2 := hle (p := o') (q := o) (changeBasepoint hcat o' ξ) (changeBasepoint hcat o' η)
  rwa [changeBasepoint_inv, changeBasepoint_inv] at h2
lemma changeBasepoint_localGeodesic {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) {o : X} (o' : X) {L : ℝ} {α : ℝ → GeodesicRay o}
    (hα : IsTitsLocalGeodesic L α) :
    IsTitsLocalGeodesic L (fun t => changeBasepoint hcat o' (α t)) := by
  refine ⟨hα.1, fun t ht => ?_⟩
  obtain ⟨δ, hδ, hspec⟩ := hα.2 t ht
  exact ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ h1 h2 => by
    rw [changeBasepoint_titsDist]; exact hspec s₁ hs₁ s₂ hs₂ h1 h2⟩
/-- Every area-minimizing local `2`-cycle is a local integral `2`-cycle. -/
lemma isLocalIntegral2Cycle_of_areaMinimizing {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : MetricFunctional X 2} (hS : IsAreaMinimizingLocal2Cycle S) :
    IsLocalIntegral2Cycle S := fun p r hr => by
  obtain ⟨T_r, h1, h2, h3, h4, _⟩ := hS p r hr
  exact ⟨T_r, h1, h2, h3, h4⟩
/-- Pushing forward a parametrized half-plane current along an isometry equivalence `f : X ≃ᵢ X`
equals the half-plane current of the post-composed map `f ∘ Ψ`. -/
lemma currentPushforward_isometryEquiv_halfPlaneCurrent {X : Type*} [MetricSpace X]
    (f : X ≃ᵢ X) (Ψ : HalfPlane → X) :
    currentPushforward f (halfPlaneCurrent Ψ) = halfPlaneCurrent (f ∘ Ψ) := by
  ext b π
  dsimp only [currentPushforward, halfPlaneCurrent]
  have hadm_iff : AdmissibleTuple (b ∘ f) (fun i => π i ∘ f) ↔ AdmissibleTuple b π := by
    constructor
    · intro h
      have h1 := admissibleTuple_comp_isometry f.symm.isometry h
      have hb : (b ∘ f) ∘ f.symm = b := by ext x; simp
      have hπ : (fun i => (π i ∘ f) ∘ f.symm) = π := by ext i x; simp
      rwa [hb, hπ] at h1
    · exact admissibleTuple_comp_isometry f.isometry
  by_cases hadm : AdmissibleTuple b π
  · simp only [hadm, hadm_iff.mpr hadm, ↓reduceIte, Function.comp_apply]
  · simp only [hadm, hadm_iff.not.mpr hadm, ↓reduceIte]
/-- Support of the doubled half-plane current `Q = inclPos_# H - refl_# inclPos_# H` is contained
in the closure of `range (inclPos ∘ Ψ) ∪ range (inclNeg ∘ Ψ)`. -/
lemma currentSupport_doubledHalfPlane_subset {X : Type} [MetricSpace X] [ProperSpace X]
    {F : EuclideanSpace ℝ (Fin 2) → X} (D : FlatDoubleData F) (Ψ : HalfPlane → X) :
    letI := D.instMetric
    let Q : MetricFunctional D.Xhat 2 :=
      currentSub (currentPushforward D.inclPos (halfPlaneCurrent Ψ))
        (currentPushforward D.refl (currentPushforward D.inclPos (halfPlaneCurrent Ψ)))
    currentSupport Q ⊆ closure (Set.range (D.inclPos ∘ Ψ) ∪ Set.range (D.inclNeg ∘ Ψ)) := by
  let _ := D.instMetric
  intro Q x hx
  by_contra hnot
  have hopen : IsOpen (closure (Set.range (D.inclPos ∘ Ψ) ∪ Set.range (D.inclNeg ∘ Ψ)))ᶜ :=
    isClosed_closure.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen x hnot with ⟨r, hr, hball⟩
  obtain ⟨b, π, hadm, hsupp, hne⟩ := hx r hr
  have hb_pos : ∀ z : HalfPlane, b (D.inclPos (Ψ z)) = 0 := by
    intro z
    by_contra h0
    have hmem : D.inclPos (Ψ z) ∈ Metric.ball x r := hsupp h0
    exact hball hmem (subset_closure (Or.inl ⟨z, rfl⟩))
  have hb_neg : ∀ z : HalfPlane, b (D.refl (D.inclPos (Ψ z))) = 0 := by
    intro z
    rw [D.refl_pos]
    by_contra h0
    have hmem : D.inclNeg (Ψ z) ∈ Metric.ball x r := hsupp h0
    exact hball hmem (subset_closure (Or.inr ⟨z, rfl⟩))
  have hzero1 : currentPushforward D.inclPos (halfPlaneCurrent Ψ) b π = 0 := by
    dsimp only [currentPushforward, halfPlaneCurrent]
    split_ifs
    · have h0 : ∀ z : EuclideanSpace ℝ (Fin 2),
          (if hz : 0 ≤ z 1 then b (D.inclPos (Ψ ⟨z, hz⟩)) else 0) = 0 := fun z => by
        split_ifs with hz
        · exact hb_pos ⟨z, hz⟩
        · rfl
      simp [h0]
    · rfl
  have hzero2 : currentPushforward D.refl (currentPushforward D.inclPos (halfPlaneCurrent Ψ)) b π = 0 := by
    dsimp only [currentPushforward, halfPlaneCurrent]
    split_ifs
    · have h0 : ∀ z : EuclideanSpace ℝ (Fin 2),
          (if hz : 0 ≤ z 1 then b (D.refl (D.inclPos (Ψ ⟨z, hz⟩))) else 0) = 0 := fun z => by
        split_ifs with hz
        · exact hb_neg ⟨z, hz⟩
        · rfl
      simp [h0]
    · rfl
  exact hne (by dsimp only [Q, currentSub]; rw [hzero1, hzero2, sub_self])
/-- Signed projection map `Φ : X̂ → ℝ²` for Step 1 of `prop:rt_half_plane`, combining the signed
distance to the line `g₀(t) = F (v₀ + t • e₀)` inside `F` with the signed distance `±d(·, F)` in
the Reshetnyak double `X̂ = X⁻ ∪_F X⁺`. -/
lemma exists_signedFlatDoubleMap {X : Type} [MetricSpace X] [ProperSpace X]
    (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F) (D : FlatDoubleData F)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (e₀ e₁ : SphereVec 2) (horth : inner ℝ e₀.1 e₁.1 = 0) :
    letI := D.instMetric
    ∃ Φ : D.Xhat → EuclideanSpace ℝ (Fin 2),
      LipschitzWith (Real.toNNReal (Real.sqrt 2)) Φ ∧
      (∀ x : D.Xhat, (Φ (D.refl x)) 0 = (Φ x) 0 ∧ (Φ (D.refl x)) 1 = -(Φ x) 1) ∧
      (∀ x : D.Xhat, Φ x = 0 ↔ ∃ t : ℝ, x = D.inclPos (F (v₀ + t • e₀.1))) ∧
      (∀ y : X, 0 ≤ (Φ (D.inclPos y)) 1) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        (Φ (D.inclPos (F (v₀ + w)))) 0 = inner ℝ w e₁.1 ∧ (Φ (D.inclPos (F (v₀ + w)))) 1 = 0) ∧
      (∀ x : D.Xhat, ∃ t : ℝ, dist x (D.inclPos (F (v₀ + t • e₀.1))) ≤ Real.sqrt 2 * ‖Φ x‖) := by
  classical
  let _ := D.instMetric
  let _ := D.instProper
  let F_hat_map : EuclideanSpace ℝ (Fin 2) → D.Xhat := D.inclPos ∘ F
  have hF_hat : IsFlat 2 F_hat_map := D.inclPos_isom.comp hF
  let F_hat : Set D.Xhat := Set.range F_hat_map
  have hF_hat_conv : IsClosedConvex F_hat := rthp_isClosedConvex_range_flat D.cat0 hF_hat
  have hF_hat_ne : F_hat.Nonempty := ⟨F_hat_map 0, 0, rfl⟩
  have hrefl_fix_F : ∀ w : EuclideanSpace ℝ (Fin 2), D.refl (F_hat_map w) = F_hat_map w := by
    intro w
    dsimp only [F_hat_map, Function.comp_apply]
    rw [D.refl_pos]
    exact ((D.seam (F w) (F w)).mpr ⟨rfl, ⟨w, rfl⟩⟩).symm
  let π_F : D.Xhat → D.Xhat := projClosedConvex hF_hat_conv.1 hF_hat_ne
  have hπ_lip : LipschitzWith 1 π_F := projClosedConvex_lipschitz D.cat0 hF_hat_conv hF_hat_ne
  have hπ_refl : ∀ x : D.Xhat, π_F (D.refl x) = π_F x := by
    intro x
    have hmem_x : π_F x ∈ F_hat := projClosedConvex_mem hF_hat_conv.1 hF_hat_ne x
    have hmem_rx : π_F (D.refl x) ∈ F_hat := projClosedConvex_mem hF_hat_conv.1 hF_hat_ne (D.refl x)
    have hfix_p : D.refl (π_F x) = π_F x := by
      rcases hmem_x with ⟨w, hw⟩; rw [← hw, hrefl_fix_F]
    have hmin_rx : ∀ y ∈ F_hat, dist (D.refl x) (π_F x) ≤ dist (D.refl x) y := by
      intro y hy
      have hfix_y : D.refl y = y := by rcases hy with ⟨w, hw⟩; rw [← hw, hrefl_fix_F]
      calc dist (D.refl x) (π_F x) = dist (D.refl x) (D.refl (π_F x)) := by rw [hfix_p]
        _ = dist x (π_F x) := D.refl_isom.dist_eq _ _
        _ ≤ dist x y := projClosedConvex_min hF_hat_conv.1 hF_hat_ne x y hy
        _ = dist (D.refl x) (D.refl y) := (D.refl_isom.dist_eq _ _).symm
        _ = dist (D.refl x) y := by rw [hfix_y]
    have h1 := nearest_proj_sq_add_le D.cat0 hF_hat_conv hmem_x hmin_rx hmem_rx
    have h2 : dist (D.refl x) (π_F (D.refl x)) ≤ dist (D.refl x) (π_F x) :=
      projClosedConvex_min hF_hat_conv.1 hF_hat_ne (D.refl x) (π_F x) hmem_x
    have hd0 : dist (π_F x) (π_F (D.refl x)) = 0 := by
      nlinarith [dist_nonneg (x := D.refl x) (y := π_F (D.refl x)),
        dist_nonneg (x := π_F x) (y := π_F (D.refl x))]
    exact (dist_eq_zero.mp hd0).symm
  let F_inv : D.Xhat → EuclideanSpace ℝ (Fin 2) := fun x =>
    Classical.choose (projClosedConvex_mem hF_hat_conv.1 hF_hat_ne x)
  have hF_inv_eq : ∀ x : D.Xhat, F_hat_map (F_inv x) = π_F x := fun x =>
    Classical.choose_spec (projClosedConvex_mem hF_hat_conv.1 hF_hat_ne x)
  have hF_inv_F : ∀ w : EuclideanSpace ℝ (Fin 2), F_inv (F_hat_map w) = w := fun w => by
    apply hF_hat.injective
    rw [hF_inv_eq]
    exact projClosedConvex_eq_self hF_hat_conv.1 hF_hat_ne ⟨w, rfl⟩
  have hF_inv_lip : LipschitzWith 1 F_inv :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [← hF_hat.dist_eq, hF_inv_eq, hF_inv_eq]
      exact hπ_lip.dist_le_mul x y
  have hF_inv_refl : ∀ x : D.Xhat, F_inv (D.refl x) = F_inv x := fun x => by
    apply hF_hat.injective
    rw [hF_inv_eq, hF_inv_eq, hπ_refl]
  let u_hat : D.Xhat → ℝ := fun x => inner ℝ (F_inv x - v₀) e₁.1
  have hu_lip : LipschitzWith 1 u_hat :=
    LipschitzWith.of_dist_le_mul fun x y => by
      dsimp only [u_hat]
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← inner_sub_left]
      have hsub : (F_inv x - v₀) - (F_inv y - v₀) = F_inv x - F_inv y := by abel
      rw [hsub]
      calc |inner ℝ (F_inv x - F_inv y) e₁.1| ≤ ‖F_inv x - F_inv y‖ * ‖e₁.1‖ := abs_real_inner_le_norm _ _
        _ = dist (F_inv x) (F_inv y) := by rw [e₁.2, mul_one, dist_eq_norm]
        _ ≤ dist x y := by simpa using hF_inv_lip.dist_le_mul x y
  let D_signed : D.Xhat → ℝ := fun x =>
    if x ∈ Set.range D.inclPos then Metric.infDist x F_hat else -(Metric.infDist x F_hat)
  have hinf_eq_dist : ∀ x : D.Xhat, Metric.infDist x F_hat = dist x (π_F x) := fun x => by
    apply le_antisymm
    · exact Metric.infDist_le_dist_of_mem (projClosedConvex_mem hF_hat_conv.1 hF_hat_ne x)
    · exact (Metric.le_infDist hF_hat_ne).mpr fun y hy => projClosedConvex_min hF_hat_conv.1 hF_hat_ne x y hy
  have hinf_refl : ∀ x : D.Xhat, Metric.infDist (D.refl x) F_hat = Metric.infDist x F_hat := fun x => by
    rw [hinf_eq_dist, hinf_eq_dist, hπ_refl]
    have hfix : D.refl (π_F x) = π_F x := by
      rw [← hF_inv_eq x]; exact hrefl_fix_F (F_inv x)
    calc dist (D.refl x) (π_F x) = dist (D.refl x) (D.refl (π_F x)) := by rw [hfix]
      _ = dist x (π_F x) := D.refl_isom.dist_eq _ _
  have hD_refl : ∀ x : D.Xhat, D_signed (D.refl x) = -D_signed x := by
    intro x
    by_cases hxF : x ∈ F_hat
    · have h0 : Metric.infDist x F_hat = 0 := Metric.infDist_zero_of_mem hxF
      have h0' : Metric.infDist (D.refl x) F_hat = 0 := by rw [hinf_refl, h0]
      simp [D_signed, h0, h0']
    · by_cases hxpos : x ∈ Set.range D.inclPos
      · rcases hxpos with ⟨y, rfl⟩
        have hnotpos : D.refl (D.inclPos y) ∉ Set.range D.inclPos := by
          rw [D.refl_pos]
          rintro ⟨z, hz⟩
          have hseam := (D.seam z y).mp hz
          rcases hseam.2 with ⟨w, hw⟩
          exact hxF ⟨w, by dsimp [F_hat_map]; rw [hw, hseam.1]⟩
        simp only [D_signed, Set.mem_range_self, ↓reduceIte, hnotpos, hinf_refl]
      · have hxneg : x ∈ Set.range D.inclNeg :=
          (Set.eq_univ_iff_forall.mp D.cover x).resolve_left hxpos
        rcases hxneg with ⟨y, rfl⟩
        have hpos : D.refl (D.inclNeg y) ∈ Set.range D.inclPos := by
          rw [D.refl_neg]; exact ⟨y, rfl⟩
        simp only [D_signed, hxpos, hpos, ↓reduceIte, hinf_refl, neg_neg]
  have hD_lip : LipschitzWith 1 D_signed := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    by_cases hx : x ∈ Set.range D.inclPos <;> by_cases hy : y ∈ Set.range D.inclPos
    · simp only [D_signed, hx, hy, ↓reduceIte]
      simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt F_hat).dist_le_mul x y
    · have hy_neg : y ∈ Set.range D.inclNeg :=
        (Set.eq_univ_iff_forall.mp D.cover y).resolve_left hy
      rcases hx with ⟨a, rfl⟩; rcases hy_neg with ⟨b, rfl⟩
      simp only [D_signed, Set.mem_range_self, hy, ↓reduceIte, sub_neg_eq_add]
      rw [abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg), D.dist_across]
      refine le_ciInf fun u => ?_
      have h1 : Metric.infDist (D.inclPos a) F_hat ≤ dist a (F u) := by
        rw [← D.inclPos_isom.dist_eq a (F u)]
        exact Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
      have h2 : Metric.infDist (D.inclNeg b) F_hat ≤ dist (F u) b := by
        have hseam : D.inclPos (F u) = D.inclNeg (F u) := (D.seam (F u) (F u)).mpr ⟨rfl, ⟨u, rfl⟩⟩
        calc Metric.infDist (D.inclNeg b) F_hat ≤ dist (D.inclNeg b) (D.inclPos (F u)) :=
              Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
          _ = dist (D.inclNeg b) (D.inclNeg (F u)) := by rw [hseam]
          _ = dist b (F u) := D.inclNeg_isom.dist_eq _ _
          _ = dist (F u) b := dist_comm _ _
      linarith
    · have hx_neg : x ∈ Set.range D.inclNeg :=
        (Set.eq_univ_iff_forall.mp D.cover x).resolve_left hx
      rcases hx_neg with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
      simp only [D_signed, hx, Set.mem_range_self, ↓reduceIte]
      have hneg_add : -Metric.infDist (D.inclNeg a) F_hat - Metric.infDist (D.inclPos b) F_hat =
          -(Metric.infDist (D.inclPos b) F_hat + Metric.infDist (D.inclNeg a) F_hat) := by ring
      rw [hneg_add, abs_neg, abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg),
          dist_comm, D.dist_across]
      refine le_ciInf fun u => ?_
      have h1 : Metric.infDist (D.inclPos b) F_hat ≤ dist b (F u) := by
        rw [← D.inclPos_isom.dist_eq b (F u)]
        exact Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
      have h2 : Metric.infDist (D.inclNeg a) F_hat ≤ dist (F u) a := by
        have hseam : D.inclPos (F u) = D.inclNeg (F u) := (D.seam (F u) (F u)).mpr ⟨rfl, ⟨u, rfl⟩⟩
        calc Metric.infDist (D.inclNeg a) F_hat ≤ dist (D.inclNeg a) (D.inclPos (F u)) :=
              Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
          _ = dist (D.inclNeg a) (D.inclNeg (F u)) := by rw [hseam]
          _ = dist a (F u) := D.inclNeg_isom.dist_eq _ _
          _ = dist (F u) a := dist_comm _ _
      linarith
    · simp only [D_signed, hx, hy, ↓reduceIte]
      have : -Metric.infDist x F_hat - -Metric.infDist y F_hat =
          -(Metric.infDist x F_hat - Metric.infDist y F_hat) := by ring
      rw [this, abs_neg]
      simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt F_hat).dist_le_mul x y
  have honb_decomp : ∀ v : EuclideanSpace ℝ (Fin 2),
      v = (inner ℝ v e₀.1) • e₀.1 + (inner ℝ v e₁.1) • e₁.1 := by
    intro v
    have h0sq : (e₀.1 0) ^ 2 + (e₀.1 1) ^ 2 = 1 := by
      have := congrArg (· ^ 2) e₀.2
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
    have h1sq : (e₁.1 0) ^ 2 + (e₁.1 1) ^ 2 = 1 := by
      have := congrArg (· ^ 2) e₁.2
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
    have h01 : e₀.1 0 * e₁.1 0 + e₀.1 1 * e₁.1 1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at horth
      simpa [mul_comm] using horth
    have hdet_sq : (e₀.1 0 * e₁.1 1 - e₀.1 1 * e₁.1 0) ^ 2 = 1 := by
      have : (e₀.1 0 * e₁.1 1 - e₀.1 1 * e₁.1 0) ^ 2 + (e₀.1 0 * e₁.1 0 + e₀.1 1 * e₁.1 1) ^ 2 =
          ((e₀.1 0) ^ 2 + (e₀.1 1) ^ 2) * ((e₁.1 0) ^ 2 + (e₁.1 1) ^ 2) := by ring
      nlinarith
    rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdetm1
    · have hrel_sq : (e₁.1 0 + e₀.1 1) ^ 2 + (e₁.1 1 - e₀.1 0) ^ 2 = 0 := by nlinarith
      have hc0 : e₁.1 0 = -e₀.1 1 := by nlinarith [sq_nonneg (e₁.1 0 + e₀.1 1), sq_nonneg (e₁.1 1 - e₀.1 0)]
      have hc1 : e₁.1 1 = e₀.1 0 := by nlinarith [sq_nonneg (e₁.1 0 + e₀.1 1), sq_nonneg (e₁.1 1 - e₀.1 0)]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        rw [hc0, hc1]
        calc v.ofLp 0 = ((e₀.1 0) ^ 2 + (e₀.1 1) ^ 2) * v.ofLp 0 := by rw [h0sq, one_mul]
          _ = _ := by ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        rw [hc0, hc1]
        calc v.ofLp 1 = ((e₀.1 0) ^ 2 + (e₀.1 1) ^ 2) * v.ofLp 1 := by rw [h0sq, one_mul]
          _ = _ := by ring
    · have hrel_sq : (e₁.1 0 - e₀.1 1) ^ 2 + (e₁.1 1 + e₀.1 0) ^ 2 = 0 := by nlinarith
      have hc0 : e₁.1 0 = e₀.1 1 := by nlinarith [sq_nonneg (e₁.1 0 - e₀.1 1), sq_nonneg (e₁.1 1 + e₀.1 0)]
      have hc1 : e₁.1 1 = -e₀.1 0 := by nlinarith [sq_nonneg (e₁.1 0 - e₀.1 1), sq_nonneg (e₁.1 1 + e₀.1 0)]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        rw [hc0, hc1]
        calc v.ofLp 0 = ((e₀.1 0) ^ 2 + (e₀.1 1) ^ 2) * v.ofLp 0 := by rw [h0sq, one_mul]
          _ = _ := by ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        rw [hc0, hc1]
        calc v.ofLp 1 = ((e₀.1 0) ^ 2 + (e₀.1 1) ^ 2) * v.ofLp 1 := by rw [h0sq, one_mul]
          _ = _ := by ring
  let Φ : D.Xhat → EuclideanSpace ℝ (Fin 2) := fun x =>
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u_hat x, D_signed x]
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
    have hsq : dist (Φ x) (Φ y) ^ 2 ≤ (Real.sqrt 2 * dist x y) ^ 2 := by
      rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
      have h1 : dist ((Φ x) 0) ((Φ y) 0) ≤ dist x y := by simpa [Φ] using hu_lip.dist_le_mul x y
      have h2 : dist ((Φ x) 1) ((Φ y) 1) ≤ dist x y := by simpa [Φ] using hD_lip.dist_le_mul x y
      have h1sq : dist ((Φ x) 0) ((Φ y) 0) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      have h2sq : dist ((Φ x) 1) ((Φ y) 1) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
      linarith
    nlinarith [dist_nonneg (x := Φ x) (y := Φ y), mul_nonneg (Real.sqrt_nonneg 2) (dist_nonneg (x := x) (y := y))]
  · intro x
    exact ⟨by simp [Φ, u_hat, hF_inv_refl], by simp [Φ, hD_refl]⟩
  · intro x; constructor
    · intro hx0
      have h0 : u_hat x = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hx0
        simpa [Φ] using this
      have h1 : D_signed x = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hx0
        simpa [Φ] using this
      have hinf0 : Metric.infDist x F_hat = 0 := by
        dsimp only [D_signed] at h1; split_ifs at h1 <;> linarith
      have hx_eq : x = π_F x := by
        rw [hinf_eq_dist] at hinf0; exact dist_eq_zero.mp hinf0
      let t₀ : ℝ := inner ℝ (F_inv x - v₀) e₀.1
      refine ⟨t₀, ?_⟩
      have hdec := honb_decomp (F_inv x - v₀)
      rw [show inner ℝ (F_inv x - v₀) e₁.1 = 0 from h0, zero_smul, add_zero] at hdec
      have hFinv : F_inv x = v₀ + t₀ • e₀.1 := by
        change F_inv x = v₀ + (inner ℝ (F_inv x - v₀) e₀.1) • e₀.1
        rw [← hdec]; abel
      rw [hx_eq, ← hF_inv_eq x, hFinv]; rfl
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i
      · change u_hat (F_hat_map (v₀ + t • e₀.1)) = 0
        dsimp only [u_hat]
        rw [hF_inv_F, add_sub_cancel_left, inner_smul_left, horth, mul_zero]
      · change D_signed (F_hat_map (v₀ + t • e₀.1)) = 0
        have hinf0 : Metric.infDist (F_hat_map (v₀ + t • e₀.1)) F_hat = 0 :=
          Metric.infDist_zero_of_mem ⟨v₀ + t • e₀.1, rfl⟩
        simp [D_signed, hinf0]
  · intro y
    change 0 ≤ D_signed (D.inclPos y)
    simp only [D_signed, Set.mem_range_self, ↓reduceIte]
    exact Metric.infDist_nonneg
  · intro w
    have hinf0 : Metric.infDist (F_hat_map (v₀ + w)) F_hat = 0 :=
      Metric.infDist_zero_of_mem ⟨v₀ + w, rfl⟩
    refine ⟨?_, ?_⟩
    · change u_hat (F_hat_map (v₀ + w)) = inner ℝ w e₁.1
      dsimp only [u_hat]; rw [hF_inv_F, add_sub_cancel_left]
    · change D_signed (F_hat_map (v₀ + w)) = 0
      simp [D_signed, hinf0]
  · intro x
    let t : ℝ := inner ℝ (F_inv x - v₀) e₀.1
    refine ⟨t, ?_⟩
    have hd1 : dist x (π_F x) = |D_signed x| := by
      rw [← hinf_eq_dist]
      dsimp only [D_signed]
      split_ifs
      · exact (abs_of_nonneg Metric.infDist_nonneg).symm
      · rw [abs_neg]; exact (abs_of_nonneg Metric.infDist_nonneg).symm
    have hd2 : dist (π_F x) (D.inclPos (F (v₀ + t • e₀.1))) = |u_hat x| := by
      rw [← hF_inv_eq x]
      change dist (F_hat_map (F_inv x)) (F_hat_map (v₀ + t • e₀.1)) = |u_hat x|
      rw [hF_hat.dist_eq, dist_eq_norm]
      have hdiff : F_inv x - (v₀ + t • e₀.1) = (u_hat x) • e₁.1 := by
        have hdec := honb_decomp (F_inv x - v₀)
        calc F_inv x - (v₀ + t • e₀.1) = (F_inv x - v₀) - t • e₀.1 := by abel
          _ = (t • e₀.1 + (u_hat x) • e₁.1) - t • e₀.1 := by rw [← hdec]
          _ = (u_hat x) • e₁.1 := by abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, e₁.2, mul_one]
    have hnorm_sq : ‖Φ x‖ ^ 2 = u_hat x ^ 2 + D_signed x ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Φ, Real.norm_eq_abs]
    have hcs : |u_hat x| + |D_signed x| ≤ Real.sqrt 2 * ‖Φ x‖ := by
      have hsq : (|u_hat x| + |D_signed x|) ^ 2 ≤ (Real.sqrt 2 * ‖Φ x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq]
        nlinarith [sq_nonneg (|u_hat x| - |D_signed x|), sq_abs (u_hat x), sq_abs (D_signed x)]
      nlinarith [abs_nonneg (u_hat x), abs_nonneg (D_signed x),
        mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (Φ x))]
    linarith [dist_triangle x (π_F x) (D.inclPos (F (v₀ + t • e₀.1)))]
/-- Parametrization of a closed Euclidean sector inside a 2-flat `F` from `ℍ` by linearly scaling
the polar angle from `[0, π]` to `[θ₀, θ₁]`. -/
lemma exists_sectorParamMap {X : Type*} [MetricSpace X]
    (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F)
    (v_base : EuclideanSpace ℝ (Fin 2)) (w_pos w_perp : SphereVec 2)
    (horth : inner ℝ w_pos.1 w_perp.1 = 0) (θ₀ θ₁ : ℝ) :
    let Φ : HalfPlane → X := fun z =>
      let ϑ := θ₀ + (polarAngle z / Real.pi) * (θ₁ - θ₀)
      F (v_base + ‖z.1‖ • (Real.cos ϑ • w_pos.1 + Real.sin ϑ • w_perp.1))
    (∀ z : HalfPlane, Φ z ∈ Set.range F) ∧
    (∀ z : HalfPlane, dist (F v_base) (Φ z) = ‖z.1‖) ∧
    LipschitzWith (Real.toNNReal (max 1 (|θ₁ - θ₀| / Real.pi))) Φ ∧
    (∀ r : ℝ, 0 ≤ r →
      Φ ⟨EuclideanSpace.single 0 r, by simp [EuclideanSpace.single]⟩ =
        F (v_base + r • (Real.cos θ₀ • w_pos.1 + Real.sin θ₀ • w_perp.1))) ∧
    (∀ r : ℝ, 0 ≤ r →
      Φ ⟨EuclideanSpace.single 0 (-r), by simp [EuclideanSpace.single]⟩ =
        F (v_base + r • (Real.cos θ₁ • w_pos.1 + Real.sin θ₁ • w_perp.1))) := by
  intro Φ
  have hunit : ∀ ϑ : ℝ, ‖Real.cos ϑ • w_pos.1 + Real.sin ϑ • w_perp.1‖ = 1 := by
    intro ϑ
    have hsq : ‖Real.cos ϑ • w_pos.1 + Real.sin ϑ • w_perp.1‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          w_pos.2, w_perp.2, mul_one, mul_one, inner_smul_left, inner_smul_right, horth]
      simp only [mul_zero, add_zero, sq_abs]
      exact Real.cos_sq_add_sin_sq ϑ
    nlinarith [norm_nonneg (Real.cos ϑ • w_pos.1 + Real.sin ϑ • w_perp.1)]
  refine ⟨fun z => ⟨_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only [Φ]
    rw [hF.dist_eq, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), hunit, mul_one]
  · let lam : ℝ := max 1 (|θ₁ - θ₀| / Real.pi)
    have hlam_ge1 : 1 ≤ lam := le_max_left _ _
    have hlam_nn : 0 ≤ lam := by linarith
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [Real.coe_toNNReal lam hlam_nn]
    let ϑ₁ := θ₀ + (polarAngle z₁ / Real.pi) * (θ₁ - θ₀)
    let ϑ₂ := θ₀ + (polarAngle z₂ / Real.pi) * (θ₁ - θ₀)
    let u₁ := Real.cos ϑ₁ • w_pos.1 + Real.sin ϑ₁ • w_perp.1
    let u₂ := Real.cos ϑ₂ • w_pos.1 + Real.sin ϑ₂ • w_perp.1
    have hinner : inner ℝ u₁ u₂ = Real.cos (ϑ₁ - ϑ₂) := by
      dsimp only [u₁, u₂]
      have horth' : inner ℝ w_perp.1 w_pos.1 = 0 := by rw [real_inner_comm]; exact horth
      rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, w_pos.2, w_perp.2,
          horth, horth', Real.cos_sub]
      simp only [conj_trivial]
      ring
    have hdist_sq : dist (Φ z₁) (Φ z₂) ^ 2 =
        (‖z₂.1‖ - ‖z₁.1‖) ^ 2 + 4 * ‖z₁.1‖ * ‖z₂.1‖ * Real.sin (|ϑ₁ - ϑ₂| / 2) ^ 2 := by
      dsimp only [Φ]
      rw [hF.dist_eq, dist_eq_norm]
      have hsub : (v_base + ‖z₁.1‖ • u₁) - (v_base + ‖z₂.1‖ • u₂) = ‖z₁.1‖ • u₁ - ‖z₂.1‖ • u₂ := by abel
      rw [hsub, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), hunit, hunit,
          mul_one, mul_one, inner_smul_left, inner_smul_right, hinner, conj_trivial]
      have hhalf : 2 * Real.sin (|ϑ₁ - ϑ₂| / 2) ^ 2 = 1 - Real.cos (ϑ₁ - ϑ₂) := by
        have hcos_abs : Real.cos |ϑ₁ - ϑ₂| = Real.cos (ϑ₁ - ϑ₂) := Real.cos_abs _
        rw [← hcos_abs]
        have hdouble := Real.cos_two_mul (|ϑ₁ - ϑ₂| / 2)
        have h2m : 2 * (|ϑ₁ - ϑ₂| / 2) = |ϑ₁ - ϑ₂| := by ring
        rw [h2m] at hdouble
        have hsq := Real.cos_sq_add_sin_sq (|ϑ₁ - ϑ₂| / 2)
        nlinarith
      nlinarith
    have hsin_le : |Real.sin (|ϑ₁ - ϑ₂| / 2)| ≤ lam * Real.sin (|polarAngle z₁ - polarAngle z₂| / 2) := by
      have hdiff_ϑ : |ϑ₁ - ϑ₂| ≤ lam * |polarAngle z₁ - polarAngle z₂| := by
        have heq : ϑ₁ - ϑ₂ = ((θ₁ - θ₀) / Real.pi) * (polarAngle z₁ - polarAngle z₂) := by
          dsimp only [ϑ₁, ϑ₂]; ring
        rw [heq, abs_mul, abs_div, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (abs_nonneg _)
      have hφ₁ := polarAngle_mem_Icc z₁
      have hφ₂ := polarAngle_mem_Icc z₂
      have hφ_le : |polarAngle z₁ - polarAngle z₂| / 2 ≤ Real.pi / 2 := by
        have : |polarAngle z₁ - polarAngle z₂| ≤ Real.pi :=
          abs_le.mpr ⟨by linarith [hφ₁.1, hφ₂.2], by linarith [hφ₁.2, hφ₂.1]⟩
        linarith
      have habs_sin : |Real.sin (|ϑ₁ - ϑ₂| / 2)| ≤ Real.sin (min (Real.pi / 2) (|ϑ₁ - ϑ₂| / 2)) := by
        by_cases hle : |ϑ₁ - ϑ₂| / 2 ≤ Real.pi / 2
        · rw [min_eq_right hle, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))]
        · push Not at hle
          rw [min_eq_left hle.le, Real.sin_pi_div_two]
          exact Real.abs_sin_le_one _
      exact habs_sin.trans (sin_le_mul_sin_of_ge_one hlam_ge1 (by positivity) hφ_le
        (le_min (half_pos Real.pi_pos).le (by positivity)) (min_le_left _ _)
        ((min_le_right _ _).trans (by linarith)))
    have hsin_sq : Real.sin (|ϑ₁ - ϑ₂| / 2) ^ 2 ≤
        (lam * Real.sin (|polarAngle z₁ - polarAngle z₂| / 2)) ^ 2 := by
      rw [← sq_abs (Real.sin (|ϑ₁ - ϑ₂| / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have hpol := halfPlane_dist_sq_polar z₁ z₂
    have hsq_final : dist (Φ z₁) (Φ z₂) ^ 2 ≤ (lam * dist z₁ z₂) ^ 2 := by
      rw [hdist_sq, mul_pow, hpol]
      have h1 : (‖z₂.1‖ - ‖z₁.1‖) ^ 2 ≤ lam ^ 2 * (‖z₂.1‖ - ‖z₁.1‖) ^ 2 := by
        have : 1 ≤ lam ^ 2 := by nlinarith
        nlinarith [sq_nonneg (‖z₂.1‖ - ‖z₁.1‖)]
      have h2 : 4 * ‖z₁.1‖ * ‖z₂.1‖ * Real.sin (|ϑ₁ - ϑ₂| / 2) ^ 2 ≤
          lam ^ 2 * (4 * ‖z₁.1‖ * ‖z₂.1‖ * Real.sin (|polarAngle z₁ - polarAngle z₂| / 2) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsin_sq (show 0 ≤ 4 * ‖z₁.1‖ * ‖z₂.1‖ by positivity)
        nlinarith
      linarith
    nlinarith [dist_nonneg (x := Φ z₁) (y := Φ z₂), mul_nonneg hlam_nn (dist_nonneg (x := z₁) (y := z₂))]
  · intro r hr
    by_cases hr0 : r = 0
    · subst hr0; dsimp only [Φ]
      have hn0 : ‖EuclideanSpace.single (0 : Fin 2) (0 : ℝ)‖ = 0 := by simp [EuclideanSpace.single]
      rw [hn0]; simp
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hz_eq : (⟨EuclideanSpace.single 0 r, by simp [EuclideanSpace.single]⟩ : HalfPlane) =
          ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos 0, r * Real.sin 0], by simp⟩ := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      obtain ⟨hn, hpa⟩ := polarAngle_polar_eq r hr_pos 0 le_rfl Real.pi_pos.le
      rw [hz_eq]
      dsimp only [Φ]
      rw [hn, hpa]; simp
  · intro r hr
    by_cases hr0 : r = 0
    · subst hr0; dsimp only [Φ]
      have hn0 : ‖EuclideanSpace.single (0 : Fin 2) (-(0 : ℝ))‖ = 0 := by simp [EuclideanSpace.single]
      rw [hn0]; simp
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hz_eq : (⟨EuclideanSpace.single 0 (-r), by simp [EuclideanSpace.single]⟩ : HalfPlane) =
          ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos Real.pi, r * Real.sin Real.pi], by simp⟩ := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      obtain ⟨hn, hpa⟩ := polarAngle_polar_eq r hr_pos Real.pi Real.pi_pos.le le_rfl
      rw [hz_eq]
      dsimp only [Φ]
      rw [hn, hpa, div_self Real.pi_pos.ne', one_mul, add_sub_cancel]
/-- Elementary extraction of a strictly monotone subsequence from an unbounded predicate on `ℕ`. -/
lemma exists_strictMono_of_frequently {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ n ≥ N, P n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, P (ψ k) := by
  classical
  let step : ℕ → ℕ := fun m => Classical.choose (h m)
  have hstep_ge : ∀ m, m ≤ step m := fun m => (Classical.choose_spec (h m)).1
  have hstep_P : ∀ m, P (step m) := fun m => (Classical.choose_spec (h m)).2
  let ψ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step (prev + 1))
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hstep_ge (ψ k + 1))
  · cases k with
    | zero => exact hstep_P 0
    | succ k => exact hstep_P (ψ k + 1)
/-- Uniqueness of the visual-boundary limit ray in a CAT(0) space. -/
lemma tendstoRay_unique' {X : Type*} [MetricSpace X] (hcat : IsCAT0 X) {o : X} {x : ℕ → X}
    {w₁ w₂ : GeodesicRay o} (h₁ : TendstoRay o x w₁) (h₂ : TendstoRay o x w₂) : w₁ = w₂ := by
  have hp₁ := ((tendstoRay_iff_rayProj hcat).mp h₁).2
  have hp₂ := ((tendstoRay_iff_rayProj hcat).mp h₂).2
  cases w₁; cases w₂; congr 1; ext r
  exact tendsto_nhds_unique (hp₁ r) (hp₂ r)
/-- General sublinear tracking criterion for `TendstoRay o x ξ` with arbitrary `t_k → ∞`. -/
lemma tendstoRay_of_sublinear_dist {X : Type*} [MetricSpace X] (hcat : IsCAT0 X) {o : X}
    {x : ℕ → X} {ξ : GeodesicRay o} (t : ℕ → NNReal)
    (ht_top : Tendsto (fun k => (t k : ℝ)) atTop atTop)
    (htrack : Tendsto (fun k => dist (x k) (ξ (t k)) / (t k : ℝ)) atTop (nhds 0)) :
    TendstoRay o x ξ := by
  rw [tendstoRay_iff_rayProj hcat]
  have hdist_top : Tendsto (fun k => dist o (x k)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hev1 := ht_top.eventually_ge_atTop (max (2 * B) 2)
    have hev2 := Metric.tendsto_nhds.mp htrack (1 / 2) (by norm_num)
    filter_upwards [hev1, hev2] with k hk1 hk2
    have ht_pos : 0 < (t k : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hk1)
    have hrat : dist (x k) (ξ (t k)) / (t k : ℝ) < 1 / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg ht_pos.le)] at hk2
      exact hk2
    have hclose : dist (x k) (ξ (t k)) < (t k : ℝ) / 2 := by
      have := (div_lt_iff₀ ht_pos).mp hrat; linarith
    have hξt : dist o (ξ (t k)) = (t k : ℝ) := by rw [dist_comm]; exact ray_dist_base ξ (t k)
    have htri := dist_triangle o (x k) (ξ (t k))
    have hB : 2 * B ≤ (t k : ℝ) := (le_max_left _ _).trans hk1
    linarith
  refine ⟨hdist_top, fun r => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hr0 : (r : ℝ) = 0
  · have hr : r = 0 := NNReal.eq hr0
    subst hr
    refine Eventually.of_forall fun k => ?_
    have h1 : rayProj hcat o (x k) 0 = o := by
      unfold rayProj; simp [(geoSeg_spec hcat o (x k)).1]
    rw [h1, ξ.map_zero', dist_self]; exact hε
  · have hr_pos : 0 < (r : ℝ) := lt_of_le_of_ne r.coe_nonneg (Ne.symm hr0)
    have hev1 := ht_top.eventually_ge_atTop (max (2 * (r : ℝ)) 1)
    have hev2 := hdist_top.eventually_ge_atTop (max (r : ℝ) 1)
    have hev3 := Metric.tendsto_nhds.mp htrack (ε / (3 * (r : ℝ))) (by positivity)
    filter_upwards [hev1, hev2, hev3] with k hk1 hk2 hk3
    have ht_pos : 0 < (t k : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hk1)
    have hd_pos : 0 < dist o (x k) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hk2)
    have hr_le_t : (r : ℝ) ≤ (t k : ℝ) := by linarith [(le_max_left _ _).trans hk1]
    have hr_le_d : (r : ℝ) ≤ dist o (x k) := (le_max_left _ _).trans hk2
    have hrat_lt : dist (x k) (ξ (t k)) / (t k : ℝ) < ε / (3 * (r : ℝ)) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg ht_pos.le)] at hk3
      exact hk3
    let seg_ξ : ℝ → X := fun s => ξ (Real.toNNReal (s * (t k : ℝ)))
    have hseg_ξ : IsGeodesicSegment o (ξ (t k)) seg_ξ := by
      refine ⟨by simp [seg_ξ, ξ.map_zero'],
        by dsimp only [seg_ξ]; rw [one_mul]; congr 1; exact NNReal.eq (Real.coe_toNNReal _ ht_pos.le),
        fun s₁ hs₁ s₂ hs₂ => ?_⟩
      dsimp only [seg_ξ]
      rw [ξ.dist_eq, dist_comm o, ray_dist_base ξ (t k),
          Real.coe_toNNReal _ (mul_nonneg hs₁.1 ht_pos.le),
          Real.coe_toNNReal _ (mul_nonneg hs₂.1 ht_pos.le)]
      have : s₁ * (t k : ℝ) - s₂ * (t k : ℝ) = (s₁ - s₂) * (t k : ℝ) := by ring
      rw [this, abs_mul, abs_of_pos ht_pos]
    have hu_mem : (r : ℝ) / (t k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr_pos.le ht_pos.le, (div_le_one ht_pos).mpr hr_le_t⟩
    have hv_mem : (r : ℝ) / dist o (x k) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr_pos.le hd_pos.le, (div_le_one hd_pos).mpr hr_le_d⟩
    have hconv := cat0_dist_le_mul hcat (geoSeg_spec hcat o (x k)) hseg_ξ hu_mem
    have hseg_r : seg_ξ ((r : ℝ) / (t k : ℝ)) = ξ r := by
      dsimp only [seg_ξ]; rw [div_mul_cancel₀ _ ht_pos.ne']
      congr 1; exact NNReal.eq (Real.coe_toNNReal _ hr_pos.le)
    rw [hseg_r] at hconv
    have hproj_eq : rayProj hcat o (x k) r = geoSeg hcat o (x k) ((r : ℝ) / dist o (x k)) := by
      unfold rayProj
      simp only [min_eq_right ((div_le_one hd_pos).mpr hr_le_d)]
    have hstep : dist (rayProj hcat o (x k) r) (geoSeg hcat o (x k) ((r : ℝ) / (t k : ℝ))) =
        (r : ℝ) * |1 - dist o (x k) / (t k : ℝ)| := by
      rw [hproj_eq, (geoSeg_spec hcat o (x k)).2.2 _ hv_mem _ hu_mem]
      have hsub : (r : ℝ) / dist o (x k) - (r : ℝ) / (t k : ℝ) =
          ((r : ℝ) / dist o (x k)) * (1 - dist o (x k) / (t k : ℝ)) := by
        field_simp [hd_pos.ne', ht_pos.ne']
      rw [hsub, abs_mul, abs_of_pos (div_pos hr_pos hd_pos), mul_assoc, mul_comm |1 - _| _,
          ← mul_assoc, div_mul_cancel₀ _ hd_pos.ne']
    have hdiff_d : |1 - dist o (x k) / (t k : ℝ)| ≤ dist (x k) (ξ (t k)) / (t k : ℝ) := by
      have hξt : dist o (ξ (t k)) = (t k : ℝ) := by rw [dist_comm]; exact ray_dist_base ξ (t k)
      have h1 : |(t k : ℝ) - dist o (x k)| ≤ dist (x k) (ξ (t k)) := by
        rw [abs_le]
        have ht1 := dist_triangle o (x k) (ξ (t k))
        have ht2 := dist_triangle o (ξ (t k)) (x k)
        rw [dist_comm (ξ (t k)) (x k)] at ht2
        constructor <;> linarith
      have heq : 1 - dist o (x k) / (t k : ℝ) = ((t k : ℝ) - dist o (x k)) / (t k : ℝ) := by
        field_simp [ht_pos.ne']
      rw [heq, abs_div, abs_of_pos ht_pos]
      exact div_le_div_of_nonneg_right h1 ht_pos.le
    have htri := dist_triangle (rayProj hcat o (x k) r) (geoSeg hcat o (x k) ((r : ℝ) / (t k : ℝ))) (ξ r)
    have hmul_lt : 2 * (r : ℝ) * (dist (x k) (ξ (t k)) / (t k : ℝ)) < ε := by
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (r : ℝ))).mp hrat_lt
      nlinarith
    have hbound1 : dist (rayProj hcat o (x k) r) (geoSeg hcat o (x k) ((r : ℝ) / (t k : ℝ))) ≤
        (r : ℝ) * (dist (x k) (ξ (t k)) / (t k : ℝ)) := by
      rw [hstep]; exact mul_le_mul_of_nonneg_left hdiff_d hr_pos.le
    have hbound2 : dist (geoSeg hcat o (x k) ((r : ℝ) / (t k : ℝ))) (ξ r) ≤
        (r : ℝ) * (dist (x k) (ξ (t k)) / (t k : ℝ)) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using hconv
    linarith
/-- Step 1 of `prop:rt_half_plane` (with basepoint `o = F v₀ ∈ Set.range F`): the support of the
area-minimizing `2`-cycle `S` in the Reshetnyak double `X̂` intersects the line
`g₀(t) = F (v₀ + t • e₀)` inside the seam flat `F`. -/
lemma rt_half_plane_step1 {X : Type} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (inp : RankTwoPublishedInputs)
    (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F) (D : FlatDoubleData F)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (e₀ e₁ : SphereVec 2) (horth : inner ℝ e₀.1 e₁.1 = 0)
    (g_pos g_neg : GeodesicRay (F v₀))
    (hg_pos : ∃ C : ℝ, ∀ t : NNReal, dist (F (v₀ + (t : ℝ) • e₀.1)) (g_pos t) ≤ C)
    (hg_neg : ∃ C : ℝ, ∀ t : NNReal, dist (F (v₀ - (t : ℝ) • e₀.1)) (g_neg t) ≤ C)
    (L : ℝ) (hL0 : 0 < L) (hL2pi : L ≤ 2 * Real.pi)
    (α : ℝ → GeodesicRay (F v₀)) (_hα : IsTitsLocalGeodesic L α)
    (w₀ w₁ : SphereVec 2)
    (hw₀ : ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • w₀.1)) (α 0 t) ≤ C)
    (hw₁ : ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • w₁.1)) (α L t) ≤ C)
    (hw₀_pos : 0 < inner ℝ w₀.1 e₁.1) (hw₁_neg : inner ℝ w₁.1 e₁.1 < 0)
    (hα_disj : ∀ t ∈ Set.Icc (0 : ℝ) L, α t ≠ g_pos ∧ α t ≠ g_neg)
    (Ψ_of : X → HalfPlane → X) (hΨ : ∀ p ∈ Set.range F, IsCanonicalGeodCone p L α (Ψ_of p))
    (S : MetricFunctional D.Xhat 2) :
    letI := D.instMetric
    letI := D.instProper
    letI : MeasurableSpace D.Xhat := borel D.Xhat
    haveI : BorelSpace D.Xhat := ⟨rfl⟩
    let Q_of : X → MetricFunctional D.Xhat 2 := fun p =>
      currentSub (currentPushforward D.inclPos (halfPlaneCurrent (Ψ_of p)))
        (currentPushforward D.refl (currentPushforward D.inclPos (halfPlaneCurrent (Ψ_of p))))
    IsAreaMinimizingLocal2Cycle S →
    AsympFillingZero (D.inclPos (F v₀)) (currentSub S (Q_of (F v₀))) →
    (∀ (x : ℕ → D.Xhat) (w : GeodesicRay (D.inclPos (F v₀))),
      (∀ n, x n ∈ currentSupport S) →
      TendstoRay (D.inclPos (F v₀)) x w →
      ∃ t ∈ Set.Icc (0 : ℝ) L,
        (∃ C : ℝ, ∀ s : NNReal, dist (D.inclPos (α t s)) (w s) ≤ C) ∨
        (∃ C : ℝ, ∀ s : NNReal, dist (D.inclNeg (α t s)) (w s) ≤ C)) →
    ∃ t : ℝ, D.inclPos (F (v₀ + t • e₀.1)) ∈ currentSupport S := by
  let _ := D.instMetric
  let _ := D.instProper
  let _ : MeasurableSpace D.Xhat := borel D.Xhat
  have _ : BorelSpace D.Xhat := ⟨rfl⟩
  intro Q_of hS_min hfill0 hS_lim
  let o_F : X := F v₀
  let Ψ : HalfPlane → X := Ψ_of o_F
  have hΨ_oF : IsCanonicalGeodCone o_F L α Ψ := hΨ o_F ⟨v₀, rfl⟩
  let Q : MetricFunctional D.Xhat 2 := Q_of o_F
  obtain ⟨Φ, hΦ_lip, hΦ_refl, hΦ_zero, hΦ_nonneg, hΦ_F, hΦ_dist⟩ :=
    exists_signedFlatDoubleMap F hF D v₀ e₀ e₁ horth
  have hΨ_bdy_pos : ∀ t : ℝ, 0 ≤ t →
      Ψ ⟨EuclideanSpace.single 0 t, by simp [EuclideanSpace.single]⟩ = F (v₀ + t • w₀.1) := by
    intro t ht
    let ρ₁ : GeodesicRay o_F :=
      { toFun := fun r => Ψ ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r : ℝ) * Real.cos 0, (r : ℝ) * Real.sin 0],
          by simp⟩
        map_zero' := by
          have := hΨ_oF.1 ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos 0, (0 : ℝ) * Real.sin 0], by simp⟩
          have hn0 : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos 0, (0 : ℝ) * Real.sin 0]‖ = 0 := by
            rw [norm_eq_zero]; ext i; fin_cases i <;> simp
          rw [hn0, dist_eq_zero] at this; exact this.symm
        dist_eq := fun r₁ r₂ => hΨ_oF.2.2.1 0 le_rfl Real.pi_pos.le r₁ r₂ }
    let ρ₂ : GeodesicRay o_F :=
      { toFun := fun r => F (v₀ + (r : ℝ) • w₀.1)
        map_zero' := by simp [o_F]
        dist_eq := fun r₁ r₂ => by
          rw [hF.dist_eq, dist_eq_norm]
          have : (v₀ + (r₁ : ℝ) • w₀.1) - (v₀ + (r₂ : ℝ) • w₀.1) = ((r₁ : ℝ) - (r₂ : ℝ)) • w₀.1 := by module
          rw [this, norm_smul, Real.norm_eq_abs, w₀.2, mul_one] }
    have hbdd : ∃ C : ℝ, ∀ r : NNReal, dist (ρ₁ r) (ρ₂ r) ≤ C := by
      obtain ⟨C₁, hC₁⟩ := hΨ_oF.2.2.2 0 le_rfl Real.pi_pos.le
      obtain ⟨C₂, hC₂⟩ := hw₀
      refine ⟨C₁ + C₂ + ‖v₀‖, fun r => ?_⟩
      have h1 : dist (ρ₁ r) (α 0 r) ≤ C₁ := by simpa [ρ₁] using hC₁ r
      have h2 : dist (α 0 r) (F ((r : ℝ) • w₀.1)) ≤ C₂ := by rw [dist_comm]; exact hC₂ r
      have h3 : dist (F ((r : ℝ) • w₀.1)) (ρ₂ r) = ‖v₀‖ := by
        dsimp only [ρ₂]; rw [hF.dist_eq, dist_eq_norm]
        have : (r : ℝ) • w₀.1 - (v₀ + (r : ℝ) • w₀.1) = -v₀ := by abel
        rw [this, norm_neg]
      linarith [dist_triangle (ρ₁ r) (α 0 r) (ρ₂ r), dist_triangle (α 0 r) (F ((r : ℝ) • w₀.1)) (ρ₂ r)]
    have heq : ρ₁ = ρ₂ := ray_eq_of_bdd_dist hcat hbdd
    have hpt := congrArg (fun ρ : GeodesicRay o_F => ρ ⟨t, ht⟩) heq
    have hz_eq : (⟨EuclideanSpace.single 0 t, by simp [EuclideanSpace.single]⟩ : HalfPlane) =
        ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t * Real.cos 0, t * Real.sin 0], by simp⟩ := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hz_eq]; exact hpt
  have hΨ_bdy_neg : ∀ t : ℝ, 0 ≤ t →
      Ψ ⟨EuclideanSpace.single 0 (-t), by simp [EuclideanSpace.single]⟩ = F (v₀ + t • w₁.1) := by
    intro t ht
    let ρ₁ : GeodesicRay o_F :=
      { toFun := fun r => Ψ ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r : ℝ) * Real.cos Real.pi, (r : ℝ) * Real.sin Real.pi],
          by simp⟩
        map_zero' := by
          have := hΨ_oF.1 ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos Real.pi, (0 : ℝ) * Real.sin Real.pi], by simp⟩
          have hn0 : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos Real.pi, (0 : ℝ) * Real.sin Real.pi]‖ = 0 := by
            rw [norm_eq_zero]; ext i; fin_cases i <;> simp
          rw [hn0, dist_eq_zero] at this; exact this.symm
        dist_eq := fun r₁ r₂ => hΨ_oF.2.2.1 Real.pi Real.pi_pos.le le_rfl r₁ r₂ }
    let ρ₂ : GeodesicRay o_F :=
      { toFun := fun r => F (v₀ + (r : ℝ) • w₁.1)
        map_zero' := by simp [o_F]
        dist_eq := fun r₁ r₂ => by
          rw [hF.dist_eq, dist_eq_norm]
          have : (v₀ + (r₁ : ℝ) • w₁.1) - (v₀ + (r₂ : ℝ) • w₁.1) = ((r₁ : ℝ) - (r₂ : ℝ)) • w₁.1 := by module
          rw [this, norm_smul, Real.norm_eq_abs, w₁.2, mul_one] }
    have hbdd : ∃ C : ℝ, ∀ r : NNReal, dist (ρ₁ r) (ρ₂ r) ≤ C := by
      obtain ⟨C₁, hC₁⟩ := hΨ_oF.2.2.2 Real.pi Real.pi_pos.le le_rfl
      obtain ⟨C₂, hC₂⟩ := hw₁
      refine ⟨C₁ + C₂ + ‖v₀‖, fun r => ?_⟩
      have h1 : dist (ρ₁ r) (α L r) ≤ C₁ := by
        have := hC₁ r; rwa [div_mul_cancel₀ L Real.pi_pos.ne'] at this
      have h2 : dist (α L r) (F ((r : ℝ) • w₁.1)) ≤ C₂ := by rw [dist_comm]; exact hC₂ r
      have h3 : dist (F ((r : ℝ) • w₁.1)) (ρ₂ r) = ‖v₀‖ := by
        dsimp only [ρ₂]; rw [hF.dist_eq, dist_eq_norm]
        have : (r : ℝ) • w₁.1 - (v₀ + (r : ℝ) • w₁.1) = -v₀ := by abel
        rw [this, norm_neg]
      linarith [dist_triangle (ρ₁ r) (α L r) (ρ₂ r), dist_triangle (α L r) (F ((r : ℝ) • w₁.1)) (ρ₂ r)]
    have heq : ρ₁ = ρ₂ := ray_eq_of_bdd_dist hcat hbdd
    have hpt := congrArg (fun ρ : GeodesicRay o_F => ρ ⟨t, ht⟩) heq
    have hz_eq : (⟨EuclideanSpace.single 0 (-t), by simp [EuclideanSpace.single]⟩ : HalfPlane) =
        ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t * Real.cos Real.pi, t * Real.sin Real.pi], by simp⟩ := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hz_eq]; exact hpt
  have hnot_lim_alpha : ∀ (x : ℕ → D.Xhat) (w : GeodesicRay (D.inclPos o_F)),
      Tendsto (fun n => dist (D.inclPos o_F) (x n)) atTop atTop →
      Tendsto (fun n => ‖Φ (x n)‖ / dist (D.inclPos o_F) (x n)) atTop (nhds 0) →
      TendstoRay (D.inclPos o_F) x w →
      ∀ t ∈ Set.Icc (0 : ℝ) L,
        ¬ (∃ C : ℝ, ∀ s : NNReal, dist (D.inclPos (α t s)) (w s) ≤ C) ∧
        ¬ (∃ C : ℝ, ∀ s : NNReal, dist (D.inclNeg (α t s)) (w s) ≤ C) := by
    intro x w hdist_top hratio_0 hw_lim t ht
    choose s_n hs_n using fun n => hΦ_dist (x n)
    have hsublin : Tendsto (fun n => dist (x n) (D.inclPos (F (v₀ + s_n n • e₀.1))) /
        dist (D.inclPos o_F) (x n)) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n => Real.sqrt 2 * (‖Φ (x n)‖ / dist (D.inclPos o_F) (x n)))
        ?_ (by simpa using hratio_0.const_mul (Real.sqrt 2))
      filter_upwards [hdist_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg dist_nonneg hn.le)]
      calc dist (x n) (D.inclPos (F (v₀ + s_n n • e₀.1))) / dist (D.inclPos o_F) (x n)
          ≤ (Real.sqrt 2 * ‖Φ (x n)‖) / dist (D.inclPos o_F) (x n) :=
            div_le_div_of_nonneg_right (hs_n n) hn.le
        _ = Real.sqrt 2 * (‖Φ (x n)‖ / dist (D.inclPos o_F) (x n)) := by ring
    have hsign : (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, 0 ≤ s_n (ψ k)) ∨
        (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, s_n (ψ k) ≤ 0) := by
      by_cases hfreq : ∀ N : ℕ, ∃ n ≥ N, 0 ≤ s_n n
      · left; exact exists_strictMono_of_frequently hfreq
      · right
        push Not at hfreq
        rcases hfreq with ⟨N, hN⟩
        refine ⟨fun k => N + k, strictMono_nat_of_lt_succ fun k => by omega,
          fun k => (hN (N + k) (Nat.le_add_right N k)).le⟩
    let ρ_pos : GeodesicRay (D.inclPos o_F) :=
      { toFun := fun r => D.inclPos (g_pos r)
        map_zero' := by rw [g_pos.map_zero']
        dist_eq := fun r₁ r₂ => by rw [D.inclPos_isom.dist_eq, g_pos.dist_eq] }
    let ρ_neg : GeodesicRay (D.inclPos o_F) :=
      { toFun := fun r => D.inclPos (g_neg r)
        map_zero' := by rw [g_neg.map_zero']
        dist_eq := fun r₁ r₂ => by rw [D.inclPos_isom.dist_eq, g_neg.dist_eq] }
    have hw_eq_pos_or_neg : w = ρ_pos ∨ w = ρ_neg := by
      rcases hsign with ⟨ψ, hψ_mono, hψ_nn⟩ | ⟨ψ, hψ_mono, hψ_np⟩
      · left
        have hlim_ψ : TendstoRay (D.inclPos o_F) (fun k => x (ψ k)) w :=
          (tendstoRay_iff_rayProj D.cat0).mpr
            ⟨((tendstoRay_iff_rayProj D.cat0).mp hw_lim).1.comp hψ_mono.tendsto_atTop,
             fun r => (((tendstoRay_iff_rayProj D.cat0).mp hw_lim).2 r).comp hψ_mono.tendsto_atTop⟩
        have htrack : TendstoRay (D.inclPos o_F) (fun k => x (ψ k)) ρ_pos := by
          obtain ⟨C_gp, hC_gp⟩ := hg_pos
          refine tendstoRay_of_sublinear_dist D.cat0 (fun k => ⟨s_n (ψ k), hψ_nn k⟩) ?_ ?_
          · rw [Filter.tendsto_atTop]
            intro B
            have hev1 := (hdist_top.comp hψ_mono.tendsto_atTop).eventually_ge_atTop (max (2 * B) 2)
            have hev2 := Metric.tendsto_nhds.mp (hsublin.comp hψ_mono.tendsto_atTop) (1 / 2) (by norm_num)
            filter_upwards [hev1, hev2] with k hk1 hk2
            dsimp only [Function.comp_apply] at hk1 hk2
            have hd_pos : 0 < dist (D.inclPos o_F) (x (ψ k)) := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hk1)
            have hrat : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) /
                dist (D.inclPos o_F) (x (ψ k)) < 1 / 2 := by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hd_pos.le)] at hk2
              exact hk2
            have hclose : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) <
                dist (D.inclPos o_F) (x (ψ k)) / 2 := by
              have := (div_lt_iff₀ hd_pos).mp hrat; linarith
            have hs_eq : dist (D.inclPos o_F) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) = s_n (ψ k) := by
              rw [D.inclPos_isom.dist_eq, hF.dist_eq, dist_eq_norm, sub_add_cancel_left, norm_neg,
                  norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn k), e₀.2, mul_one]
            have htri := dist_triangle (D.inclPos o_F) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (x (ψ k))
            rw [dist_comm (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (x (ψ k))] at htri
            have hkB : 2 * B ≤ dist (D.inclPos o_F) (x (ψ k)) := (le_max_left _ _).trans hk1
            change B ≤ s_n (ψ k)
            linarith
          · rw [Metric.tendsto_nhds]
            intro ε hε
            have hsub_ev := Metric.tendsto_nhds.mp (hsublin.comp hψ_mono.tendsto_atTop)
              (min (1 / 2) (ε / 4)) (lt_min (by norm_num) (by positivity))
            have htop_ev := (hdist_top.comp hψ_mono.tendsto_atTop).eventually_ge_atTop
              (max 2 (4 * (max C_gp 0 + 1) / ε))
            filter_upwards [hsub_ev, htop_ev] with k hk_sub hk_top
            dsimp only [Function.comp_apply] at hk_sub hk_top
            have hd_pos : 0 < dist (D.inclPos o_F) (x (ψ k)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hk_top)
            have hrat : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) /
                dist (D.inclPos o_F) (x (ψ k)) < min (1 / 2) (ε / 4) := by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hd_pos.le)] at hk_sub
              exact hk_sub
            have hrat1 : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) <
                dist (D.inclPos o_F) (x (ψ k)) / 2 := by
              have := (div_lt_iff₀ hd_pos).mp (hrat.trans_le (min_le_left _ _)); linarith
            have hs_eq : dist (D.inclPos o_F) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) = s_n (ψ k) := by
              rw [D.inclPos_isom.dist_eq, hF.dist_eq, dist_eq_norm, sub_add_cancel_left, norm_neg,
                  norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn k), e₀.2, mul_one]
            have htri_s := dist_triangle (D.inclPos o_F) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (x (ψ k))
            rw [dist_comm (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (x (ψ k))] at htri_s
            have hs_ge : dist (D.inclPos o_F) (x (ψ k)) / 2 < s_n (ψ k) := by linarith
            have hs_pos : 0 < s_n (ψ k) := by linarith
            let sn_nn : NNReal := ⟨s_n (ψ k), hψ_nn k⟩
            have htri_r := dist_triangle (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (ρ_pos sn_nn)
            have hC_le : dist (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (ρ_pos sn_nn) ≤ max C_gp 0 := by
              change dist (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (D.inclPos (g_pos sn_nn)) ≤ _
              rw [D.inclPos_isom.dist_eq]
              exact (hC_gp sn_nn).trans (le_max_left _ _)
            change dist (dist (x (ψ k)) (ρ_pos sn_nn) / s_n (ψ k)) 0 < ε
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hs_pos.le)]
            have hterm1 : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) / s_n (ψ k) < ε / 2 := by
              have h1 := (div_lt_iff₀ hd_pos).mp (hrat.trans_le (min_le_right _ _))
              rw [div_lt_iff₀ hs_pos]; nlinarith
            have hterm2 : max C_gp 0 / s_n (ψ k) < ε / 2 := by
              have hge2 : 4 * (max C_gp 0 + 1) / ε ≤ dist (D.inclPos o_F) (x (ψ k)) := (le_max_right _ _).trans hk_top
              have hmul := (div_le_iff₀ hε).mp hge2
              rw [div_lt_iff₀ hs_pos]; nlinarith
            have hdiv_le : dist (x (ψ k)) (ρ_pos sn_nn) / s_n (ψ k) ≤
                dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) / s_n (ψ k) + max C_gp 0 / s_n (ψ k) := by
              rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
            linarith
        exact tendstoRay_unique' D.cat0 hlim_ψ htrack
      · right
        have hlim_ψ : TendstoRay (D.inclPos o_F) (fun k => x (ψ k)) w :=
          (tendstoRay_iff_rayProj D.cat0).mpr
            ⟨((tendstoRay_iff_rayProj D.cat0).mp hw_lim).1.comp hψ_mono.tendsto_atTop,
             fun r => (((tendstoRay_iff_rayProj D.cat0).mp hw_lim).2 r).comp hψ_mono.tendsto_atTop⟩
        have htrack : TendstoRay (D.inclPos o_F) (fun k => x (ψ k)) ρ_neg := by
          obtain ⟨C_gn, hC_gn⟩ := hg_neg
          refine tendstoRay_of_sublinear_dist D.cat0 (fun k => ⟨-s_n (ψ k), neg_nonneg.mpr (hψ_np k)⟩) ?_ ?_
          · rw [Filter.tendsto_atTop]
            intro B
            have hev1 := (hdist_top.comp hψ_mono.tendsto_atTop).eventually_ge_atTop (max (2 * B) 2)
            have hev2 := Metric.tendsto_nhds.mp (hsublin.comp hψ_mono.tendsto_atTop) (1 / 2) (by norm_num)
            filter_upwards [hev1, hev2] with k hk1 hk2
            dsimp only [Function.comp_apply] at hk1 hk2
            have hd_pos : 0 < dist (D.inclPos o_F) (x (ψ k)) := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hk1)
            have hrat : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) /
                dist (D.inclPos o_F) (x (ψ k)) < 1 / 2 := by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hd_pos.le)] at hk2
              exact hk2
            have hclose : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) <
                dist (D.inclPos o_F) (x (ψ k)) / 2 := by
              have := (div_lt_iff₀ hd_pos).mp hrat; linarith
            have hs_eq : dist (D.inclPos o_F) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) = -s_n (ψ k) := by
              rw [D.inclPos_isom.dist_eq, hF.dist_eq, dist_eq_norm, sub_add_cancel_left, norm_neg,
                  norm_smul, Real.norm_eq_abs, abs_of_nonpos (hψ_np k), e₀.2, mul_one]
            have htri := dist_triangle (D.inclPos o_F) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (x (ψ k))
            rw [dist_comm (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (x (ψ k))] at htri
            have hkB : 2 * B ≤ dist (D.inclPos o_F) (x (ψ k)) := (le_max_left _ _).trans hk1
            change B ≤ -s_n (ψ k)
            linarith
          · rw [Metric.tendsto_nhds]
            intro ε hε
            have hsub_ev := Metric.tendsto_nhds.mp (hsublin.comp hψ_mono.tendsto_atTop)
              (min (1 / 2) (ε / 4)) (lt_min (by norm_num) (by positivity))
            have htop_ev := (hdist_top.comp hψ_mono.tendsto_atTop).eventually_ge_atTop
              (max 2 (4 * (max C_gn 0 + 1) / ε))
            filter_upwards [hsub_ev, htop_ev] with k hk_sub hk_top
            dsimp only [Function.comp_apply] at hk_sub hk_top
            have hd_pos : 0 < dist (D.inclPos o_F) (x (ψ k)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hk_top)
            have hrat : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) /
                dist (D.inclPos o_F) (x (ψ k)) < min (1 / 2) (ε / 4) := by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hd_pos.le)] at hk_sub
              exact hk_sub
            have hrat1 : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) <
                dist (D.inclPos o_F) (x (ψ k)) / 2 := by
              have := (div_lt_iff₀ hd_pos).mp (hrat.trans_le (min_le_left _ _)); linarith
            have hs_eq : dist (D.inclPos o_F) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) = -s_n (ψ k) := by
              rw [D.inclPos_isom.dist_eq, hF.dist_eq, dist_eq_norm, sub_add_cancel_left, norm_neg,
                  norm_smul, Real.norm_eq_abs, abs_of_nonpos (hψ_np k), e₀.2, mul_one]
            have htri_s := dist_triangle (D.inclPos o_F) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (x (ψ k))
            rw [dist_comm (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (x (ψ k))] at htri_s
            have hs_ge : dist (D.inclPos o_F) (x (ψ k)) / 2 < -s_n (ψ k) := by linarith
            have hs_pos : 0 < -s_n (ψ k) := by linarith
            let sn_nn : NNReal := ⟨-s_n (ψ k), neg_nonneg.mpr (hψ_np k)⟩
            have htri_r := dist_triangle (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (ρ_neg sn_nn)
            have hC_le : dist (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (ρ_neg sn_nn) ≤ max C_gn 0 := by
              change dist (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) (D.inclPos (g_neg sn_nn)) ≤ _
              rw [D.inclPos_isom.dist_eq]
              have harg : v₀ + s_n (ψ k) • e₀.1 = v₀ - (-s_n (ψ k)) • e₀.1 := by
                rw [neg_smul, sub_neg_eq_add]
              rw [harg]
              exact (hC_gn sn_nn).trans (le_max_left _ _)
            change dist (dist (x (ψ k)) (ρ_neg sn_nn) / (-s_n (ψ k))) 0 < ε
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hs_pos.le)]
            have hterm1 : dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) / (-s_n (ψ k)) < ε / 2 := by
              have h1 := (div_lt_iff₀ hd_pos).mp (hrat.trans_le (min_le_right _ _))
              rw [div_lt_iff₀ hs_pos]; nlinarith
            have hterm2 : max C_gn 0 / (-s_n (ψ k)) < ε / 2 := by
              have hge2 : 4 * (max C_gn 0 + 1) / ε ≤ dist (D.inclPos o_F) (x (ψ k)) := (le_max_right _ _).trans hk_top
              have hmul := (div_le_iff₀ hε).mp hge2
              rw [div_lt_iff₀ hs_pos]; nlinarith
            have hdiv_le : dist (x (ψ k)) (ρ_neg sn_nn) / (-s_n (ψ k)) ≤
                dist (x (ψ k)) (D.inclPos (F (v₀ + s_n (ψ k) • e₀.1))) / (-s_n (ψ k)) + max C_gn 0 / (-s_n (ψ k)) := by
              rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
            linarith
        exact tendstoRay_unique' D.cat0 hlim_ψ htrack
    have hcontra_pos : ∀ (ξ : GeodesicRay o_F),
        (∃ C : ℝ, ∀ s : NNReal, dist (D.inclPos (α t s)) (D.inclPos (ξ s)) ≤ C) → α t = ξ :=
      fun ξ ⟨C, hC⟩ => ray_eq_of_bdd_dist hcat ⟨C, fun s => by simpa [D.inclPos_isom.dist_eq] using hC s⟩
    have hcontra_neg_g : ∀ (ξ : GeodesicRay o_F) (e_dir : SphereVec 2),
        (∃ C : ℝ, ∀ s : NNReal, dist (F (v₀ + (s : ℝ) • e_dir.1)) (ξ s) ≤ C) →
        (∃ C : ℝ, ∀ s : NNReal, dist (D.inclNeg (α t s)) (D.inclPos (ξ s)) ≤ C) →
        α t = ξ := by
      intro ξ e_dir ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
      refine ray_eq_of_bdd_dist hcat ⟨C₁ + C₂ + C₁, fun s => ?_⟩
      have hseam : D.inclPos (F (v₀ + (s : ℝ) • e_dir.1)) = D.inclNeg (F (v₀ + (s : ℝ) • e_dir.1)) :=
        (D.seam _ _).mpr ⟨rfl, ⟨_, rfl⟩⟩
      have h1 : dist (α t s) (F (v₀ + (s : ℝ) • e_dir.1)) =
          dist (D.inclNeg (α t s)) (D.inclPos (F (v₀ + (s : ℝ) • e_dir.1))) := by
        rw [hseam, D.inclNeg_isom.dist_eq]
      have h2 := dist_triangle (D.inclNeg (α t s)) (D.inclPos (ξ s)) (D.inclPos (F (v₀ + (s : ℝ) • e_dir.1)))
      rw [D.inclPos_isom.dist_eq, dist_comm (ξ s)] at h2
      have h3 := dist_triangle (α t s) (F (v₀ + (s : ℝ) • e_dir.1)) (ξ s)
      linarith [hC₁ s, hC₂ s]
    constructor
    · rintro ⟨C, hC⟩
      rcases hw_eq_pos_or_neg with rfl | rfl
      · exact (hα_disj t ht).1 (hcontra_pos g_pos ⟨C, hC⟩)
      · exact (hα_disj t ht).2 (hcontra_pos g_neg ⟨C, hC⟩)
    · rintro ⟨C, hC⟩
      rcases hw_eq_pos_or_neg with rfl | rfl
      · exact (hα_disj t ht).1 (hcontra_neg_g g_pos e₀ hg_pos ⟨C, hC⟩)
      · have hg_neg' : ∃ C : ℝ, ∀ s : NNReal, dist (F (v₀ + (s : ℝ) • (-e₀.1))) (g_neg s) ≤ C := by
          rcases hg_neg with ⟨C', hC'⟩
          exact ⟨C', fun s => by rw [smul_neg, ← sub_eq_add_neg]; exact hC' s⟩
        exact (hα_disj t ht).2 (hcontra_neg_g g_neg ⟨-e₀.1, by simp [e₀.2]⟩ hg_neg' ⟨C, hC⟩)
  have hcone_lb : ∃ b > 0, ∃ r₀ > 0,
      (∀ x ∈ currentSupport S, r₀ ≤ dist (D.inclPos o_F) x → b * dist (D.inclPos o_F) x ≤ ‖Φ x‖) ∧
      (∀ x ∈ closure (Set.range (D.inclPos ∘ Ψ) ∪ Set.range (D.inclNeg ∘ Ψ)),
        r₀ ≤ dist (D.inclPos o_F) x → b * dist (D.inclPos o_F) x ≤ ‖Φ x‖) := by
    have hpart_S : ∃ b₁ > 0, ∃ r₁ > 0,
        ∀ x ∈ currentSupport S, r₁ ≤ dist (D.inclPos o_F) x → b₁ * dist (D.inclPos o_F) x ≤ ‖Φ x‖ := by
      by_contra hnot; push Not at hnot
      have hex : ∀ n : ℕ, ∃ x ∈ currentSupport S,
          ((n : ℝ) + 1) ≤ dist (D.inclPos o_F) x ∧ ‖Φ x‖ < (1 / ((n : ℝ) + 1)) * dist (D.inclPos o_F) x := fun n =>
        hnot (1 / ((n : ℝ) + 1)) (by positivity) ((n : ℝ) + 1) (by positivity)
      choose x hx_supp hx_dist hx_phi using hex
      have hx_top : Tendsto (fun n => dist (D.inclPos o_F) (x n)) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B => by
          obtain ⟨N, hN⟩ := exists_nat_gt B
          filter_upwards [eventually_ge_atTop N] with n hn
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith [hx_dist n]
      obtain ⟨ψ, w, hψ_mono, hw_lim⟩ := exists_tendstoRay_subseq D.cat0 hx_top
      obtain ⟨t, ht, hlim_t⟩ := hS_lim (fun k => x (ψ k)) w (fun k => hx_supp (ψ k)) hw_lim
      have hrat0 : Tendsto (fun k => ‖Φ (x (ψ k))‖ / dist (D.inclPos o_F) (x (ψ k))) atTop (nhds 0) := by
        refine squeeze_zero (fun k => div_nonneg (norm_nonneg _) dist_nonneg)
          (fun k => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
        have hpos : 0 < dist (D.inclPos o_F) (x (ψ k)) := lt_of_lt_of_le (by positivity) (hx_dist (ψ k))
        exact (div_le_iff₀ hpos).mpr (hx_phi (ψ k)).le
      have hcontra := hnot_lim_alpha (fun k => x (ψ k)) w (hx_top.comp hψ_mono.tendsto_atTop) hrat0 hw_lim t ht
      rcases hlim_t with h1 | h2
      · exact hcontra.1 h1
      · exact hcontra.2 h2
    have hpart_cone : ∃ b₂ > 0, ∃ r₂ > 0,
        ∀ x ∈ Set.range (D.inclPos ∘ Ψ) ∪ Set.range (D.inclNeg ∘ Ψ),
          r₂ ≤ dist (D.inclPos o_F) x → b₂ * dist (D.inclPos o_F) x ≤ ‖Φ x‖ := by
      by_contra hnot; push Not at hnot
      have hex : ∀ n : ℕ, ∃ x ∈ Set.range (D.inclPos ∘ Ψ) ∪ Set.range (D.inclNeg ∘ Ψ),
          ((n : ℝ) + 1) ≤ dist (D.inclPos o_F) x ∧ ‖Φ x‖ < (1 / ((n : ℝ) + 1)) * dist (D.inclPos o_F) x := fun n =>
        hnot (1 / ((n : ℝ) + 1)) (by positivity) ((n : ℝ) + 1) (by positivity)
      choose x hx_cone hx_dist hx_phi using hex
      have hex_z : ∀ n, ∃ z : HalfPlane, x n = D.inclPos (Ψ z) ∨ x n = D.inclNeg (Ψ z) := fun n => by
        rcases hx_cone n with ⟨z, hz⟩ | ⟨z, hz⟩
        · exact ⟨z, Or.inl hz.symm⟩
        · exact ⟨z, Or.inr hz.symm⟩
      choose z hz_eq using hex_z
      obtain ⟨φ_lim, hφ_lim_mem, ψ₁, hψ₁_mono, hφ_lim⟩ :=
        isCompact_Icc.tendsto_subseq (fun n => polarAngle_mem_Icc (z n))
      have hsign_side : (∃ ψ₂ : ℕ → ℕ, StrictMono ψ₂ ∧ ∀ k, x (ψ₁ (ψ₂ k)) = D.inclPos (Ψ (z (ψ₁ (ψ₂ k))))) ∨
          (∃ ψ₂ : ℕ → ℕ, StrictMono ψ₂ ∧ ∀ k, x (ψ₁ (ψ₂ k)) = D.inclNeg (Ψ (z (ψ₁ (ψ₂ k))))) := by
        by_cases hfreq : ∀ N : ℕ, ∃ k ≥ N, x (ψ₁ k) = D.inclPos (Ψ (z (ψ₁ k)))
        · left; exact exists_strictMono_of_frequently hfreq
        · right
          push Not at hfreq
          rcases hfreq with ⟨N, hN⟩
          refine ⟨fun k => N + k, strictMono_nat_of_lt_succ fun k => by omega, fun k => ?_⟩
          rcases hz_eq (ψ₁ (N + k)) with hpos | hneg
          · exact absurd hpos (hN (N + k) (Nat.le_add_right N k))
          · exact hneg
      have hx_top : Tendsto (fun n => dist (D.inclPos o_F) (x n)) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B => by
          obtain ⟨N, hN⟩ := exists_nat_gt B
          filter_upwards [eventually_ge_atTop N] with n hn
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith [hx_dist n]
      let t_lim : ℝ := L / Real.pi * φ_lim
      have ht_lim_mem : t_lim ∈ Set.Icc (0 : ℝ) L :=
        ⟨mul_nonneg (div_nonneg hL0.le Real.pi_pos.le) hφ_lim_mem.1,
         (mul_le_mul_of_nonneg_left hφ_lim_mem.2 (div_nonneg hL0.le Real.pi_pos.le)).trans_eq
           (div_mul_cancel₀ L Real.pi_pos.ne')⟩
      have htrack_side : ∀ (ι_map : X → D.Xhat), Isometry ι_map →
          (∀ y : X, dist (D.inclPos o_F) (ι_map y) = dist o_F y) →
          ∀ (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (fun k => polarAngle (z (ψ k))) atTop (nhds φ_lim) →
          (∀ k, x (ψ k) = ι_map (Ψ (z (ψ k)))) →
          ∃ (ψ₃ : ℕ → ℕ) (w : GeodesicRay (D.inclPos o_F)),
            StrictMono ψ₃ ∧ TendstoRay (D.inclPos o_F) (fun k => x (ψ (ψ₃ k))) w ∧
            ∃ C : ℝ, ∀ s : NNReal, dist (ι_map (α t_lim s)) (w s) ≤ C := by
        intro ι_map hι_isom hι_oF ψ hψ_mono hψ_φ hψ_eq
        obtain ⟨ψ₃, w, hψ₃_mono, hw_lim⟩ :=
          exists_tendstoRay_subseq D.cat0 (hx_top.comp hψ_mono.tendsto_atTop)
        let ray_t : GeodesicRay (ι_map o_F) :=
          { toFun := fun s => ι_map (α t_lim s)
            map_zero' := by rw [(α t_lim).map_zero']
            dist_eq := fun s₁ s₂ => by rw [hι_isom.dist_eq, (α t_lim).dist_eq] }
        let ρ_lim : GeodesicRay (D.inclPos o_F) := changeBasepoint D.cat0 (D.inclPos o_F) ray_t
        have hρ_lim_bdd : ∀ s : NNReal, dist (ρ_lim s) (ι_map (α t_lim s)) ≤ dist (D.inclPos o_F) (ι_map o_F) :=
          changeBasepoint_dist_le D.cat0 (D.inclPos o_F) ray_t
        obtain ⟨C_cone, hC_cone⟩ := hΨ_oF.2.2.2 φ_lim hφ_lim_mem.1 hφ_lim_mem.2
        have htrack_ρ : TendstoRay (D.inclPos o_F) (fun k => x (ψ (ψ₃ k))) ρ_lim := by
          refine tendstoRay_of_sublinear_dist D.cat0 (fun k => ⟨‖(z (ψ (ψ₃ k))).1‖, norm_nonneg _⟩) ?_ ?_
          · have heq_r : ∀ k, ‖(z (ψ (ψ₃ k))).1‖ = dist (D.inclPos o_F) (x (ψ (ψ₃ k))) := fun k => by
              rw [hψ_eq, hι_oF, hΨ_oF.1]
            simp_rw [heq_r]
            exact hx_top.comp (hψ_mono.comp hψ₃_mono).tendsto_atTop
          · rw [Metric.tendsto_nhds]
            intro ε hε
            let lam : ℝ := max 1 (L / Real.pi)
            have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            have hev_φ := Metric.tendsto_nhds.mp (hψ_φ.comp hψ₃_mono.tendsto_atTop)
              (ε / (4 * lam)) (by positivity)
            have hev_r := (hx_top.comp (hψ_mono.comp hψ₃_mono).tendsto_atTop).eventually_ge_atTop
              (max 1 (4 * (max C_cone 0 + dist (D.inclPos o_F) (ι_map o_F) + 1) / ε))
            filter_upwards [hev_φ, hev_r] with k hk_φ hk_r
            let r_k : ℝ := ‖(z (ψ (ψ₃ k))).1‖
            have hr_eq : r_k = dist (D.inclPos o_F) (x (ψ (ψ₃ k))) := by
              dsimp only [r_k]; rw [hψ_eq, hι_oF, hΨ_oF.1]
            have hr_pos : 0 < r_k := by rw [hr_eq]; exact lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hk_r)
            let z_ref : HalfPlane :=
              ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r_k * Real.cos φ_lim, r_k * Real.sin φ_lim], by
                change 0 ≤ r_k * Real.sin φ_lim
                exact mul_nonneg hr_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ_lim_mem.1 hφ_lim_mem.2)⟩
            obtain ⟨hz_ref_norm, hz_ref_pa⟩ := polarAngle_polar_eq r_k hr_pos φ_lim hφ_lim_mem.1 hφ_lim_mem.2
            have hdist_z : dist (z (ψ (ψ₃ k))) z_ref ≤ r_k * |polarAngle (z (ψ (ψ₃ k))) - φ_lim| := by
              have hpol := halfPlane_dist_sq_polar (z (ψ (ψ₃ k))) z_ref
              change dist (z (ψ (ψ₃ k))) z_ref ^ 2 = _ at hpol
              have hnr : ‖z_ref.1‖ = r_k := hz_ref_norm
              have hpa : polarAngle z_ref = φ_lim := hz_ref_pa
              rw [hnr, hpa, sub_self, zero_pow two_ne_zero, zero_add] at hpol
              have hsin_le' : |Real.sin (|polarAngle (z (ψ (ψ₃ k))) - φ_lim| / 2)| ≤
                  |polarAngle (z (ψ (ψ₃ k))) - φ_lim| / 2 := by
                have hφ_mem := polarAngle_mem_Icc (z (ψ (ψ₃ k)))
                have hle_pi : |polarAngle (z (ψ (ψ₃ k))) - φ_lim| / 2 ≤ Real.pi := by
                  have : |polarAngle (z (ψ (ψ₃ k))) - φ_lim| ≤ Real.pi :=
                    abs_le.mpr ⟨by linarith [hφ_mem.1, hφ_lim_mem.2], by linarith [hφ_mem.2, hφ_lim_mem.1]⟩
                  linarith [Real.pi_pos]
                rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle_pi)]
                exact Real.sin_le (by positivity)
              have hsin_sq' : Real.sin (|polarAngle (z (ψ (ψ₃ k))) - φ_lim| / 2) ^ 2 ≤
                  (|polarAngle (z (ψ (ψ₃ k))) - φ_lim| / 2) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le' 2
              have hsq_le : dist (z (ψ (ψ₃ k))) z_ref ^ 2 ≤
                  (r_k * |polarAngle (z (ψ (ψ₃ k))) - φ_lim|) ^ 2 := by
                rw [hpol]
                have h1 := mul_le_mul_of_nonneg_left hsin_sq' (show 0 ≤ 4 * r_k * r_k by positivity)
                have hrhs : 4 * r_k * r_k * (|polarAngle (z (ψ (ψ₃ k))) - φ_lim| / 2) ^ 2 =
                    (r_k * |polarAngle (z (ψ (ψ₃ k))) - φ_lim|) ^ 2 := by ring
                linarith
              nlinarith [dist_nonneg (x := z (ψ (ψ₃ k))) (y := z_ref),
                mul_nonneg hr_pos.le (abs_nonneg (polarAngle (z (ψ (ψ₃ k))) - φ_lim))]
            have hd1 : dist (x (ψ (ψ₃ k))) (ι_map (Ψ z_ref)) ≤ lam * r_k * |polarAngle (z (ψ (ψ₃ k))) - φ_lim| := by
              rw [hψ_eq, hι_isom.dist_eq]
              have hlip := hΨ_oF.2.1.dist_le_mul (z (ψ (ψ₃ k))) z_ref
              rw [Real.coe_toNNReal _ (by positivity)] at hlip
              exact hlip.trans (by nlinarith)
            let rk_nn : NNReal := ⟨r_k, hr_pos.le⟩
            have hd2 : dist (ι_map (Ψ z_ref)) (ι_map (α t_lim rk_nn)) ≤ max C_cone 0 := by
              rw [hι_isom.dist_eq]
              exact (hC_cone rk_nn).trans (le_max_left _ _)
            have hd3 : dist (ι_map (α t_lim rk_nn)) (ρ_lim rk_nn) ≤
                dist (D.inclPos o_F) (ι_map o_F) := by
              rw [dist_comm]; exact hρ_lim_bdd rk_nn
            have htri1 := dist_triangle (x (ψ (ψ₃ k))) (ι_map (Ψ z_ref)) (ρ_lim rk_nn)
            have htri2 := dist_triangle (ι_map (Ψ z_ref)) (ι_map (α t_lim rk_nn)) (ρ_lim rk_nn)
            change dist (dist (x (ψ (ψ₃ k))) (ρ_lim rk_nn) / r_k) 0 < ε
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hr_pos.le)]
            have hφ_lt : |polarAngle (z (ψ (ψ₃ k))) - φ_lim| < ε / (4 * lam) := by
              simpa [Real.dist_eq] using hk_φ
            have hterm1 : lam * |polarAngle (z (ψ (ψ₃ k))) - φ_lim| < ε / 2 := by
              have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * lam)).mp hφ_lt
              linarith
            have hterm2 : (max C_cone 0 + dist (D.inclPos o_F) (ι_map o_F)) / r_k < ε / 2 := by
              have hge2 : 4 * (max C_cone 0 + dist (D.inclPos o_F) (ι_map o_F) + 1) / ε ≤ r_k := by
                rw [hr_eq]; exact (le_max_right _ _).trans hk_r
              have hmul := (div_le_iff₀ hε).mp hge2
              rw [div_lt_iff₀ hr_pos]; nlinarith
            have htot : dist (x (ψ (ψ₃ k))) (ρ_lim rk_nn) / r_k ≤
                lam * |polarAngle (z (ψ (ψ₃ k))) - φ_lim| +
                (max C_cone 0 + dist (D.inclPos o_F) (ι_map o_F)) / r_k := by
              rw [div_le_iff₀ hr_pos]
              have hrhs : (lam * |polarAngle (z (ψ (ψ₃ k))) - φ_lim| +
                  (max C_cone 0 + dist (D.inclPos o_F) (ι_map o_F)) / r_k) * r_k =
                  lam * r_k * |polarAngle (z (ψ (ψ₃ k))) - φ_lim| +
                  (max C_cone 0 + dist (D.inclPos o_F) (ι_map o_F)) := by
                field_simp [hr_pos.ne']
              linarith
            linarith
        have hw_eq : w = ρ_lim := tendstoRay_unique' D.cat0 hw_lim htrack_ρ
        exact ⟨ψ₃, w, hψ₃_mono, hw_lim, dist (D.inclPos o_F) (ι_map o_F),
          fun s => by rw [hw_eq, dist_comm]; exact hρ_lim_bdd s⟩
      rcases hsign_side with ⟨ψ₂, hψ₂_mono, hψ₂_pos⟩ | ⟨ψ₂, hψ₂_mono, hψ₂_neg⟩
      · obtain ⟨ψ₃, w, hψ₃_mono, hw_lim, hC⟩ := htrack_side D.inclPos D.inclPos_isom
          (fun y => D.inclPos_isom.dist_eq o_F y) (ψ₁ ∘ ψ₂) (hψ₁_mono.comp hψ₂_mono)
          (hφ_lim.comp hψ₂_mono.tendsto_atTop) hψ₂_pos
        let ψ_all := (ψ₁ ∘ ψ₂) ∘ ψ₃
        have hψ_all_mono : StrictMono ψ_all := (hψ₁_mono.comp hψ₂_mono).comp hψ₃_mono
        have hrat0 : Tendsto (fun k => ‖Φ (x (ψ_all k))‖ / dist (D.inclPos o_F) (x (ψ_all k)))
            atTop (nhds 0) := by
          refine squeeze_zero (fun k => div_nonneg (norm_nonneg _) dist_nonneg) (fun k => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_all_mono.tendsto_atTop)
          have hpos : 0 < dist (D.inclPos o_F) (x (ψ_all k)) :=
            lt_of_lt_of_le (by positivity) (hx_dist (ψ_all k))
          exact (div_le_iff₀ hpos).mpr (hx_phi (ψ_all k)).le
        exact (hnot_lim_alpha (fun k => x (ψ_all k)) w
          (hx_top.comp hψ_all_mono.tendsto_atTop) hrat0 hw_lim t_lim ht_lim_mem).1 hC
      · have hι_oF_neg : ∀ y : X, dist (D.inclPos o_F) (D.inclNeg y) = dist o_F y := fun y => by
          have hseam : D.inclPos o_F = D.inclNeg o_F := (D.seam o_F o_F).mpr ⟨rfl, ⟨v₀, rfl⟩⟩
          rw [hseam, D.inclNeg_isom.dist_eq]
        obtain ⟨ψ₃, w, hψ₃_mono, hw_lim, hC⟩ := htrack_side D.inclNeg D.inclNeg_isom hι_oF_neg
          (ψ₁ ∘ ψ₂) (hψ₁_mono.comp hψ₂_mono) (hφ_lim.comp hψ₂_mono.tendsto_atTop) hψ₂_neg
        let ψ_all := (ψ₁ ∘ ψ₂) ∘ ψ₃
        have hψ_all_mono : StrictMono ψ_all := (hψ₁_mono.comp hψ₂_mono).comp hψ₃_mono
        have hrat0 : Tendsto (fun k => ‖Φ (x (ψ_all k))‖ / dist (D.inclPos o_F) (x (ψ_all k)))
            atTop (nhds 0) := by
          refine squeeze_zero (fun k => div_nonneg (norm_nonneg _) dist_nonneg) (fun k => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_all_mono.tendsto_atTop)
          have hpos : 0 < dist (D.inclPos o_F) (x (ψ_all k)) :=
            lt_of_lt_of_le (by positivity) (hx_dist (ψ_all k))
          exact (div_le_iff₀ hpos).mpr (hx_phi (ψ_all k)).le
        exact (hnot_lim_alpha (fun k => x (ψ_all k)) w
          (hx_top.comp hψ_all_mono.tendsto_atTop) hrat0 hw_lim t_lim ht_lim_mem).2 hC
    obtain ⟨b₁, hb₁, r₁, hr₁, hS_bd⟩ := hpart_S
    obtain ⟨b₂, hb₂, r₂, hr₂, hC_bd⟩ := hpart_cone
    refine ⟨min b₁ b₂, lt_min hb₁ hb₂, max r₁ (r₂ + 1), lt_of_lt_of_le hr₁ (le_max_left _ _), ?_, ?_⟩
    · intro x hxS hdist
      calc min b₁ b₂ * dist (D.inclPos o_F) x ≤ b₁ * dist (D.inclPos o_F) x :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
        _ ≤ ‖Φ x‖ := hS_bd x hxS ((le_max_left _ _).trans hdist)
    · intro x hx_cl hdist
      rw [mem_closure_iff_seq_limit] at hx_cl
      rcases hx_cl with ⟨u, hu_mem, hu_lim⟩
      have hlim_lhs : Tendsto (fun k => min b₁ b₂ * dist (D.inclPos o_F) (u k)) atTop
          (nhds (min b₁ b₂ * dist (D.inclPos o_F) x)) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.dist hu_lim)
      have hlim_rhs : Tendsto (fun k => ‖Φ (u k)‖) atTop (nhds ‖Φ x‖) :=
        (hΦ_lip.continuous.continuousAt.tendsto.comp hu_lim).norm
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [Metric.tendsto_nhds.mp hu_lim 1 zero_lt_one] with k hk
      have hdist_uk : r₂ ≤ dist (D.inclPos o_F) (u k) := by
        have htri := dist_triangle (D.inclPos o_F) (u k) x
        have h1 : r₂ + 1 ≤ dist (D.inclPos o_F) x := (le_max_right _ _).trans hdist
        linarith
      calc min b₁ b₂ * dist (D.inclPos o_F) (u k) ≤ b₂ * dist (D.inclPos o_F) (u k) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
        _ ≤ ‖Φ (u k)‖ := hC_bd (u k) (hu_mem k) hdist_uk
  by_contra hno_hit
  push Not at hno_hit
  obtain ⟨b, hb_pos, r₀, hr₀_pos, hS_lb, hQ_lb⟩ := hcone_lb
  let target : ℝ := Real.pi * b ^ 2 / 32
  have htarget_pos : 0 < target := by dsimp [target]; positivity
  have hev_lt : ∀ᶠ R : ℝ in atTop,
      fillingDensity (D.inclPos o_F) R (currentSub S Q) < ENNReal.ofReal target :=
    hfill0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr htarget_pos))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev_lt
  let r : ℝ := max (max r₀ 1) (R₀ / 2 + 1)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right r₀ 1).trans (le_max_left _ _))
  have hr_ge_r₀ : r₀ ≤ r := (le_max_left r₀ 1).trans (le_max_left _ _)
  have h2r_ge : R₀ ≤ 2 * r := by
    have : R₀ / 2 + 1 ≤ r := le_max_right _ _
    linarith
  have hfd_lt : fillingDensity (D.inclPos o_F) (2 * r) (currentSub S Q) < ENNReal.ofReal target :=
    hR₀ (2 * r) h2r_ge
  obtain ⟨V, hV_int, hV_cs, hV_fill, hV_mass⟩ := exists_filling_lt_real htarget_pos hfd_lt
  have hQ_eq_hp : ∀ b π, AdmissibleTuple b π →
      Q b π = currentSub (halfPlaneCurrent (D.inclPos ∘ Ψ))
        (halfPlaneCurrent (D.refl ∘ D.inclPos ∘ Ψ)) b π := by
    intro b π hadm
    have h1 : currentPushforward D.inclPos (halfPlaneCurrent Ψ) b π =
        halfPlaneCurrent (D.inclPos ∘ Ψ) b π := by
      simp only [currentPushforward, halfPlaneCurrent, hadm,
        admissibleTuple_comp_isometry D.inclPos_isom hadm, ↓reduceIte]; rfl
    have h2 : currentPushforward D.refl (currentPushforward D.inclPos (halfPlaneCurrent Ψ)) b π =
        halfPlaneCurrent (D.refl ∘ D.inclPos ∘ Ψ) b π := by
      have hadm_r := admissibleTuple_comp_isometry D.refl_isom hadm
      have hadm_ri := admissibleTuple_comp_isometry D.inclPos_isom hadm_r
      simp only [currentPushforward, halfPlaneCurrent, hadm, hadm_ri, ↓reduceIte]; rfl
    dsimp only [Q, Q_of, currentSub]; rw [h1, h2]
  have hQ_loc : IsLocalIntegral2Cycle Q := by
    have hK_lip1 : LipschitzWith (Real.toNNReal (max 1 (L / Real.pi))) (D.inclPos ∘ Ψ) := by
      simpa using D.inclPos_isom.lipschitzWith.comp hΨ_oF.2.1
    have hK_lip2 : LipschitzWith (Real.toNNReal (max 1 (L / Real.pi))) (D.refl ∘ D.inclPos ∘ Ψ) := by
      simpa using D.refl_isom.lipschitzWith.comp hK_lip1
    have hbdy_agree : ∀ x : ℝ,
        (D.inclPos ∘ Ψ) ⟨EuclideanSpace.single 0 x, by simp [EuclideanSpace.single]⟩ =
        (D.refl ∘ D.inclPos ∘ Ψ) ⟨EuclideanSpace.single 0 x, by simp [EuclideanSpace.single]⟩ := by
      intro x
      have hmemF : Ψ ⟨EuclideanSpace.single 0 x, by simp [EuclideanSpace.single]⟩ ∈ Set.range F := by
        by_cases hx : 0 ≤ x
        · rw [hΨ_bdy_pos x hx]; exact ⟨_, rfl⟩
        · have hx' : 0 ≤ -x := by linarith
          have hneg : (⟨EuclideanSpace.single 0 x, by simp [EuclideanSpace.single]⟩ : HalfPlane) =
              ⟨EuclideanSpace.single 0 (-(-x)), by simp [EuclideanSpace.single]⟩ := by
            ext i; simp [EuclideanSpace.single]
          rw [hneg, hΨ_bdy_neg (-x) hx']; exact ⟨_, rfl⟩
      dsimp only [Function.comp]
      rw [D.refl_pos]
      exact (D.seam _ _).mpr ⟨rfl, hmemF⟩
    have hrad1 : ∀ z : HalfPlane, dist (D.inclPos o_F) ((D.inclPos ∘ Ψ) z) = ‖z.1‖ := fun z => by
      dsimp only [Function.comp]; rw [D.inclPos_isom.dist_eq]; exact hΨ_oF.1 z
    have hrad2 : ∀ z : HalfPlane, dist (D.inclPos o_F) ((D.refl ∘ D.inclPos ∘ Ψ) z) = ‖z.1‖ := fun z => by
      have hrefl_oF : D.refl (D.inclPos o_F) = D.inclPos o_F := by
        rw [D.refl_pos]; exact ((D.seam o_F o_F).mpr ⟨rfl, ⟨v₀, rfl⟩⟩).symm
      dsimp only [Function.comp]
      rw [← hrefl_oF, D.refl_isom.dist_eq, D.inclPos_isom.dist_eq]
      exact hΨ_oF.1 z
    have hloc_hp := inp.kl20_currents.2.1.2 (D.inclPos o_F) (Real.toNNReal (max 1 (L / Real.pi)))
      (D.inclPos ∘ Ψ) (D.refl ∘ D.inclPos ∘ Ψ) hK_lip1 hK_lip2 hrad1 hrad2 hbdy_agree
    intro p₀ r₀ hr₀
    obtain ⟨T_r, hTr_int, hTr_cs, hTr_eq, hTr_bdy⟩ := hloc_hp p₀ r₀ hr₀
    exact ⟨T_r, hTr_int, hTr_cs, fun b π hadm hsupp => (hQ_eq_hp b π hadm).trans (hTr_eq b π hadm hsupp), hTr_bdy⟩
  obtain ⟨s, ⟨hrs, hs2r⟩, S_s, Q_s, T_s, V_s, hSs_int, hSs_cs, hQs_int, hQs_cs,
      hTs_int, hTs_cs, hVs_int, hVs_cs, hagree_s, hsupp_Ss, hsupp_Qs,
      hsupp_bSs, hsupp_bQs, hrel_s, hmass_Ts⟩ :=
    inp.kl20_currents.2.2.1 D.cat0 (D.inclPos o_F) r S Q V hr_pos
      (isLocalIntegral2Cycle_of_areaMinimizing hS_min) hQ_loc hV_int hV_cs hV_fill
  have hwind : Real.pi * (b * r) ^ 2 ≤ currentMass (currentPushforward Φ T_s) := by
    obtain ⟨planarMult, hpm_mass, hpm_zero, hpm_add, hpm_push, hpm_wind⟩ := inp.kl20_currents.2.2.2.1
    have hbr_pos : 0 < b * r := mul_pos hb_pos hr_pos
    have hpush := hpm_push Φ (Real.toNNReal (Real.sqrt 2)) hΦ_lip
    obtain ⟨hΦS_int, hΦS_cs, hΦS_supp⟩ := hpush.1 2 S_s hSs_int hSs_cs
    obtain ⟨hΦQ_int, hΦQ_cs, _⟩ := hpush.1 2 Q_s hQs_int hQs_cs
    obtain ⟨hΦT_int, hΦT_cs, _⟩ := hpush.1 2 T_s hTs_int hTs_cs
    obtain ⟨hΦV_int, hΦV_cs, _⟩ := hpush.1 3 V_s hVs_int hVs_cs
    have hΦbS_supp := hpush.2 S_s hSs_int hSs_cs
    have hΦbQ_supp := hpush.2 Q_s hQs_int hQs_cs
    have hΦbS_ge : ∀ y ∈ currentSupport (currentBoundarySucc (currentPushforward Φ S_s)), b * r ≤ ‖y‖ := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hΦbS_supp hy
      have ⟨hxS, hxsph⟩ := hsupp_bSs hx
      have hdist_s : dist (D.inclPos o_F) x = s := by rw [dist_comm]; exact Metric.mem_sphere.mp hxsph
      have := hS_lb x hxS (by linarith)
      rw [hdist_s] at this
      exact (mul_le_mul_of_nonneg_left hrs.le hb_pos.le).trans this
    have hΦbQ_ge : ∀ y ∈ currentSupport (currentBoundarySucc (currentPushforward Φ Q_s)), b * r ≤ ‖y‖ := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hΦbQ_supp hy
      have ⟨hxQ, hxsph⟩ := hsupp_bQs hx
      have hdist_s : dist (D.inclPos o_F) x = s := by rw [dist_comm]; exact Metric.mem_sphere.mp hxsph
      have := hQ_lb x (currentSupport_doubledHalfPlane_subset D Ψ hxQ) (by linarith)
      rw [hdist_s] at this
      exact (mul_le_mul_of_nonneg_left hrs.le hb_pos.le).trans this
    have hΦbT_ge : ∀ y ∈ currentSupport (currentBoundarySucc (currentPushforward Φ T_s)), b * r ≤ ‖y‖ := by
      intro y hy
      have hsub_b : ∀ b' π', currentBoundarySucc (currentPushforward Φ T_s) b' π' =
          currentSub (currentBoundarySucc (currentPushforward Φ S_s))
            (currentBoundarySucc (currentPushforward Φ Q_s)) b' π' := by
        intro b' π'
        by_cases hadm : AdmissibleTuple b' π'
        · have hadm_Φ : AdmissibleTuple (b' ∘ Φ) (fun i => π' i ∘ Φ) := by
            refine ⟨⟨?_, ?_⟩, fun i => ?_⟩
            · obtain ⟨Kb, hKb⟩ := hadm.1.1; exact ⟨Kb * Real.toNNReal (Real.sqrt 2), hKb.comp hΦ_lip⟩
            · obtain ⟨M, hM⟩ := hadm.1.2; exact ⟨M, fun x => hM (Φ x)⟩
            · obtain ⟨Ki, hKi⟩ := hadm.2 i; exact ⟨Ki * Real.toNNReal (Real.sqrt 2), hKi.comp hΦ_lip⟩
          have hrel' := hrel_s (fun _ => 1) (Matrix.vecCons (b' ∘ Φ) (fun i => π' i ∘ Φ))
          have hbbV : currentBoundarySucc V_s (fun _ => 1) (Matrix.vecCons (b' ∘ Φ) (fun i => π' i ∘ Φ)) = 0 := by
            simp only [currentBoundarySucc]
            split_ifs with h1
            · apply hVs_int.1.locality
              · refine ⟨⟨⟨0, LipschitzWith.const _⟩, ⟨1, fun _ => by norm_num⟩⟩, fun i => ?_⟩
                fin_cases i
                · exact ⟨0, LipschitzWith.const _⟩
                · exact hadm_Φ.1.1
                · exact hadm_Φ.2 0
              · exact ⟨0, Set.univ, 1, isOpen_univ, Set.subset_univ _, fun _ _ => rfl⟩
            · rfl
          have hvec : (fun i => Matrix.vecCons b' π' i ∘ Φ) = Matrix.vecCons (b' ∘ Φ) (fun i => π' i ∘ Φ) := by
            ext i x; cases i using Fin.cases <;> rfl
          rw [hbbV, add_zero] at hrel'
          simp only [currentBoundarySucc, currentPushforward, currentSub, hadm, ↓reduceIte, hvec] at hrel' ⊢
          exact hrel'.symm
        · simp only [currentBoundarySucc, currentSub, hadm, ↓reduceIte, sub_self]
      have hy_or : y ∈ currentSupport (currentBoundarySucc (currentPushforward Φ S_s)) ∨
          y ∈ currentSupport (currentBoundarySucc (currentPushforward Φ Q_s)) := by
        by_contra hneither
        rw [not_or] at hneither
        obtain ⟨hnotS, hnotQ⟩ := hneither
        simp only [currentSupport, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_not] at hnotS hnotQ
        obtain ⟨δ₁, hδ₁, hS0⟩ := hnotS
        obtain ⟨δ₂, hδ₂, hQ0⟩ := hnotQ
        obtain ⟨b', π', hadm', hsupp', hne'⟩ := hy (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
        have h1 : currentBoundarySucc (currentPushforward Φ S_s) b' π' = 0 :=
          hS0 b' π' hadm' (hsupp'.trans (Metric.ball_subset_ball (min_le_left _ _)))
        have h2 : currentBoundarySucc (currentPushforward Φ Q_s) b' π' = 0 :=
          hQ0 b' π' hadm' (hsupp'.trans (Metric.ball_subset_ball (min_le_right _ _)))
        rw [hsub_b] at hne'
        dsimp only [currentSub] at hne'
        rw [h1, h2, sub_self] at hne'
        exact hne' rfl
      rcases hy_or with hyS | hyQ
      · exact hΦbS_ge y hyS
      · exact hΦbQ_ge y hyQ
    have h0_not_ΦS : (0 : EuclideanSpace ℝ (Fin 2)) ∉ currentSupport (currentPushforward Φ S_s) := by
      intro h0
      obtain ⟨x, hxSs, hx0⟩ := hΦS_supp h0
      obtain ⟨t, rfl⟩ := (hΦ_zero x).mp hx0
      exact hno_hit t (hsupp_Ss hxSs).1
    have hm_S : planarMult (b * r) (currentPushforward Φ S_s) = 0 :=
      hpm_zero (b * r) _ hbr_pos hΦS_int hΦS_cs hΦbS_ge h0_not_ΦS
    have hm_Q : |planarMult (b * r) (currentPushforward Φ Q_s)| = 1 := by
      have hQ_supp_eq : currentSupport Q =
          currentSupport (currentSub (halfPlaneCurrent (D.inclPos ∘ Ψ))
            (currentPushforward D.refl (halfPlaneCurrent (D.inclPos ∘ Ψ)))) := by
        have hpt : ∀ b' π', AdmissibleTuple b' π' →
            Q b' π' = currentSub (halfPlaneCurrent (D.inclPos ∘ Ψ))
              (currentPushforward D.refl (halfPlaneCurrent (D.inclPos ∘ Ψ))) b' π' := by
          intro b' π' hadm'
          have ha := hQ_eq_hp b' π' hadm'
          have hb : currentPushforward D.refl (halfPlaneCurrent (D.inclPos ∘ Ψ)) b' π' =
              halfPlaneCurrent (D.refl ∘ D.inclPos ∘ Ψ) b' π' := by
            simp only [currentPushforward, halfPlaneCurrent, hadm',
              admissibleTuple_comp_isometry D.refl_isom hadm', ↓reduceIte]; rfl
          dsimp only [currentSub] at ha ⊢; rw [ha, hb]
        ext x; simp only [currentSupport, Set.mem_ofPred_eq]
        constructor <;> intro hx δ hδ
        · obtain ⟨b', π', hadm', hsupp', hne'⟩ := hx δ hδ
          exact ⟨b', π', hadm', hsupp', by rw [← hpt b' π' hadm']; exact hne'⟩
        · obtain ⟨b', π', hadm', hsupp', hne'⟩ := hx δ hδ
          exact ⟨b', π', hadm', hsupp', by rw [hpt b' π' hadm']; exact hne'⟩
      refine hpm_wind (D.inclPos o_F) D.refl (D.inclPos ∘ Ψ) (Real.toNNReal (max 1 (L / Real.pi)))
        Φ (Real.toNNReal (Real.sqrt 2)) (b * r) s D.refl_isom
        (by simpa using D.inclPos_isom.lipschitzWith.comp hΨ_oF.2.1)
        (fun z => by dsimp only [Function.comp]; rw [D.inclPos_isom.dist_eq]; exact hΨ_oF.1 z)
        hΦ_lip hbr_pos (hr_pos.trans hrs)
        hΦ_refl Q_s hQs_int hQs_cs (by rw [← hQ_supp_eq]; exact hsupp_Qs) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have ⟨hxQ, hxsph⟩ := hsupp_bQs hx
        have hdist_s : dist (D.inclPos o_F) x = s := by rw [dist_comm]; exact Metric.mem_sphere.mp hxsph
        have := hQ_lb x (currentSupport_doubledHalfPlane_subset D Ψ hxQ) (by linarith)
        rw [hdist_s] at this
        exact (mul_le_mul_of_nonneg_left hrs.le hb_pos.le).trans this
      · intro b' π' hadm' hsupp'
        have h1 : currentSub (halfPlaneCurrent (D.inclPos ∘ Ψ))
            (currentPushforward D.refl (halfPlaneCurrent (D.inclPos ∘ Ψ))) b' π' = Q b' π' := by
          have ha := hQ_eq_hp b' π' hadm'
          have hb : currentPushforward D.refl (halfPlaneCurrent (D.inclPos ∘ Ψ)) b' π' =
              halfPlaneCurrent (D.refl ∘ D.inclPos ∘ Ψ) b' π' := by
            simp only [currentPushforward, halfPlaneCurrent, hadm',
              admissibleTuple_comp_isometry D.refl_isom hadm', ↓reduceIte]; rfl
          dsimp only [currentSub] at ha ⊢; rw [ha, hb]
        exact h1.trans (hagree_s b' π' hadm' hsupp').2
      · intro t ht
        dsimp only [Function.comp]
        rw [hΨ_bdy_pos t ht.le]
        have hF_t := hΦ_F (t • w₀.1)
        refine ⟨hF_t.2, ?_⟩
        rw [hF_t.1, inner_smul_left, RCLike.conj_to_real]
        exact mul_pos ht hw₀_pos
      · intro t ht
        dsimp only [Function.comp]
        rw [hΨ_bdy_neg t ht.le]
        have hF_t := hΦ_F (t • w₁.1)
        refine ⟨hF_t.2, ?_⟩
        rw [hF_t.1, inner_smul_left, RCLike.conj_to_real]
        exact mul_neg_of_pos_of_neg ht hw₁_neg
      · intro φ hφ0 hφpi
        let z : HalfPlane :=
          ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s * Real.cos φ, s * Real.sin φ], by
            change 0 ≤ s * Real.sin φ
            exact mul_nonneg (hr_pos.trans hrs).le (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)⟩
        refine ⟨hΦ_nonneg (Ψ z), ?_⟩
        have hnorm_z : ‖z.1‖ = s := (polarAngle_polar_eq s (hr_pos.trans hrs) φ hφ0 hφpi).1
        have hdist_z : dist (D.inclPos o_F) (D.inclPos (Ψ z)) = s := by
          rw [D.inclPos_isom.dist_eq, hΨ_oF.1, hnorm_z]
        have hmem : D.inclPos (Ψ z) ∈ closure (Set.range (D.inclPos ∘ Ψ) ∪ Set.range (D.inclNeg ∘ Ψ)) :=
          subset_closure (Or.inl ⟨z, rfl⟩)
        have := hQ_lb (D.inclPos (Ψ z)) hmem (by linarith)
        rw [hdist_z] at this
        exact (mul_le_mul_of_nonneg_left hrs.le hb_pos.le).trans this
    have hrel_Φ : ∀ b' π', currentSub (currentPushforward Φ S_s) (currentPushforward Φ Q_s) b' π' =
        currentPushforward Φ T_s b' π' + currentBoundarySucc (currentPushforward Φ V_s) b' π' := by
      intro b' π'
      by_cases hadm : AdmissibleTuple b' π'
      · have hadm_Φ : AdmissibleTuple (b' ∘ Φ) (fun i => π' i ∘ Φ) := by
          refine ⟨⟨?_, ?_⟩, fun i => ?_⟩
          · obtain ⟨Kb, hKb⟩ := hadm.1.1; exact ⟨Kb * Real.toNNReal (Real.sqrt 2), hKb.comp hΦ_lip⟩
          · obtain ⟨M, hM⟩ := hadm.1.2; exact ⟨M, fun x => hM (Φ x)⟩
          · obtain ⟨Ki, hKi⟩ := hadm.2 i; exact ⟨Ki * Real.toNNReal (Real.sqrt 2), hKi.comp hΦ_lip⟩
        have hrel' := hrel_s (b' ∘ Φ) (fun i => π' i ∘ Φ)
        have hvec : (fun i => Matrix.vecCons b' π' i ∘ Φ) = Matrix.vecCons (b' ∘ Φ) (fun i => π' i ∘ Φ) := by
          ext i x; cases i using Fin.cases <;> rfl
        simp only [currentPushforward, currentSub, currentBoundarySucc, hadm, hadm_Φ, ↓reduceIte, hvec] at hrel' ⊢
        exact hrel'
      · have h1 := hΦS_int.1.offDomain b' π' hadm
        have h2 := hΦQ_int.1.offDomain b' π' hadm
        have h3 := hΦT_int.1.offDomain b' π' hadm
        simp only [currentSub, currentBoundarySucc, hadm, ↓reduceIte, h1, h2, h3, sub_self, add_zero]
    have hm_T : planarMult (b * r) (currentPushforward Φ T_s) =
        planarMult (b * r) (currentPushforward Φ S_s) - planarMult (b * r) (currentPushforward Φ Q_s) :=
      hpm_add (b * r) _ _ _ _ hbr_pos hΦS_int hΦS_cs hΦQ_int hΦQ_cs hΦT_int hΦT_cs hΦV_int hΦV_cs
        hΦbS_ge hΦbQ_ge hrel_Φ
    have hm_T_abs : |(planarMult (b * r) (currentPushforward Φ T_s) : ℝ)| = 1 := by
      rw [hm_T, hm_S, zero_sub, Int.cast_neg, abs_neg]
      exact_mod_cast hm_Q
    have hmass_lb := hpm_mass (b * r) (currentPushforward Φ T_s) hbr_pos hΦT_int hΦT_cs hΦbT_ge
    rw [hm_T_abs, one_mul] at hmass_lb
    exact hmass_lb
  have hpush_le : currentMass (currentPushforward Φ T_s) ≤ 2 * currentMass T_s := by
    have h1 := currentMass_pushforward_lipschitz_le hΦ_lip hTs_int.1
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have h2r_pow : (2 * r) ^ 3 = 8 * r ^ 3 := by ring
  rw [h2r_pow] at hV_mass
  have hV_mul : currentMass V < target * (8 * r ^ 3) := (div_lt_iff₀ (by positivity)).mp hV_mass
  have hTs_lt : 2 * currentMass T_s < Real.pi * (b * r) ^ 2 / 2 := by
    have h1 : 2 * currentMass T_s ≤ 2 * (currentMass V / r) := by linarith
    have h2 : 2 * (currentMass V / r) < 2 * (target * (8 * r ^ 3) / r) := by
      have := div_lt_div_of_pos_right hV_mul hr_pos; linarith
    have h3 : 2 * (target * (8 * r ^ 3) / r) = Real.pi * (b * r) ^ 2 / 2 := by
      dsimp only [target]; field_simp [hr_pos.ne']; ring
    linarith
  have hpos_area : 0 < Real.pi * (b * r) ^ 2 := by positivity
  linarith
/-- Integer powers of an isometry translating an axis `c` by `τ`. -/
lemma isometryEquiv_zpow_axis {X : Type*} [MetricSpace X] (g : X ≃ᵢ X)
    (c : ℝ → X) (τ : ℝ) (haxis : ∀ t, g (c t) = c (t + τ)) (m : ℤ) (t : ℝ) :
    (g ^ m) (c t) = c (t + (m : ℝ) * τ) := by
  have hsymm : ∀ s : ℝ, g.symm (c s) = c (s - τ) := fun s => by
    apply g.injective
    rw [g.apply_symm_apply, haxis, sub_add_cancel]
  induction m generalizing t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one]
    change (g ^ (n : ℤ)) (g (c t)) = _
    rw [haxis, ih]
    congr 1; push_cast; ring
  | pred n ih =>
    rw [zpow_sub, zpow_one]
    change (g ^ (-(n : ℤ))) (g.symm (c t)) = _
    rw [hsymm, ih]
    congr 1; push_cast; ring
/-- Integer powers of an isometry preserve any subset preserved by `g` and `g.symm`. -/
lemma isometryEquiv_zpow_mem_of_inv {X : Type*} [MetricSpace X] (g : X ≃ᵢ X)
    {P : Set X} (hinv : ∀ x ∈ P, g x ∈ P ∧ g.symm x ∈ P) (m : ℤ) :
    ∀ x ∈ P, (g ^ m) x ∈ P := by
  induction m with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx
    rw [zpow_add, zpow_one]
    exact ih (g x) (hinv x hx).1
  | pred n ih =>
    intro x hx
    rw [zpow_sub, zpow_one]
    exact ih (g.symm x) (hinv x hx).2
/-- Uniform closeness on a compact subset `K` of two uniformly `L`-Lipschitz sequences converging
pointwise to the same limit. -/
lemma eventually_uniform_dist_le_of_lipschitz {Z X : Type*} [MetricSpace Z] [MetricSpace X]
    {K : Set Z} (hK : IsCompact K) (L : NNReal)
    (f g : ℕ → Z → X) (hlim : Z → X)
    (hf_lip : ∀ n, LipschitzWith L (f n)) (hg_lip : ∀ n, LipschitzWith L (g n))
    (hf_lim : ∀ z ∈ K, Tendsto (fun n => f n z) atTop (nhds (hlim z)))
    (hg_lim : ∀ z ∈ K, Tendsto (fun n => g n z) atTop (nhds (hlim z)))
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, dist (f n z) (g n z) ≤ η := by
  let δ : ℝ := η / (4 * ((L : ℝ) + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ :=
    hK.elim_finite_subcover_image (fun z _ => Metric.isOpen_ball)
      (fun z hz => Set.mem_biUnion hz (Metric.mem_ball_self hδ_pos))
  let s_fin : Finset Z := hs_fin.toFinset
  have hs_fin_sub : ∀ z ∈ s_fin, z ∈ K := fun z hz => hs_sub (hs_fin.mem_toFinset.mp hz)
  have hex_N : ∀ z ∈ s_fin, ∃ N : ℕ, ∀ n ≥ N,
      dist (f n z) (hlim z) < η / 4 ∧ dist (g n z) (hlim z) < η / 4 := by
    intro z hz
    have h1 := Metric.tendsto_nhds.mp (hf_lim z (hs_fin_sub z hz)) (η / 4) (by positivity)
    have h2 := Metric.tendsto_nhds.mp (hg_lim z (hs_fin_sub z hz)) (η / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    exact ⟨N, hN⟩
  choose N_of hN_of using fun z : s_fin => hex_N z.1 z.2
  let N : ℕ := s_fin.attach.sup N_of
  refine ⟨N, fun n hn z hzK => ?_⟩
  rcases Set.mem_iUnion₂.mp (hs_cov hzK) with ⟨w, hws, hzw⟩
  have hws_fin : w ∈ s_fin := hs_fin.mem_toFinset.mpr hws
  have hnw : N_of ⟨w, hws_fin⟩ ≤ n := (Finset.le_sup (Finset.mem_attach s_fin ⟨w, hws_fin⟩)).trans hn
  obtain ⟨hf_w, hg_w⟩ := hN_of ⟨w, hws_fin⟩ n hnw
  have hd_zw : dist z w < δ := Metric.mem_ball.mp hzw
  have hL_lt : (L : ℝ) * dist z w ≤ η / 4 := by
    have h1 : (L : ℝ) * dist z w ≤ ((L : ℝ) + 1) * δ :=
      mul_le_mul (by linarith) hd_zw.le dist_nonneg (by positivity)
    have h2 : ((L : ℝ) + 1) * δ = η / 4 := by
      dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < (L : ℝ) + 1).ne']
    linarith
  have h1 : dist (f n z) (f n w) ≤ η / 4 := ((hf_lip n).dist_le_mul z w).trans hL_lt
  have h2 : dist (g n w) (g n z) ≤ η / 4 :=
    ((hg_lip n).dist_le_mul w z).trans (by rw [dist_comm w z]; exact hL_lt)
  have htri1 := dist_triangle (f n z) (f n w) (g n z)
  have htri2 := dist_triangle (f n w) (hlim w) (g n z)
  have htri3 := dist_triangle (hlim w) (g n w) (g n z)
  rw [dist_comm (hlim w) (g n w)] at htri3
  linarith
/-- Two unit vectors in `ℝ²` orthogonal to the same unit vector `e₁` are equal or opposite. -/
lemma sphereVec2_eq_or_neg_of_orth {e₀ e₁ w : SphereVec 2}
    (h01 : inner ℝ e₀.1 e₁.1 = 0) (hw1 : inner ℝ w.1 e₁.1 = 0) :
    w.1 = e₀.1 ∨ w.1 = -e₀.1 := by
  have he₀_sq : (e₀.1 0) ^ 2 + (e₀.1 1) ^ 2 = 1 := by
    have := congrArg (· ^ 2) e₀.2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
  have he₁_sq : (e₁.1 0) ^ 2 + (e₁.1 1) ^ 2 = 1 := by
    have := congrArg (· ^ 2) e₁.2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
  have hw_sq : (w.1 0) ^ 2 + (w.1 1) ^ 2 = 1 := by
    have := congrArg (· ^ 2) w.2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
  have h01' : e₀.1 0 * e₁.1 0 + e₀.1 1 * e₁.1 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h01; simpa [mul_comm] using h01
  have hw1' : w.1 0 * e₁.1 0 + w.1 1 * e₁.1 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hw1; simpa [mul_comm] using hw1
  have hcross : w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1 = 0 := by
    have h1 : (w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) * e₁.1 0 =
        w.1 1 * (e₀.1 0 * e₁.1 0 + e₀.1 1 * e₁.1 1) - e₀.1 1 * (w.1 0 * e₁.1 0 + w.1 1 * e₁.1 1) := by ring
    have h2 : (w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) * e₁.1 1 =
        e₀.1 0 * (w.1 0 * e₁.1 0 + w.1 1 * e₁.1 1) - w.1 0 * (e₀.1 0 * e₁.1 0 + e₀.1 1 * e₁.1 1) := by ring
    rw [h01', hw1'] at h1 h2
    have hsq : (w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) ^ 2 * ((e₁.1 0) ^ 2 + (e₁.1 1) ^ 2) = 0 := by
      have : (w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) ^ 2 * ((e₁.1 0) ^ 2 + (e₁.1 1) ^ 2) =
          ((w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) * e₁.1 0) ^ 2 +
          ((w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) * e₁.1 1) ^ 2 := by ring
      rw [this, show (w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) * e₁.1 0 = 0 by linarith,
          show (w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) * e₁.1 1 = 0 by linarith]
      ring
    rw [he₁_sq, mul_one] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hdot_sq : (w.1 0 * e₀.1 0 + w.1 1 * e₀.1 1) ^ 2 = 1 := by
    have : (w.1 0 * e₀.1 0 + w.1 1 * e₀.1 1) ^ 2 + (w.1 1 * e₀.1 0 - w.1 0 * e₀.1 1) ^ 2 =
        ((w.1 0) ^ 2 + (w.1 1) ^ 2) * ((e₀.1 0) ^ 2 + (e₀.1 1) ^ 2) := by ring
    nlinarith
  rcases sq_eq_one_iff.mp hdot_sq with hd1 | hdm1
  · left
    have hsq0 : (w.1 0 - e₀.1 0) ^ 2 + (w.1 1 - e₀.1 1) ^ 2 = 0 := by
      calc (w.1 0 - e₀.1 0) ^ 2 + (w.1 1 - e₀.1 1) ^ 2
          = ((w.1 0) ^ 2 + (w.1 1) ^ 2) + ((e₀.1 0) ^ 2 + (e₀.1 1) ^ 2) -
            2 * (w.1 0 * e₀.1 0 + w.1 1 * e₀.1 1) := by ring
        _ = 0 := by rw [hw_sq, he₀_sq, hd1]; ring
    have hz0 : w.1 0 - e₀.1 0 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (w.1 0 - e₀.1 0), sq_nonneg (w.1 1 - e₀.1 1)])
    have hz1 : w.1 1 - e₀.1 1 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (w.1 0 - e₀.1 0), sq_nonneg (w.1 1 - e₀.1 1)])
    ext i; fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  · right
    have hsq0 : (w.1 0 + e₀.1 0) ^ 2 + (w.1 1 + e₀.1 1) ^ 2 = 0 := by
      calc (w.1 0 + e₀.1 0) ^ 2 + (w.1 1 + e₀.1 1) ^ 2
          = ((w.1 0) ^ 2 + (w.1 1) ^ 2) + ((e₀.1 0) ^ 2 + (e₀.1 1) ^ 2) +
            2 * (w.1 0 * e₀.1 0 + w.1 1 * e₀.1 1) := by ring
        _ = 0 := by rw [hw_sq, he₀_sq, hdm1]; ring
    have hz0 : w.1 0 + e₀.1 0 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (w.1 0 + e₀.1 0), sq_nonneg (w.1 1 + e₀.1 1)])
    have hz1 : w.1 1 + e₀.1 1 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (w.1 0 + e₀.1 0), sq_nonneg (w.1 1 + e₀.1 1)])
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.neg_apply]; linarith
    · simp only [Fin.mk_one, PiLp.neg_apply]; linarith
/-- Orthonormal basis decomposition in `ℝ²` along two orthogonal unit vectors. -/
lemma sphereVec2_onb_decomp {w₀ w₁ : SphereVec 2} (horth : inner ℝ w₀.1 w₁.1 = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = (inner ℝ v w₀.1) • w₀.1 + (inner ℝ v w₁.1) • w₁.1 := by
  have h0sq : (w₀.1 0) ^ 2 + (w₀.1 1) ^ 2 = 1 := by
    have := congrArg (· ^ 2) w₀.2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
  have h1sq : (w₁.1 0) ^ 2 + (w₁.1 1) ^ 2 = 1 := by
    have := congrArg (· ^ 2) w₁.2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
  have h01 : w₀.1 0 * w₁.1 0 + w₀.1 1 * w₁.1 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at horth; simpa [mul_comm] using horth
  have hdet_sq : (w₀.1 0 * w₁.1 1 - w₀.1 1 * w₁.1 0) ^ 2 = 1 := by
    have : (w₀.1 0 * w₁.1 1 - w₀.1 1 * w₁.1 0) ^ 2 + (w₀.1 0 * w₁.1 0 + w₀.1 1 * w₁.1 1) ^ 2 =
        ((w₀.1 0) ^ 2 + (w₀.1 1) ^ 2) * ((w₁.1 0) ^ 2 + (w₁.1 1) ^ 2) := by ring
    nlinarith
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdetm1
  · have hrel_sq : (w₁.1 0 + w₀.1 1) ^ 2 + (w₁.1 1 - w₀.1 0) ^ 2 = 0 := by nlinarith
    have hc0 : w₁.1 0 = -w₀.1 1 := by nlinarith [sq_nonneg (w₁.1 0 + w₀.1 1), sq_nonneg (w₁.1 1 - w₀.1 0)]
    have hc1 : w₁.1 1 = w₀.1 0 := by nlinarith [sq_nonneg (w₁.1 0 + w₀.1 1), sq_nonneg (w₁.1 1 - w₀.1 0)]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      rw [hc0, hc1]
      calc v.ofLp 0 = ((w₀.1 0) ^ 2 + (w₀.1 1) ^ 2) * v.ofLp 0 := by rw [h0sq, one_mul]
        _ = _ := by ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      rw [hc0, hc1]
      calc v.ofLp 1 = ((w₀.1 0) ^ 2 + (w₀.1 1) ^ 2) * v.ofLp 1 := by rw [h0sq, one_mul]
        _ = _ := by ring
  · have hrel_sq : (w₁.1 0 - w₀.1 1) ^ 2 + (w₁.1 1 + w₀.1 0) ^ 2 = 0 := by nlinarith
    have hc0 : w₁.1 0 = w₀.1 1 := by nlinarith [sq_nonneg (w₁.1 0 - w₀.1 1), sq_nonneg (w₁.1 1 + w₀.1 0)]
    have hc1 : w₁.1 1 = -w₀.1 0 := by nlinarith [sq_nonneg (w₁.1 0 - w₀.1 1), sq_nonneg (w₁.1 1 + w₀.1 0)]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      rw [hc0, hc1]
      calc v.ofLp 0 = ((w₀.1 0) ^ 2 + (w₀.1 1) ^ 2) * v.ofLp 0 := by rw [h0sq, one_mul]
        _ = _ := by ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      rw [hc0, hc1]
      calc v.ofLp 1 = ((w₀.1 0) ^ 2 + (w₀.1 1) ^ 2) * v.ofLp 1 := by rw [h0sq, one_mul]
        _ = _ := by ring
/-- Euclidean distance between two unit vectors on `S¹` is at most their spherical distance. -/
lemma sphereVec_dist_le_sphereDist {d : ℕ} (u v : SphereVec d) :
    dist u.1 v.1 ≤ sphereDist u v := by
  have habs := abs_real_inner_le_norm u.1 v.1
  rw [u.2, v.2, mul_one] at habs
  have hcos : Real.cos (sphereDist u v) = inner ℝ u.1 v.1 :=
    Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
  have h0 : 0 ≤ sphereDist u v := Real.arccos_nonneg _
  have hpi : sphereDist u v ≤ Real.pi := Real.arccos_le_pi _
  have hdist_sq : dist u.1 v.1 ^ 2 = 4 * Real.sin (sphereDist u v / 2) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, u.2, v.2, ← hcos]
    have hdouble := Real.cos_two_mul (sphereDist u v / 2)
    have h2m : 2 * (sphereDist u v / 2) = sphereDist u v := by ring
    rw [h2m] at hdouble
    have hsq := Real.cos_sq_add_sin_sq (sphereDist u v / 2)
    nlinarith
  have hsin_le : Real.sin (sphereDist u v / 2) ≤ sphereDist u v / 2 :=
    Real.sin_le (by linarith)
  have hsin_nn : 0 ≤ Real.sin (sphereDist u v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq_le : dist u.1 v.1 ^ 2 ≤ sphereDist u v ^ 2 := by
    rw [hdist_sq]; nlinarith
  nlinarith [dist_nonneg (x := u.1) (y := v.1)]
/-- Step 3b of `prop:rt_half_plane`: homotopy contradiction ruling out `∂H̃ ∩ ∂F̃ ≠ ∂h̃`. -/
lemma rt_half_plane_step3b {X : Type} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (inp : RankTwoPublishedInputs)
    (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (e₀ w_pos : SphereVec 2)
    (t_l : ℕ → ℝ) (γ_l : ℕ → (X ≃ᵢ X)) (φ : ℕ → ℕ)
    (w₀ w₁ : ℕ → SphereVec 2)
    (hw₀_lim : Tendsto (fun k => (w₀ k).1) atTop (nhds w_pos.1))
    (hw₁_lim : Tendsto (fun k => (w₁ k).1) atTop (nhds (-w_pos.1)))
    (Ψ_of : ℕ → X → HalfPlane → X)
    (hΨ_rad : ∀ l z, dist (F (v₀ + t_l l • e₀.1)) (Ψ_of l (F (v₀ + t_l l • e₀.1)) z) = ‖z.1‖)
    (hΨ_lip2 : ∀ l, LipschitzWith 2 (fun z => γ_l l (Ψ_of l (F (v₀ + t_l l • e₀.1)) z)))
    (hΨ_bdy_pos : ∀ k (r : ℝ), 0 ≤ r →
      Ψ_of (φ k) (F (v₀ + t_l (φ k) • e₀.1)) ⟨EuclideanSpace.single 0 r, by simp [EuclideanSpace.single]⟩ =
        F (v₀ + t_l (φ k) • e₀.1 + r • (w₀ k).1))
    (hΨ_bdy_neg : ∀ k (r : ℝ), 0 ≤ r →
      Ψ_of (φ k) (F (v₀ + t_l (φ k) • e₀.1)) ⟨EuclideanSpace.single 0 (-r), by simp [EuclideanSpace.single]⟩ =
        F (v₀ + t_l (φ k) • e₀.1 + r • (w₁ k).1))
    (F_tilde : EuclideanSpace ℝ (Fin 2) → X) (hF_tilde_flat : IsFlat 2 F_tilde)
    (Ψ_inf : HalfPlane → X) (hΨ_inf_flat : IsFlatHalfPlane Ψ_inf)
    (hF_lim : ∀ w : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun k => γ_l (φ k) (F (v₀ + t_l (φ k) • e₀.1 + w))) atTop (nhds (F_tilde w)))
    (hΨ_lim : ∀ z : HalfPlane,
      Tendsto (fun k => γ_l (φ k) (Ψ_of (φ k) (F (v₀ + t_l (φ k) • e₀.1)) z)) atTop (nhds (Ψ_inf z)))
    (hΨ_inf_rad : ∀ z : HalfPlane, dist (F_tilde 0) (Ψ_inf z) = ‖z.1‖)
    (hΨ_inf_bdy : ∀ s : ℝ,
      Ψ_inf ⟨EuclideanSpace.single 0 s, by simp [EuclideanSpace.single]⟩ = F_tilde (s • w_pos.1))
    (c₀ a' : ℝ) (hc₀_pos : 0 < c₀) (ha'_pos : 0 < a')
    (hfill_lb : ∀ (l : ℕ) (r : ℝ), a' < r → ∀ (Φ_F : HalfPlane → X),
      (∀ z : HalfPlane, Φ_F z ∈ Set.range F) →
      let _ : MeasurableSpace X := borel X
      have _ : BorelSpace X := ⟨rfl⟩
      ENNReal.ofReal (c₀ / 4) ≤
        fillingDensity (F (v₀ + t_l l • e₀.1)) r
          (currentSub (halfPlaneCurrent Φ_F) (halfPlaneCurrent (Ψ_of l (F (v₀ + t_l l • e₀.1)))))) :
    ∀ (φ₀ : ℝ) (hφ₀0 : 0 < φ₀) (hφ₀pi : φ₀ < Real.pi),
      ¬ ∃ (w_q : SphereVec 2) (C : ℝ), ∀ r : NNReal,
        dist (Ψ_inf ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos φ₀, r * Real.sin φ₀],
          by change 0 ≤ (r : ℝ) * Real.sin φ₀
             exact mul_nonneg r.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ₀0.le hφ₀pi.le)⟩)
          (F_tilde ((r : ℝ) • w_q.1)) ≤ C := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let p_l : ℕ → X := fun l => F (v₀ + t_l l • e₀.1)
  let F_l : ℕ → EuclideanSpace ℝ (Fin 2) → X := fun l w => γ_l l (F (v₀ + t_l l • e₀.1 + w))
  let Ψ_l : ℕ → HalfPlane → X := fun l z => γ_l l (Ψ_of l (p_l l) z)
  have hF_l_flat : ∀ l, IsFlat 2 (F_l l) := fun l =>
    Isometry.of_dist_eq fun u w => by
      dsimp only [F_l]; rw [(γ_l l).isometry.dist_eq, hF.dist_eq, dist_eq_norm, dist_eq_norm]
      have : (v₀ + t_l l • e₀.1 + u) - (v₀ + t_l l • e₀.1 + w) = u - w := by abel
      rw [this]
  let p_inf : X := F_tilde 0
  let ray_tilde_pos : GeodesicRay p_inf :=
    { toFun := fun t => F_tilde ((t : ℝ) • w_pos.1)
      map_zero' := by simp [p_inf]
      dist_eq := fun r₁ r₂ => by
        rw [hF_tilde_flat.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, w_pos.2, mul_one] }
  rintro φ₀ hφ₀0 hφ₀pi ⟨w_q, C_q, hC_q⟩
  have hsin_pos : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi hφ₀0 hφ₀pi
  let ρ_q : GeodesicRay p_inf :=
    { toFun := fun r => Ψ_inf ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos φ₀, r * Real.sin φ₀],
        by change 0 ≤ (r : ℝ) * Real.sin φ₀; exact mul_nonneg r.coe_nonneg hsin_pos.le⟩
      map_zero' := by
        have := hΨ_inf_rad ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos φ₀, (0 : ℝ) * Real.sin φ₀], by simp⟩
        have hn0 : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos φ₀, (0 : ℝ) * Real.sin φ₀]‖ = 0 := by
          rw [norm_eq_zero]; ext i; fin_cases i <;> simp
        rw [hn0, dist_eq_zero] at this; exact this.symm
      dist_eq := fun r₁ r₂ => by
        rw [hΨ_inf_flat.dist_eq]
        change dist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r₁ : ℝ) * Real.cos φ₀, (r₁ : ℝ) * Real.sin φ₀])
          ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r₂ : ℝ) * Real.cos φ₀, (r₂ : ℝ) * Real.sin φ₀]) = _
        have hsq : dist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r₁ : ℝ) * Real.cos φ₀, (r₁ : ℝ) * Real.sin φ₀])
            ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r₂ : ℝ) * Real.cos φ₀, (r₂ : ℝ) * Real.sin φ₀]) ^ 2 =
            ((r₁ : ℝ) - (r₂ : ℝ)) ^ 2 := by
          rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
          simp only [Real.dist_eq, sq_abs, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hcs := Real.cos_sq_add_sin_sq φ₀
          nlinarith
        nlinarith [dist_nonneg (x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r₁ : ℝ) * Real.cos φ₀, (r₁ : ℝ) * Real.sin φ₀])
          (y := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(r₂ : ℝ) * Real.cos φ₀, (r₂ : ℝ) * Real.sin φ₀]),
          abs_nonneg ((r₁ : ℝ) - (r₂ : ℝ)), sq_abs ((r₁ : ℝ) - (r₂ : ℝ))] }
  let ρ_Fq : GeodesicRay p_inf :=
    { toFun := fun r => F_tilde ((r : ℝ) • w_q.1)
      map_zero' := by simp [p_inf]
      dist_eq := fun r₁ r₂ => by
        rw [hF_tilde_flat.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, w_q.2, mul_one] }
  have hρq_eq : ρ_q = ρ_Fq := ray_eq_of_bdd_dist hcat ⟨C_q, hC_q⟩
  have hinner_wq : inner ℝ w_q.1 w_pos.1 = Real.cos φ₀ := by
    have hd1 : dist (ρ_q 1) (ray_tilde_pos 1) ^ 2 = 2 - 2 * Real.cos φ₀ := by
      have hbdy1 : ray_tilde_pos 1 = Ψ_inf ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.single]⟩ := by
        rw [hΨ_inf_bdy 1]; simp [ray_tilde_pos]
      rw [hbdy1, hΨ_inf_flat.dist_eq]
      change dist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 : ℝ) * Real.cos φ₀, (1 : ℝ) * Real.sin φ₀])
        (EuclideanSpace.single 0 1) ^ 2 = _
      rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
      have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp [EuclideanSpace.single]
      have hs1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp [EuclideanSpace.single]
      rw [hs0, hs1]
      simp only [Real.dist_eq, sq_abs, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, sub_zero]
      have hcs := Real.cos_sq_add_sin_sq φ₀
      nlinarith
    have hd2 : dist (ρ_Fq 1) (ray_tilde_pos 1) ^ 2 = 2 - 2 * inner ℝ w_q.1 w_pos.1 := by
      change dist (F_tilde ((1 : ℝ) • w_q.1)) (F_tilde ((1 : ℝ) • w_pos.1)) ^ 2 = _
      rw [one_smul, one_smul, hF_tilde_flat.dist_eq, dist_eq_norm, norm_sub_sq_real, w_q.2, w_pos.2]
      ring
    rw [hρq_eq] at hd1; linarith
  let w_perp_vec : EuclideanSpace ℝ (Fin 2) := (Real.sin φ₀)⁻¹ • (w_q.1 - Real.cos φ₀ • w_pos.1)
  have hw_perp_norm : ‖w_perp_vec‖ = 1 := by
    have hsq : ‖w_q.1 - Real.cos φ₀ • w_pos.1‖ ^ 2 = Real.sin φ₀ ^ 2 := by
      rw [norm_sub_sq_real, w_q.2, norm_smul, Real.norm_eq_abs, w_pos.2, mul_one, sq_abs,
          inner_smul_right, hinner_wq]
      have hcs := Real.cos_sq_add_sin_sq φ₀
      nlinarith
    have h1 : ‖w_q.1 - Real.cos φ₀ • w_pos.1‖ = Real.sin φ₀ := by
      nlinarith [norm_nonneg (w_q.1 - Real.cos φ₀ • w_pos.1)]
    dsimp only [w_perp_vec]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, h1, inv_mul_cancel₀ hsin_pos.ne']
  let w_perp : SphereVec 2 := ⟨w_perp_vec, hw_perp_norm⟩
  have hw_orth : inner ℝ w_pos.1 w_perp.1 = 0 := by
    change inner ℝ w_pos.1 ((Real.sin φ₀)⁻¹ • (w_q.1 - Real.cos φ₀ • w_pos.1)) = 0
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_comm w_q.1 w_pos.1,
        hinner_wq, real_inner_self_eq_norm_sq, w_pos.2]
    ring
  have hw_q_decomp : w_q.1 = Real.cos φ₀ • w_pos.1 + Real.sin φ₀ • w_perp.1 := by
    change w_q.1 = Real.cos φ₀ • w_pos.1 + Real.sin φ₀ • ((Real.sin φ₀)⁻¹ • (w_q.1 - Real.cos φ₀ • w_pos.1))
    rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]; abel
  let E_tilde : HalfPlane → X := fun z => F_tilde (z.1 0 • w_pos.1 + z.1 1 • w_perp.1)
  have hE_isom : Isometry E_tilde := by
    refine Isometry.of_dist_eq fun z₁ z₂ => ?_
    dsimp only [E_tilde]
    rw [hF_tilde_flat.dist_eq, dist_eq_norm]
    have hsub : (z₁.1 0 • w_pos.1 + z₁.1 1 • w_perp.1) - (z₂.1 0 • w_pos.1 + z₂.1 1 • w_perp.1) =
        (z₁.1 0 - z₂.1 0) • w_pos.1 + (z₁.1 1 - z₂.1 1) • w_perp.1 := by module
    have hsq : ‖(z₁.1 0 - z₂.1 0) • w_pos.1 + (z₁.1 1 - z₂.1 1) • w_perp.1‖ ^ 2 = dist z₁ z₂ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          w_pos.2, w_perp.2, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          hw_orth, mul_zero, mul_zero, mul_zero, add_zero]
      change _ = dist z₁.1 z₂.1 ^ 2
      rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs]
    rw [hsub]
    nlinarith [norm_nonneg ((z₁.1 0 - z₂.1 0) • w_pos.1 + (z₁.1 1 - z₂.1 1) • w_perp.1),
      dist_nonneg (x := z₁) (y := z₂)]
  have hΨ_eq_E : ∀ z : HalfPlane, Ψ_inf z = E_tilde z := by
    intro z
    by_cases hy0 : z.1 1 = 0
    · have hz_bdy : z = ⟨EuclideanSpace.single 0 (z.1 0), by simp [EuclideanSpace.single]⟩ := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single, hy0]
      rw [hz_bdy, hΨ_inf_bdy]
      dsimp only [E_tilde]; simp [EuclideanSpace.single]
    · have hy_pos : 0 < z.1 1 := lt_of_le_of_ne z.2 (Ne.symm hy0)
      let r : ℝ := 2 * z.1 1 / Real.sin φ₀
      have hr_pos : 0 < r := div_pos (by linarith) hsin_pos
      let a_pt : HalfPlane :=
        ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos φ₀, r * Real.sin φ₀], by
          change 0 ≤ r * Real.sin φ₀; exact mul_nonneg hr_pos.le hsin_pos.le⟩
      let s₀ : ℝ := 2 * z.1 0 - r * Real.cos φ₀
      let b_pt : HalfPlane := ⟨EuclideanSpace.single 0 s₀, by simp [EuclideanSpace.single]⟩
      have hmid_vec : (1 / 2 : ℝ) • a_pt.1 + (1 / 2 : ℝ) • b_pt.1 = z.1 := by
        have hb0 : b_pt.1 0 = s₀ := by simp [b_pt, EuclideanSpace.single]
        have hb1 : b_pt.1 1 = 0 := by simp [b_pt, EuclideanSpace.single]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, a_pt,
            WithLp.equiv_symm_apply, Matrix.cons_val_zero, s₀]; ring
        · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1, a_pt,
            WithLp.equiv_symm_apply, Matrix.cons_val_one, mul_zero, add_zero]
          dsimp only [r]; field_simp [hsin_pos.ne']; rfl
      have hagree_a : Ψ_inf a_pt = E_tilde a_pt := by
        have h1 := congrArg (fun ρ : GeodesicRay p_inf => ρ ⟨r, hr_pos.le⟩) hρq_eq
        change Ψ_inf a_pt = F_tilde (r • w_q.1) at h1
        rw [h1, hw_q_decomp, smul_add, smul_smul, smul_smul]
        rfl
      have hagree_b : Ψ_inf b_pt = E_tilde b_pt := by
        rw [hΨ_inf_bdy s₀]
        dsimp only [E_tilde, b_pt]
        have hb0 : (EuclideanSpace.single (0 : Fin 2) s₀) 0 = s₀ := by simp [EuclideanSpace.single]
        have hb1 : (EuclideanSpace.single (0 : Fin 2) s₀) 1 = 0 := by simp [EuclideanSpace.single]
        rw [hb0, hb1, zero_smul, add_zero]
      let seg_pt : ℝ → HalfPlane := fun s =>
        let u := max 0 (min 1 s)
        ⟨(1 - u) • a_pt.1 + u • b_pt.1, by
          have hu0 : 0 ≤ u := le_max_left _ _
          have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg (by linarith) a_pt.2) (mul_nonneg hu0 b_pt.2)⟩
      have hseg_pt_0 : seg_pt 0 = a_pt := by apply Subtype.ext; simp [seg_pt]
      have hseg_pt_1 : seg_pt 1 = b_pt := by apply Subtype.ext; simp [seg_pt]
      have hseg_pt_half : seg_pt (1 / 2) = z := by
        apply Subtype.ext
        have hu : max (0 : ℝ) (min 1 (1 / 2)) = 1 / 2 := by norm_num
        change (1 - max (0 : ℝ) (min 1 (1 / 2))) • a_pt.1 + max (0 : ℝ) (min 1 (1 / 2)) • b_pt.1 = z.1
        rw [hu]; norm_num; exact hmid_vec
      have hseg_dist : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
          dist (seg_pt s₁) (seg_pt s₂) = |s₁ - s₂| * dist a_pt b_pt := by
        intro s₁ hs₁ s₂ hs₂
        have hu1 : max (0 : ℝ) (min 1 s₁) = s₁ := by rw [min_eq_right hs₁.2, max_eq_right hs₁.1]
        have hu2 : max (0 : ℝ) (min 1 s₂) = s₂ := by rw [min_eq_right hs₂.2, max_eq_right hs₂.1]
        change dist ((1 - max 0 (min 1 s₁)) • a_pt.1 + max 0 (min 1 s₁) • b_pt.1)
          ((1 - max 0 (min 1 s₂)) • a_pt.1 + max 0 (min 1 s₂) • b_pt.1) = |s₁ - s₂| * dist a_pt.1 b_pt.1
        rw [hu1, hu2, dist_eq_norm, dist_eq_norm]
        have hdiff : ((1 - s₁) • a_pt.1 + s₁ • b_pt.1) - ((1 - s₂) • a_pt.1 + s₂ • b_pt.1) =
            (s₁ - s₂) • (b_pt.1 - a_pt.1) := by module
        rw [hdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev]
      have hγ₁ : IsGeodesicSegment (Ψ_inf a_pt) (Ψ_inf b_pt) (fun s => Ψ_inf (seg_pt s)) :=
        ⟨by dsimp only; rw [hseg_pt_0], by dsimp only; rw [hseg_pt_1], fun s₁ hs₁ s₂ hs₂ => by
          rw [hΨ_inf_flat.dist_eq, hΨ_inf_flat.dist_eq]; exact hseg_dist s₁ hs₁ s₂ hs₂⟩
      have hγ₂ : IsGeodesicSegment (Ψ_inf a_pt) (Ψ_inf b_pt) (fun s => E_tilde (seg_pt s)) :=
        ⟨by dsimp only; rw [hseg_pt_0, hagree_a], by dsimp only; rw [hseg_pt_1, hagree_b], fun s₁ hs₁ s₂ hs₂ => by
          rw [hE_isom.dist_eq, hagree_a, hagree_b, hE_isom.dist_eq]; exact hseg_dist s₁ hs₁ s₂ hs₂⟩
      have hcat_mid := hcat.2 (Ψ_inf a_pt) (Ψ_inf b_pt) (Ψ_inf b_pt) _ _ hγ₁ hγ₂
        (1 / 2) (by constructor <;> norm_num) (1 / 2) (by constructor <;> norm_num)
      rw [hseg_pt_half, dist_self] at hcat_mid
      have hd0 : dist (Ψ_inf z) (E_tilde z) = 0 := by
        nlinarith [dist_nonneg (x := Ψ_inf z) (y := E_tilde z)]
      exact dist_eq_zero.mp hd0
  let θ₀_seq : ℕ → ℝ := fun k => Real.arcsin (inner ℝ (w₀ k).1 w_perp.1)
  let θ₁_seq : ℕ → ℝ := fun k => Real.pi - Real.arcsin (inner ℝ (w₁ k).1 w_perp.1)
  have hθ₀_lim : Tendsto θ₀_seq atTop (nhds 0) := by
    have h1 : Tendsto (fun k => inner ℝ (w₀ k).1 w_perp.1) atTop (nhds 0) := by
      have := Filter.Tendsto.inner (𝕜 := ℝ) hw₀_lim (tendsto_const_nhds (x := w_perp.1))
      rwa [hw_orth] at this
    simpa [θ₀_seq, Real.arcsin_zero, Function.comp_def] using Real.continuous_arcsin.continuousAt.tendsto.comp h1
  have hθ₁_lim : Tendsto θ₁_seq atTop (nhds Real.pi) := by
    have h1 : Tendsto (fun k => inner ℝ (w₁ k).1 w_perp.1) atTop (nhds 0) := by
      have := Filter.Tendsto.inner (𝕜 := ℝ) hw₁_lim (tendsto_const_nhds (x := w_perp.1))
      rwa [inner_neg_left, hw_orth, neg_zero] at this
    simpa [θ₁_seq, Real.arcsin_zero, Function.comp_def] using
      tendsto_const_nhds.sub (Real.continuous_arcsin.continuousAt.tendsto.comp h1)
  have hev_k_good : ∀ᶠ k in atTop,
      0 < inner ℝ (w₀ k).1 w_pos.1 ∧
      inner ℝ (w₁ k).1 w_pos.1 < 0 ∧
      |θ₁_seq k - θ₀_seq k| ≤ 2 * Real.pi := by
    have h1 : ∀ᶠ k in atTop, 0 < inner ℝ (w₀ k).1 w_pos.1 := by
      have hlim : Tendsto (fun k => inner ℝ (w₀ k).1 w_pos.1) atTop (nhds 1) := by
        have := Filter.Tendsto.inner (𝕜 := ℝ) hw₀_lim (tendsto_const_nhds (x := w_pos.1))
        rwa [real_inner_self_eq_norm_sq, w_pos.2, one_pow] at this
      exact hlim.eventually (Ioi_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ k in atTop, inner ℝ (w₁ k).1 w_pos.1 < 0 := by
      have hlim : Tendsto (fun k => inner ℝ (w₁ k).1 w_pos.1) atTop (nhds (-1)) := by
        have := Filter.Tendsto.inner (𝕜 := ℝ) hw₁_lim (tendsto_const_nhds (x := w_pos.1))
        rwa [inner_neg_left, real_inner_self_eq_norm_sq, w_pos.2, one_pow] at this
      exact hlim.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    have h3 : ∀ᶠ k in atTop, |θ₁_seq k - θ₀_seq k| ≤ 2 * Real.pi := by
      have hlim : Tendsto (fun k => |θ₁_seq k - θ₀_seq k|) atTop (nhds Real.pi) := by
        simpa [abs_of_pos Real.pi_pos] using (hθ₁_lim.sub hθ₀_lim).abs
      exact (hlim.eventually (Iio_mem_nhds (by linarith [Real.pi_pos]))).mono fun _ h => h.le
    exact h1.and (h2.and h3)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev_k_good
  let Φ_sec : ℕ → HalfPlane → X := fun k z =>
    let ϑ := θ₀_seq k + (polarAngle z / Real.pi) * (θ₁_seq k - θ₀_seq k)
    F (v₀ + t_l (φ k) • e₀.1 + ‖z.1‖ • (Real.cos ϑ • w_pos.1 + Real.sin ϑ • w_perp.1))
  let Φ_shift : ℕ → HalfPlane → X := fun k z => γ_l (φ k) (Φ_sec k z)
  have hΦ_shift_lim : ∀ z : HalfPlane, Tendsto (fun k => Φ_shift k z) atTop (nhds (Ψ_inf z)) := by
    intro z
    rw [hΨ_eq_E z]
    let vec_lim : EuclideanSpace ℝ (Fin 2) := z.1 0 • w_pos.1 + z.1 1 • w_perp.1
    have hvec_eq : vec_lim = ‖z.1‖ • (Real.cos (polarAngle z) • w_pos.1 + Real.sin (polarAngle z) • w_perp.1) := by
      obtain ⟨hx, hy⟩ := halfPlane_polar_coords z
      dsimp only [vec_lim]; rw [hx, hy]; module
    let ϑ_seq : ℕ → ℝ := fun k => θ₀_seq k + (polarAngle z / Real.pi) * (θ₁_seq k - θ₀_seq k)
    have hϑ_lim : Tendsto ϑ_seq atTop (nhds (polarAngle z)) := by
      have h1 := hθ₀_lim.add ((tendsto_const_nhds (x := polarAngle z / Real.pi)).mul (hθ₁_lim.sub hθ₀_lim))
      have hval : 0 + polarAngle z / Real.pi * (Real.pi - 0) = polarAngle z := by
        rw [zero_add, sub_zero, div_mul_cancel₀ _ Real.pi_pos.ne']
      rwa [hval] at h1
    let v_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k =>
      ‖z.1‖ • (Real.cos (ϑ_seq k) • w_pos.1 + Real.sin (ϑ_seq k) • w_perp.1)
    have hv_lim : Tendsto v_seq atTop (nhds vec_lim) := by
      rw [hvec_eq]
      exact tendsto_const_nhds.smul
        (((Real.continuous_cos.continuousAt.tendsto.comp hϑ_lim).smul tendsto_const_nhds).add
          ((Real.continuous_sin.continuousAt.tendsto.comp hϑ_lim).smul tendsto_const_nhds))
    have hF_base := hF_lim vec_lim
    rw [Metric.tendsto_nhds] at hF_base hv_lim ⊢
    intro ε hε
    filter_upwards [hF_base (ε / 2) (half_pos hε), hv_lim (ε / 2) (half_pos hε)] with k hkF hkv
    have hΦ_eq_Fl : Φ_shift k z = F_l (φ k) (v_seq k) := rfl
    rw [hΦ_eq_Fl]
    have h1 : dist (F_l (φ k) (v_seq k)) (F_l (φ k) vec_lim) < ε / 2 := by
      rw [(hF_l_flat (φ k)).dist_eq]; exact hkv
    linarith [dist_triangle (F_l (φ k) (v_seq k)) (F_l (φ k) vec_lim) (E_tilde z)]
  let R : ℝ := a' + 1
  have hR_gt : a' < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := ha'_pos.trans hR_gt
  let η : ℝ := min (R / 2) (c₀ * R / (200 * Real.pi))
  have hη_pos : 0 < η := lt_min (half_pos hR_pos) (by positivity)
  let D_ball : Set HalfPlane := {z : HalfPlane | ‖z.1‖ ≤ 2 * R}
  have hD_ball_comp : IsCompact D_ball := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val '' D_ball = {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ ‖v‖ ≤ 2 * R} := by
      ext v; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨hv1, hvn⟩; exact ⟨⟨v, hv1⟩, hvn, rfl⟩
    rw [himg]
    have hcl : IsClosed {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ ‖v‖ ≤ 2 * R} :=
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).inter
        (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)).of_isClosed_subset hcl
      fun v hv => by simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
  have hΦ_lip2 : ∀ k ≥ K₁, LipschitzWith 2 (Φ_shift k) := by
    intro k hk
    have hsec := exists_sectorParamMap F hF (v₀ + t_l (φ k) • e₀.1) w_pos w_perp hw_orth (θ₀_seq k) (θ₁_seq k)
    have hK_le2 : Real.toNNReal (max 1 (|θ₁_seq k - θ₀_seq k| / Real.pi)) ≤ 2 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_ofNat]
      exact max_le (by norm_num) ((div_le_iff₀ Real.pi_pos).mpr (by linarith [(hK₁ k hk).2.2]))
    have h1 := (γ_l (φ k)).isometry.lipschitzWith.comp hsec.2.2.1
    rw [one_mul] at h1
    exact h1.weaken hK_le2
  obtain ⟨N_unif, hN_unif⟩ := eventually_uniform_dist_le_of_lipschitz hD_ball_comp 2
    (fun n => Ψ_l (φ (n + K₁))) (fun n => Φ_shift (n + K₁)) Ψ_inf
    (fun n => hΨ_lip2 (φ (n + K₁))) (fun n => hΦ_lip2 (n + K₁) (Nat.le_add_left K₁ n))
    (fun z _ => (hΨ_lim z).comp (tendsto_add_atTop_nat K₁))
    (fun z _ => (hΦ_shift_lim z).comp (tendsto_add_atTop_nat K₁)) hη_pos
  let k₀ : ℕ := N_unif + K₁
  have hk₀_ge : K₁ ≤ k₀ := Nat.le_add_left K₁ N_unif
  have hdist_η : ∀ z : HalfPlane, ‖z.1‖ ≤ 2 * R → dist (Ψ_l (φ k₀) z) (Φ_shift k₀ z) ≤ η :=
    fun z hz => hN_unif N_unif le_rfl z hz
  have hsec_k₀ := exists_sectorParamMap F hF (v₀ + t_l (φ k₀) • e₀.1) w_pos w_perp hw_orth (θ₀_seq k₀) (θ₁_seq k₀)
  have hagree_bdy : ∀ z : HalfPlane, z.1 1 = 0 → Φ_shift k₀ z = Ψ_l (φ k₀) z := by
    intro z hz1
    obtain ⟨hw0_pos_w, hw1_neg_w, _⟩ := hK₁ k₀ hk₀_ge
    have hcos0_eq : Real.cos (θ₀_seq k₀) = inner ℝ (w₀ k₀).1 w_pos.1 := by
      have hsq : inner ℝ (w₀ k₀).1 w_pos.1 ^ 2 + inner ℝ (w₀ k₀).1 w_perp.1 ^ 2 = 1 := by
        have hdec := sphereVec2_onb_decomp hw_orth (w₀ k₀).1
        have hnorm := congrArg (· ^ 2) (w₀ k₀).2
        conv_lhs at hnorm => rw [hdec]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            w_pos.2, w_perp.2, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
            hw_orth, mul_zero, mul_zero, mul_zero, add_zero] at hnorm
        linarith
      rw [Real.cos_arcsin]
      have : 1 - inner ℝ (w₀ k₀).1 w_perp.1 ^ 2 = inner ℝ (w₀ k₀).1 w_pos.1 ^ 2 := by linarith
      rw [this, Real.sqrt_sq hw0_pos_w.le]
    have hsin0_eq : Real.sin (θ₀_seq k₀) = inner ℝ (w₀ k₀).1 w_perp.1 := by
      dsimp only [θ₀_seq]
      have habs := abs_real_inner_le_norm (w₀ k₀).1 w_perp.1
      rw [(w₀ k₀).2, w_perp.2, mul_one] at habs
      exact Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2
    have hcos1_eq : Real.cos (θ₁_seq k₀) = inner ℝ (w₁ k₀).1 w_pos.1 := by
      have hsq : inner ℝ (w₁ k₀).1 w_pos.1 ^ 2 + inner ℝ (w₁ k₀).1 w_perp.1 ^ 2 = 1 := by
        have hdec := sphereVec2_onb_decomp hw_orth (w₁ k₀).1
        have hnorm := congrArg (· ^ 2) (w₁ k₀).2
        conv_lhs at hnorm => rw [hdec]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            w_pos.2, w_perp.2, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
            hw_orth, mul_zero, mul_zero, mul_zero, add_zero] at hnorm
        linarith
      dsimp only [θ₁_seq]
      rw [Real.cos_pi_sub, Real.cos_arcsin]
      have : 1 - inner ℝ (w₁ k₀).1 w_perp.1 ^ 2 = (-inner ℝ (w₁ k₀).1 w_pos.1) ^ 2 := by linarith
      rw [this, Real.sqrt_sq (by linarith), neg_neg]
    have hsin1_eq : Real.sin (θ₁_seq k₀) = inner ℝ (w₁ k₀).1 w_perp.1 := by
      dsimp only [θ₁_seq]
      rw [Real.sin_pi_sub]
      have habs := abs_real_inner_le_norm (w₁ k₀).1 w_perp.1
      rw [(w₁ k₀).2, w_perp.2, mul_one] at habs
      exact Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2
    have hvec0 : Real.cos (θ₀_seq k₀) • w_pos.1 + Real.sin (θ₀_seq k₀) • w_perp.1 = (w₀ k₀).1 := by
      rw [hcos0_eq, hsin0_eq]; exact (sphereVec2_onb_decomp hw_orth _).symm
    have hvec1 : Real.cos (θ₁_seq k₀) • w_pos.1 + Real.sin (θ₁_seq k₀) • w_perp.1 = (w₁ k₀).1 := by
      rw [hcos1_eq, hsin1_eq]; exact (sphereVec2_onb_decomp hw_orth _).symm
    rcases le_total 0 (z.1 0) with hx0 | hx0
    · have hz_eq : z = ⟨EuclideanSpace.single 0 (z.1 0), by simp [EuclideanSpace.single]⟩ := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single, hz1]
      rw [hz_eq]
      dsimp only [Φ_shift, Ψ_l, p_l]
      congr 1
      exact (hsec_k₀.2.2.2.1 (z.1 0) hx0).trans (by rw [hvec0, ← hΨ_bdy_pos k₀ (z.1 0) hx0])
    · have hz_eq : z = ⟨EuclideanSpace.single 0 (-(-z.1 0)), by simp [EuclideanSpace.single]⟩ := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single, hz1]
      rw [hz_eq]
      dsimp only [Φ_shift, Ψ_l, p_l]
      congr 1
      exact (hsec_k₀.2.2.2.2 (-z.1 0) (neg_nonneg.mpr hx0)).trans
        (by rw [hvec1, ← hΨ_bdy_neg k₀ (-z.1 0) (neg_nonneg.mpr hx0)])
  let H : ℝ → HalfPlane → X := fun t z => geoSeg hcat (Ψ_l (φ k₀) z) (Φ_shift k₀ z) t
  have hrad_f : ∀ z : HalfPlane, dist (γ_l (φ k₀) (p_l (φ k₀))) (Ψ_l (φ k₀) z) = ‖z.1‖ := fun z => by
    dsimp only [Ψ_l]; rw [(γ_l (φ k₀)).isometry.dist_eq]; exact hΨ_rad (φ k₀) z
  have hrad_g : ∀ z : HalfPlane, dist (γ_l (φ k₀) (p_l (φ k₀))) (Φ_shift k₀ z) = ‖z.1‖ := fun z => by
    dsimp only [Φ_shift]; rw [(γ_l (φ k₀)).isometry.dist_eq]; exact hsec_k₀.2.1 z
  obtain ⟨W, E, hW_int, hW_cs, hW_homotopy, hE_zero, hW_mass⟩ :=
    inp.kl20_currents.2.2.2.2.2.2 hcat (γ_l (φ k₀) (p_l (φ k₀))) R 2 η
      (Ψ_l (φ k₀)) (Φ_shift k₀) H hR_pos (by norm_num) hη_pos.le
      (fun z => (geoSeg_spec hcat _ _).1)
      (fun z => (geoSeg_spec hcat _ _).2.1)
      (fun t ht z₁ z₂ _ _ => by
        have hconv := cat0_dist_convex hcat (geoSeg_spec hcat (Ψ_l (φ k₀) z₁) (Φ_shift k₀ z₁))
          (geoSeg_spec hcat (Ψ_l (φ k₀) z₂) (Φ_shift k₀ z₂)) ht
        have h1 : dist (Ψ_l (φ k₀) z₁) (Ψ_l (φ k₀) z₂) ≤ 2 * dist z₁ z₂ := by
          simpa using (hΨ_lip2 (φ k₀)).dist_le_mul z₁ z₂
        have h2 : dist (Φ_shift k₀ z₁) (Φ_shift k₀ z₂) ≤ 2 * dist z₁ z₂ := by
          simpa using (hΦ_lip2 k₀ hk₀_ge).dist_le_mul z₁ z₂
        nlinarith [ht.1, ht.2])
      (fun z hz s hs t ht => by
        dsimp only [H]
        rw [(geoSeg_spec hcat _ _).2.2 s hs t ht, mul_comm]
        exact mul_le_mul_of_nonneg_right (hdist_η z hz) (abs_nonneg _))
      (fun z hz => ⟨by rw [hrad_f z]; linarith, by rw [hrad_g z]; linarith⟩)
  have hW_fill : ∀ b π, AdmissibleTuple b π →
      Function.support b ⊆ Metric.ball (γ_l (φ k₀) (p_l (φ k₀))) R →
      currentSub (halfPlaneCurrent (Φ_shift k₀)) (halfPlaneCurrent (Ψ_l (φ k₀))) b π =
        currentBoundarySucc W b π := by
    intro b π hadm hsupp
    have hE0 : E b π = 0 := by
      refine hE_zero b π hadm (fun t ht z hz hmov => ?_)
      rcases hz with ⟨hz1, _⟩ | hz_arc
      · exfalso
        obtain ⟨s, hs, hne⟩ := hmov
        apply hne
        dsimp only [H]
        have heq := (geoSeg_spec hcat (Ψ_l (φ k₀) z) (Φ_shift k₀ z)).2.2 s hs 0 ⟨le_rfl, zero_le_one⟩
        have hdist0 : dist (Ψ_l (φ k₀) z) (Φ_shift k₀ z) = 0 := by rw [hagree_bdy z hz1, dist_self]
        rw [hdist0, mul_zero] at heq
        exact dist_eq_zero.mp heq
      · by_contra hbne
        have hmem_ball : H t z ∈ Metric.ball (γ_l (φ k₀) (p_l (φ k₀))) R := hsupp (Function.mem_support.mpr hbne)
        have h1 : dist (Ψ_l (φ k₀) z) (H t z) ≤ η := by
          dsimp only [H]
          have hseg := (geoSeg_spec hcat (Ψ_l (φ k₀) z) (Φ_shift k₀ z)).2.2 0 ⟨le_rfl, zero_le_one⟩ t ht
          rw [(geoSeg_spec hcat _ _).1, zero_sub, abs_neg, abs_of_nonneg ht.1] at hseg
          rw [hseg]
          calc t * dist (Ψ_l (φ k₀) z) (Φ_shift k₀ z) ≤ 1 * η :=
                mul_le_mul ht.2 (hdist_η z hz_arc.le) dist_nonneg zero_le_one
            _ = η := one_mul η
        have htri := dist_triangle (γ_l (φ k₀) (p_l (φ k₀))) (H t z) (Ψ_l (φ k₀) z)
        rw [dist_comm (H t z), hrad_f z, hz_arc] at htri
        have hη_le : η ≤ R / 2 := min_le_left _ _
        have hdist_lt : dist (H t z) (γ_l (φ k₀) (p_l (φ k₀))) < R := Metric.mem_ball.mp hmem_ball
        rw [dist_comm] at hdist_lt
        linarith
    rw [hW_homotopy b π hadm hsupp, hE0, add_zero]
  let A_k₀ : MetricFunctional X 2 := currentSub (halfPlaneCurrent (Φ_sec k₀)) (halfPlaneCurrent (Ψ_of (φ k₀) (p_l (φ k₀))))
  have hpush_A : currentPushforward (γ_l (φ k₀)) A_k₀ =
      currentSub (halfPlaneCurrent (Φ_shift k₀)) (halfPlaneCurrent (Ψ_l (φ k₀))) := by
    ext b π
    dsimp only [A_k₀, currentSub, currentPushforward]
    have h1 := congrFun (congrFun (currentPushforward_isometryEquiv_halfPlaneCurrent (γ_l (φ k₀)) (Φ_sec k₀)) b) π
    have h2 := congrFun (congrFun (currentPushforward_isometryEquiv_halfPlaneCurrent (γ_l (φ k₀)) (Ψ_of (φ k₀) (p_l (φ k₀)))) b) π
    dsimp only [currentPushforward] at h1 h2
    rw [h1, h2]; rfl
  have hfd_ub : fillingDensity (p_l (φ k₀)) R A_k₀ ≤ ENNReal.ofReal (currentMass W / R ^ 3) := by
    rw [← fillingDensity_pushforward_isometry_eq (γ_l (φ k₀)).isometry (γ_l (φ k₀)).surjective (p_l (φ k₀)) hR_pos A_k₀, hpush_A]
    exact fillingDensity_le_of_filling hW_int hW_cs hW_fill
  have hfd_lb : ENNReal.ofReal (c₀ / 4) ≤ fillingDensity (p_l (φ k₀)) R A_k₀ :=
    hfill_lb (φ k₀) R hR_gt (Φ_sec k₀) hsec_k₀.1
  have hmass_lt : currentMass W / R ^ 3 < c₀ / 4 := by
    have h1 : currentMass W / R ^ 3 ≤ 24 * Real.pi * η / R := by
      have hW' : currentMass W ≤ 24 * Real.pi * η * R ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hW' (show 0 ≤ R ^ 3 by positivity)
      have hsimp : 24 * Real.pi * η * R ^ 2 / R ^ 3 = 24 * Real.pi * η / R := by
        field_simp [hR_pos.ne']
      linarith
    have hη_le2 : η ≤ c₀ * R / (200 * Real.pi) := min_le_right _ _
    have h2 : 24 * Real.pi * η / R ≤ 24 / 200 * c₀ := by
      have hmul := mul_le_mul_of_nonneg_left hη_le2 (show 0 ≤ 24 * Real.pi / R by positivity)
      have hl : 24 * Real.pi / R * η = 24 * Real.pi * η / R := by ring
      have hr : 24 * Real.pi / R * (c₀ * R / (200 * Real.pi)) = 24 / 200 * c₀ := by
        field_simp [hR_pos.ne', Real.pi_pos.ne']
      linarith
    linarith
  have hlt_enn : ENNReal.ofReal (currentMass W / R ^ 3) < ENNReal.ofReal (c₀ / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hmass_lt
  exact not_lt_of_ge (hfd_lb.trans hfd_ub) hlt_enn
/-- Proposition 2.13 (`prop:rt_half_plane`): Given a proper cocompact CAT(0) space `X` of flat
rank `≤ 2`, a hyperbolic isometry `g : X ≃ᵢ X` with axis `c` (`g (c t) = c (t + τ)`), a flat
plane `F ⊂ P(c)` with `c ⊂ N_a(F)` and ideal circle `σ = ∂F`, antipodal points
`ξ^+, ξ^- ∈ σ \ {g^+, g^-}`, and a sequence of Tits local geodesics `α_l` of lengths `L_l → π`
meeting `σ` only at their endpoints `α_l(0) → ξ^+`, `α_l(L_l) → ξ^-`, there exist a flat plane
`F̃ ⊂ P(c)` with `c ⊂ N_a(F̃)` and a flat half-plane `H̃ : ℍ → X` with boundary line `h̃ ⊂ F̃`
such that `∂H̃ ∩ ∂F̃ = ∂h̃` and the endpoints of `h̃` have the exact same Tits angles to `g^±`
as `ξ^±`. -/
theorem proposition_rt_half_plane {X : Type} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X)
    (hcocomp : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X)
    (hrank : HasFlatRankLE X 2)
    (inp : RankTwoPublishedInputs)
    (g : X ≃ᵢ X) (c : ℝ → X) (τ : ℝ) (hτ : 0 < τ) (hc : IsGeodesicLine c)
    (haxis : ∀ t : ℝ, g (c t) = c (t + τ))
    (o : X) (g_pos g_neg : GeodesicRay o) (hc_ends : LineHasEndpoints c g_pos g_neg)
    (P_c : Set X) (hPc_closed : IsClosed P_c)
    (hPc_inv : ∀ x ∈ P_c, g x ∈ P_c ∧ g.symm x ∈ P_c)
    (a : ℝ) (ha : 0 < a) (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F)
    (hF_P : Set.range F ⊆ P_c)
    (hc_near : ∀ t : ℝ, ∃ u : EuclideanSpace ℝ (Fin 2), dist (c t) (F u) ≤ a)
    (ξ_pos ξ_neg : GeodesicRay o)
    (hξp_σ : ∃ u : SphereVec 2, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u.1)) (ξ_pos t) ≤ C)
    (hξn_σ : ∃ u : SphereVec 2, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u.1)) (ξ_neg t) ≤ C)
    (hξ_anti : titsAngle ξ_pos ξ_neg = Real.pi)
    (hξp_ne : ξ_pos ≠ g_pos ∧ ξ_pos ≠ g_neg)
    (_hξn_ne : ξ_neg ≠ g_pos ∧ ξ_neg ≠ g_neg)
    (α : ℕ → ℝ → GeodesicRay o) (L : ℕ → ℝ)
    (hL_pos : ∀ l, 0 < L l) (hL_lim : Tendsto L atTop (nhds Real.pi))
    (hα_loc : ∀ l, IsTitsLocalGeodesic (L l) (α l))
    (hα_ends : ∀ l,
      (∃ u : SphereVec 2, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u.1)) (α l 0 t) ≤ C) ∧
      (∃ u : SphereVec 2, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u.1)) (α l (L l) t) ≤ C))
    (hα_int : ∀ l, ∀ t ∈ Set.Ioo (0 : ℝ) (L l),
      ¬ ∃ u : SphereVec 2, ∃ C : ℝ, ∀ s : NNReal, dist (F ((s : ℝ) • u.1)) (α l t s) ≤ C)
    (hα0_lim : Tendsto (fun l => titsAngle (α l 0) ξ_pos) atTop (nhds 0))
    (hαL_lim : Tendsto (fun l => titsAngle (α l (L l)) ξ_neg) atTop (nhds 0)) :
    ∃ (F_tilde : EuclideanSpace ℝ (Fin 2) → X) (H_tilde : HalfPlane → X)
      (u_tilde : SphereVec 2) (v_tilde : EuclideanSpace ℝ (Fin 2))
      (ξ_tilde_pos ξ_tilde_neg : GeodesicRay o),
      IsFlat 2 F_tilde ∧
      Set.range F_tilde ⊆ P_c ∧
      (∀ t : ℝ, ∃ u : EuclideanSpace ℝ (Fin 2), dist (c t) (F_tilde u) ≤ a) ∧
      IsFlatHalfPlane H_tilde ∧
      (∀ s : ℝ, H_tilde ⟨EuclideanSpace.single 0 s, by simp [EuclideanSpace.single]⟩ =
        F_tilde (v_tilde + s • u_tilde.1)) ∧
      LineHasEndpoints (fun s => F_tilde (v_tilde + s • u_tilde.1)) ξ_tilde_pos ξ_tilde_neg ∧
      titsAngle ξ_tilde_pos g_pos = titsAngle ξ_pos g_pos ∧
      titsAngle ξ_tilde_pos g_neg = titsAngle ξ_pos g_neg ∧
      titsAngle ξ_tilde_neg g_pos = titsAngle ξ_neg g_pos ∧
      titsAngle ξ_tilde_neg g_neg = titsAngle ξ_neg g_neg ∧
      (∀ (φ : ℝ) (hφ0 : 0 < φ) (hφpi : φ < Real.pi),
        ¬ ∃ (w : SphereVec 2) (C : ℝ), ∀ r : NNReal,
          dist (H_tilde ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos φ, r * Real.sin φ],
            by change 0 ≤ (r : ℝ) * Real.sin φ
               exact mul_nonneg r.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0.le hφpi.le)⟩)
            (F_tilde ((r : ℝ) • w.1)) ≤ C) := by
  classical
  obtain ⟨v₀, e₀, hg₀_near⟩ := flat_line_parallel_to_geodesicLine hcat hF hc ha.le hc_near
  let o_F : X := F v₀
  have hg₀_pos : ∃ C : ℝ, ∀ t : NNReal, dist (F (v₀ + (t : ℝ) • e₀.1)) (g_pos t) ≤ C := by
    obtain ⟨C, hC⟩ := hc_ends.1
    refine ⟨a + C, fun t => ?_⟩
    have h1 := hg₀_near (t : ℝ)
    rw [dist_comm] at h1
    linarith [dist_triangle (F (v₀ + (t : ℝ) • e₀.1)) (c (t : ℝ)) (g_pos t), hC t]
  have hg₀_neg : ∃ C : ℝ, ∀ t : NNReal, dist (F (v₀ - (t : ℝ) • e₀.1)) (g_neg t) ≤ C := by
    obtain ⟨C, hC⟩ := hc_ends.2
    refine ⟨a + C, fun t => ?_⟩
    have h1 := hg₀_near (-(t : ℝ))
    rw [dist_comm, neg_smul, ← sub_eq_add_neg] at h1
    linarith [dist_triangle (F (v₀ - (t : ℝ) • e₀.1)) (c (-(t : ℝ))) (g_neg t), hC t]
  obtain ⟨w_pos, hw_pos_bdd⟩ := hξp_σ
  obtain ⟨w_neg, hw_neg_bdd⟩ := hξn_σ
  have hw_neg_eq : w_neg.1 = -w_pos.1 := by
    have hsph : sphereDist w_pos w_neg = Real.pi := by
      rw [← flat_ray_titsAngle_eq_sphereDist hcat hF hw_pos_bdd hw_neg_bdd]; exact hξ_anti
    have hinner : inner ℝ w_pos.1 w_neg.1 = -1 := by
      have := congrArg Real.cos hsph
      rw [sphereDist, Real.cos_arccos (by
            have := abs_real_inner_le_norm w_pos.1 w_neg.1
            rw [w_pos.2, w_neg.2, mul_one] at this; exact (abs_le.mp this).1)
          (by
            have := abs_real_inner_le_norm w_pos.1 w_neg.1
            rw [w_pos.2, w_neg.2, mul_one] at this; exact (abs_le.mp this).2),
          Real.cos_pi] at this
      exact this
    have hadd_sq : ‖w_pos.1 + w_neg.1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, w_pos.2, w_neg.2, hinner]; ring
    have hadd0 : w_pos.1 + w_neg.1 = 0 := by
      rw [← norm_eq_zero]; nlinarith [norm_nonneg (w_pos.1 + w_neg.1)]
    exact eq_neg_of_add_eq_zero_right hadd0
  let e₁_raw : SphereVec 2 :=
    ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(e₀.1 1), e₀.1 0], by
      have h0sq : (e₀.1 0) ^ 2 + (e₀.1 1) ^ 2 = 1 := by
        have := congrArg (· ^ 2) e₀.2
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
      have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(e₀.1 1), e₀.1 0]‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]; linarith
      nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(e₀.1 1), e₀.1 0])]⟩
  have he₁_raw_orth : inner ℝ e₀.1 e₁_raw.1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [e₁_raw, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hw_pos_e₁_ne : inner ℝ w_pos.1 e₁_raw.1 ≠ 0 := by
    intro h0
    rcases sphereVec2_eq_or_neg_of_orth he₁_raw_orth h0 with hweq | hweq
    · apply hξp_ne.1
      obtain ⟨C₁, hC₁⟩ := hw_pos_bdd
      obtain ⟨C₂, hC₂⟩ := hg₀_pos
      refine ray_eq_of_bdd_dist hcat ⟨C₁ + ‖v₀‖ + C₂, fun t => ?_⟩
      have h1 : dist (ξ_pos t) (F ((t : ℝ) • w_pos.1)) ≤ C₁ := by rw [dist_comm]; exact hC₁ t
      have h2 : dist (F ((t : ℝ) • w_pos.1)) (F (v₀ + (t : ℝ) • e₀.1)) = ‖v₀‖ := by
        rw [hweq, hF.dist_eq, dist_eq_norm]
        have : (t : ℝ) • e₀.1 - (v₀ + (t : ℝ) • e₀.1) = -v₀ := by abel
        rw [this, norm_neg]
      linarith [dist_triangle (ξ_pos t) (F ((t : ℝ) • w_pos.1)) (g_pos t),
        dist_triangle (F ((t : ℝ) • w_pos.1)) (F (v₀ + (t : ℝ) • e₀.1)) (g_pos t), hC₂ t]
    · apply hξp_ne.2
      obtain ⟨C₁, hC₁⟩ := hw_pos_bdd
      obtain ⟨C₂, hC₂⟩ := hg₀_neg
      refine ray_eq_of_bdd_dist hcat ⟨C₁ + ‖v₀‖ + C₂, fun t => ?_⟩
      have h1 : dist (ξ_pos t) (F ((t : ℝ) • w_pos.1)) ≤ C₁ := by rw [dist_comm]; exact hC₁ t
      have h2 : dist (F ((t : ℝ) • w_pos.1)) (F (v₀ - (t : ℝ) • e₀.1)) = ‖v₀‖ := by
        rw [hweq, smul_neg, hF.dist_eq, dist_eq_norm]
        have : -((t : ℝ) • e₀.1) - (v₀ - (t : ℝ) • e₀.1) = -v₀ := by abel
        rw [this, norm_neg]
      linarith [dist_triangle (ξ_pos t) (F ((t : ℝ) • w_pos.1)) (g_neg t),
        dist_triangle (F ((t : ℝ) • w_pos.1)) (F (v₀ - (t : ℝ) • e₀.1)) (g_neg t), hC₂ t]
  let e₁ : SphereVec 2 :=
    if 0 < inner ℝ w_pos.1 e₁_raw.1 then e₁_raw else ⟨-e₁_raw.1, by simp [e₁_raw.2]⟩
  have he₁_orth : inner ℝ e₀.1 e₁.1 = 0 := by
    dsimp only [e₁]; split_ifs
    · exact he₁_raw_orth
    · rw [inner_neg_right, he₁_raw_orth, neg_zero]
  have hw_pos_e₁_pos : 0 < inner ℝ w_pos.1 e₁.1 := by
    dsimp only [e₁]; split_ifs with h
    · exact h
    · rw [inner_neg_right]; push Not at h
      have hlt : inner ℝ w_pos.1 e₁_raw.1 < 0 := lt_of_le_of_ne h hw_pos_e₁_ne
      linarith
  have hw_neg_e₁_neg : inner ℝ w_neg.1 e₁.1 < 0 := by
    rw [hw_neg_eq, inner_neg_left]; linarith
  choose w₀ hw₀_bdd using fun l => (hα_ends l).1
  choose w₁ hw₁_bdd using fun l => (hα_ends l).2
  have hw₀_lim : Tendsto (fun l => (w₀ l).1) atTop (nhds w_pos.1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hα0_lim ε hε] with l hl
    have hang_lt : titsAngle (α l 0) ξ_pos < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (titsAngle_nonneg _ _)] at hl; exact hl
    have hsph : sphereDist (w₀ l) w_pos = titsAngle (α l 0) ξ_pos :=
      (flat_ray_titsAngle_eq_sphereDist hcat hF (hw₀_bdd l) hw_pos_bdd).symm
    exact (sphereVec_dist_le_sphereDist (w₀ l) w_pos).trans_lt (hsph ▸ hang_lt)
  have hw₁_lim : Tendsto (fun l => (w₁ l).1) atTop (nhds w_neg.1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hαL_lim ε hε] with l hl
    have hang_lt : titsAngle (α l (L l)) ξ_neg < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (titsAngle_nonneg _ _)] at hl; exact hl
    have hsph : sphereDist (w₁ l) w_neg = titsAngle (α l (L l)) ξ_neg :=
      (flat_ray_titsAngle_eq_sphereDist hcat hF (hw₁_bdd l) hw_neg_bdd).symm
    exact (sphereVec_dist_le_sphereDist (w₁ l) w_neg).trans_lt (hsph ▸ hang_lt)
  have hev_L : ∀ᶠ l in atTop, L l ≤ 2 * Real.pi :=
    (hL_lim.eventually (Iio_mem_nhds (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi))).mono
      fun _ h => le_of_lt h
  have hev_w0 : ∀ᶠ l in atTop, 0 < inner ℝ (w₀ l).1 e₁.1 :=
    (Filter.Tendsto.inner (𝕜 := ℝ) hw₀_lim (tendsto_const_nhds (x := e₁.1))).eventually
      (Ioi_mem_nhds hw_pos_e₁_pos)
  have hev_w1 : ∀ᶠ l in atTop, inner ℝ (w₁ l).1 e₁.1 < 0 :=
    (Filter.Tendsto.inner (𝕜 := ℝ) hw₁_lim (tendsto_const_nhds (x := e₁.1))).eventually
      (Iio_mem_nhds hw_neg_e₁_neg)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_L.and (hev_w0.and hev_w1))
  let idx : ℕ → ℕ := fun l => l + N₀
  let L' : ℕ → ℝ := fun l => L (idx l)
  let α' : ℕ → ℝ → GeodesicRay o_F := fun l t => changeBasepoint hcat o_F (α (idx l) t)
  let g_pos' : GeodesicRay o_F := changeBasepoint hcat o_F g_pos
  let g_neg' : GeodesicRay o_F := changeBasepoint hcat o_F g_neg
  have hL'_pos : ∀ l, 0 < L' l := fun l => hL_pos (idx l)
  have hL'_le : ∀ l, L' l ≤ 2 * Real.pi := fun l => (hN₀ (idx l) (Nat.le_add_left N₀ l)).1
  have hL'_lim : Tendsto L' atTop (nhds Real.pi) :=
    hL_lim.comp (tendsto_add_atTop_nat N₀)
  have hα'_loc : ∀ l, IsTitsLocalGeodesic (L' l) (α' l) := fun l =>
    changeBasepoint_localGeodesic hcat o_F (hα_loc (idx l))
  have hw₀'_pos : ∀ l, 0 < inner ℝ (w₀ (idx l)).1 e₁.1 := fun l =>
    (hN₀ (idx l) (Nat.le_add_left N₀ l)).2.1
  have hw₁'_neg : ∀ l, inner ℝ (w₁ (idx l)).1 e₁.1 < 0 := fun l =>
    (hN₀ (idx l) (Nat.le_add_left N₀ l)).2.2
  have hw₀'_bdd : ∀ l, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • (w₀ (idx l)).1)) (α' l 0 t) ≤ C := by
    intro l; obtain ⟨C, hC⟩ := hw₀_bdd (idx l)
    refine ⟨C + dist o_F o, fun t => ?_⟩
    have h1 := changeBasepoint_dist_le hcat o_F (α (idx l) 0) t
    rw [dist_comm] at h1
    linarith [dist_triangle (F ((t : ℝ) • (w₀ (idx l)).1)) (α (idx l) 0 t) (α' l 0 t), hC t]
  have hw₁'_bdd : ∀ l, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • (w₁ (idx l)).1)) (α' l (L' l) t) ≤ C := by
    intro l; obtain ⟨C, hC⟩ := hw₁_bdd (idx l)
    refine ⟨C + dist o_F o, fun t => ?_⟩
    have h1 := changeBasepoint_dist_le hcat o_F (α (idx l) (L' l)) t
    rw [dist_comm] at h1
    linarith [dist_triangle (F ((t : ℝ) • (w₁ (idx l)).1)) (α (idx l) (L' l) t) (α' l (L' l) t), hC t]
  have hg_pos'_bdd : ∃ C : ℝ, ∀ t : NNReal, dist (F (v₀ + (t : ℝ) • e₀.1)) (g_pos' t) ≤ C := by
    obtain ⟨C, hC⟩ := hg₀_pos
    refine ⟨C + dist o_F o, fun t => ?_⟩
    have h1 := changeBasepoint_dist_le hcat o_F g_pos t; rw [dist_comm] at h1
    linarith [dist_triangle (F (v₀ + (t : ℝ) • e₀.1)) (g_pos t) (g_pos' t), hC t]
  have hg_neg'_bdd : ∃ C : ℝ, ∀ t : NNReal, dist (F (v₀ - (t : ℝ) • e₀.1)) (g_neg' t) ≤ C := by
    obtain ⟨C, hC⟩ := hg₀_neg
    refine ⟨C + dist o_F o, fun t => ?_⟩
    have h1 := changeBasepoint_dist_le hcat o_F g_neg t; rw [dist_comm] at h1
    linarith [dist_triangle (F (v₀ - (t : ℝ) • e₀.1)) (g_neg t) (g_neg' t), hC t]
  have hα'_disj : ∀ l, ∀ t ∈ Set.Icc (0 : ℝ) (L' l), α' l t ≠ g_pos' ∧ α' l t ≠ g_neg' := by
    intro l t ht
    have hne_end : ∀ (w : SphereVec 2), inner ℝ w.1 e₁.1 ≠ 0 →
        ∀ (ξ : GeodesicRay o_F),
          (∃ C : ℝ, ∀ s : NNReal, dist (F ((s : ℝ) • w.1)) (ξ s) ≤ C) →
          ξ ≠ g_pos' ∧ ξ ≠ g_neg' := by
      intro w hw_ne ξ hξ_bdd
      have hg_pos_0 : ∃ C : ℝ, ∀ s : NNReal, dist (F ((s : ℝ) • e₀.1)) (g_pos' s) ≤ C := by
        obtain ⟨C, hC⟩ := hg_pos'_bdd
        refine ⟨‖v₀‖ + C, fun s => ?_⟩
        have h1 : dist (F ((s : ℝ) • e₀.1)) (F (v₀ + (s : ℝ) • e₀.1)) = ‖v₀‖ := by
          rw [hF.dist_eq, dist_eq_norm]
          have : (s : ℝ) • e₀.1 - (v₀ + (s : ℝ) • e₀.1) = -v₀ := by abel
          rw [this, norm_neg]
        linarith [dist_triangle (F ((s : ℝ) • e₀.1)) (F (v₀ + (s : ℝ) • e₀.1)) (g_pos' s), hC s]
      have hg_neg_0 : ∃ C : ℝ, ∀ s : NNReal, dist (F ((s : ℝ) • (-e₀.1))) (g_neg' s) ≤ C := by
        obtain ⟨C, hC⟩ := hg_neg'_bdd
        refine ⟨‖v₀‖ + C, fun s => ?_⟩
        have h1 : dist (F ((s : ℝ) • (-e₀.1))) (F (v₀ - (s : ℝ) • e₀.1)) = ‖v₀‖ := by
          rw [hF.dist_eq, dist_eq_norm, smul_neg]
          have : -((s : ℝ) • e₀.1) - (v₀ - (s : ℝ) • e₀.1) = -v₀ := by abel
          rw [this, norm_neg]
        linarith [dist_triangle (F ((s : ℝ) • (-e₀.1))) (F (v₀ - (s : ℝ) • e₀.1)) (g_neg' s), hC s]
      constructor
      · intro heq
        have h0 : sphereDist w e₀ = 0 := by
          rw [← flat_ray_titsAngle_eq_sphereDist hcat hF hξ_bdd hg_pos_0, heq, titsAngle_self]
        have hin1 : inner ℝ w.1 e₀.1 = 1 := by
          have := congrArg Real.cos h0
          rw [sphereDist, Real.cos_arccos (by
                have := abs_real_inner_le_norm w.1 e₀.1; rw [w.2, e₀.2, mul_one] at this; exact (abs_le.mp this).1)
              (by
                have := abs_real_inner_le_norm w.1 e₀.1; rw [w.2, e₀.2, mul_one] at this; exact (abs_le.mp this).2),
              Real.cos_zero] at this
          exact this
        have hweq : w.1 = e₀.1 := by
          have hsq : ‖w.1 - e₀.1‖ ^ 2 = 0 := by rw [norm_sub_sq_real, w.2, e₀.2, hin1]; ring
          have h0' : w.1 - e₀.1 = 0 := by rw [← norm_eq_zero]; nlinarith [norm_nonneg (w.1 - e₀.1)]
          exact sub_eq_zero.mp h0'
        rw [hweq, he₁_orth] at hw_ne; exact hw_ne rfl
      · intro heq
        have h0 : sphereDist w ⟨-e₀.1, by simp [e₀.2]⟩ = 0 := by
          rw [← flat_ray_titsAngle_eq_sphereDist hcat hF hξ_bdd hg_neg_0, heq, titsAngle_self]
        have hin1 : inner ℝ w.1 (-e₀.1) = 1 := by
          have := congrArg Real.cos h0
          rw [sphereDist, Real.cos_arccos (by
                have := abs_real_inner_le_norm w.1 (-e₀.1); rw [w.2, norm_neg, e₀.2, mul_one] at this; exact (abs_le.mp this).1)
              (by
                have := abs_real_inner_le_norm w.1 (-e₀.1); rw [w.2, norm_neg, e₀.2, mul_one] at this; exact (abs_le.mp this).2),
              Real.cos_zero] at this
          exact this
        have hweq : w.1 = -e₀.1 := by
          have hsq : ‖w.1 - (-e₀.1)‖ ^ 2 = 0 := by rw [norm_sub_sq_real, w.2, norm_neg, e₀.2, hin1]; ring
          have h0' : w.1 - (-e₀.1) = 0 := by rw [← norm_eq_zero]; nlinarith [norm_nonneg (w.1 - (-e₀.1))]
          exact sub_eq_zero.mp h0'
        rw [hweq, inner_neg_left, he₁_orth, neg_zero] at hw_ne; exact hw_ne rfl
    by_cases ht0 : t = 0
    · subst ht0; exact hne_end (w₀ (idx l)) (hw₀'_pos l).ne' (α' l 0) (hw₀'_bdd l)
    · by_cases htL : t = L' l
      · subst htL; exact hne_end (w₁ (idx l)) (hw₁'_neg l).ne (α' l (L' l)) (hw₁'_bdd l)
      · have ht_int : t ∈ Set.Ioo (0 : ℝ) (L' l) :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htL⟩
        constructor
        · intro heq
          have heq_o : α (idx l) t = g_pos := by
            have := congrArg (changeBasepoint hcat o) heq
            rwa [changeBasepoint_inv, changeBasepoint_inv] at this
          apply hα_int (idx l) t ht_int
          obtain ⟨C, hC⟩ := hg₀_pos
          refine ⟨e₀, ‖v₀‖ + C, fun s => ?_⟩
          rw [heq_o]
          have h1 : dist (F ((s : ℝ) • e₀.1)) (F (v₀ + (s : ℝ) • e₀.1)) = ‖v₀‖ := by
            rw [hF.dist_eq, dist_eq_norm]
            have : (s : ℝ) • e₀.1 - (v₀ + (s : ℝ) • e₀.1) = -v₀ := by abel
            rw [this, norm_neg]
          linarith [dist_triangle (F ((s : ℝ) • e₀.1)) (F (v₀ + (s : ℝ) • e₀.1)) (g_pos s), hC s]
        · intro heq
          have heq_o : α (idx l) t = g_neg := by
            have := congrArg (changeBasepoint hcat o) heq
            rwa [changeBasepoint_inv, changeBasepoint_inv] at this
          apply hα_int (idx l) t ht_int
          obtain ⟨C, hC⟩ := hg₀_neg
          refine ⟨⟨-e₀.1, by simp [e₀.2]⟩, ‖v₀‖ + C, fun s => ?_⟩
          rw [heq_o]
          have h1 : dist (F ((s : ℝ) • (-e₀.1))) (F (v₀ - (s : ℝ) • e₀.1)) = ‖v₀‖ := by
            rw [hF.dist_eq, dist_eq_norm, smul_neg]
            have : -((s : ℝ) • e₀.1) - (v₀ - (s : ℝ) • e₀.1) = -v₀ := by abel
            rw [this, norm_neg]
          linarith [dist_triangle (F ((s : ℝ) • (-e₀.1))) (F (v₀ - (s : ℝ) • e₀.1)) (g_neg s), hC s]
  obtain ⟨D⟩ := inp.bh99_reshetnyak_double hcat F hF
  let _ := D.instMetric
  let _ := D.instProper
  let _ : MeasurableSpace D.Xhat := borel D.Xhat
  have _ : BorelSpace D.Xhat := ⟨rfl⟩
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hdim_double : HasAsymptoticConeCompactDimLE (Set.univ : Set D.Xhat) 2 :=
    double_asymptotic_cone_dim_le_two hcat hcocomp hrank F D inp
  choose Ψ_of hΨ_of using fun l => exists_canonicalGeodCone hcat inp (hL'_pos l) (hα'_loc l)
  let Q_of : ℕ → X → MetricFunctional D.Xhat 2 := fun l p =>
    currentSub (currentPushforward D.inclPos (halfPlaneCurrent (Ψ_of l p)))
      (currentPushforward D.refl (currentPushforward D.inclPos (halfPlaneCurrent (Ψ_of l p))))
  have hkl1 := fun l => inp.kl20_currents.1 hcat F hF D hdim_double o_F (L' l) (α' l) (Ψ_of l)
    (hL'_pos l) (hL'_le l) (hα'_loc l) ⟨w₀ (idx l), w₁ (idx l), hw₀'_bdd l, hw₁'_bdd l⟩
    (fun p _ => hΨ_of l p)
  choose S hS_min hS_fill hS_lim using hkl1
  have hstep1 : ∀ l, ∃ t : ℝ, D.inclPos (F (v₀ + t • e₀.1)) ∈ currentSupport (S l) := fun l =>
    rt_half_plane_step1 hcat inp F hF D v₀ e₀ e₁ he₁_orth g_pos' g_neg' hg_pos'_bdd hg_neg'_bdd
      (L' l) (hL'_pos l) (hL'_le l) (α' l) (hα'_loc l) (w₀ (idx l)) (w₁ (idx l))
      (hw₀'_bdd l) (hw₁'_bdd l) (hw₀'_pos l) (hw₁'_neg l) (hα'_disj l)
      (Ψ_of l) (fun p _ => hΨ_of l p) (S l)
      (hS_min l) (hS_fill l o_F ⟨v₀, rfl⟩) (hS_lim l)
  choose t_l ht_l using hstep1
  let p_l : ℕ → X := fun l => F (v₀ + t_l l • e₀.1)
  have hp_l_F : ∀ l, p_l l ∈ Set.range F := fun l => ⟨_, rfl⟩
  have hrefl_pl : ∀ l, D.refl (D.inclPos (p_l l)) = D.inclPos (p_l l) := fun l => by
    rw [D.refl_pos]; exact ((D.seam (p_l l) (p_l l)).mpr ⟨rfl, hp_l_F l⟩).symm
  obtain ⟨c₀, hc₀_pos, hkl5⟩ := inp.kl20_currents.2.2.2.2.1
  obtain ⟨a', ha'_pos, hkl6⟩ := inp.kl20_currents.2.2.2.2.2.1 D.cat0 hdim_double
    (4 * Real.pi) (c₀ / 2) (by positivity) (half_pos hc₀_pos)
  have hQ_density : ∀ (l : ℕ) (r : ℝ), 0 < r →
      ∃ Q_r : MetricFunctional D.Xhat 2, IsIntegralCurrent 2 Q_r ∧ CompactlySupportedCurrent Q_r ∧
        (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball (D.inclPos (p_l l)) r →
          Q_of l (p_l l) b π = Q_r b π) ∧
        currentMass Q_r ≤ (4 * Real.pi) * r ^ 2 := by
    intro l r hr
    have hK_le2 : (Real.toNNReal (max 1 (L' l / Real.pi)) : ℝ) ≤ 2 := by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact max_le (by norm_num) ((div_le_iff₀ Real.pi_pos).mpr (by linarith [hL'_le l]))
    obtain ⟨H_r, hHr_int, hHr_cs, hHr_eq, hHr_mass⟩ :=
      inp.kl20_currents.2.1.1 (p_l l) (Real.toNNReal (max 1 (L' l / Real.pi))) (Ψ_of l (p_l l))
        (hΨ_of l (p_l l)).2.1 (hΨ_of l (p_l l)).1 r hr
    let H_pos : MetricFunctional D.Xhat 2 := currentPushforwardMasked D.inclPos H_r
    let H_neg : MetricFunctional D.Xhat 2 := currentPushforwardMasked (D.refl ∘ D.inclPos) H_r
    let Q_r : MetricFunctional D.Xhat 2 := currentSub H_pos H_neg
    have hneg_isom : Isometry (D.refl ∘ D.inclPos) := D.refl_isom.comp D.inclPos_isom
    have hHp_int : IsIntegralCurrent 2 H_pos := isIntegralCurrent_pushforwardMasked D.inclPos_isom hHr_int
    have hHn_int : IsIntegralCurrent 2 H_neg := isIntegralCurrent_pushforwardMasked hneg_isom hHr_int
    refine ⟨Q_r, isIntegralCurrent_sub hHp_int hHn_int,
      compactlySupported_sub (compactlySupported_pushforwardMasked D.inclPos_isom hHr_cs)
        (compactlySupported_pushforwardMasked hneg_isom hHr_cs), ?_, ?_⟩
    · intro b π hadm hsupp
      have hadm1 : AdmissibleTuple (b ∘ D.inclPos) (fun i => π i ∘ D.inclPos) :=
        admissibleTuple_comp_isometry D.inclPos_isom hadm
      have hadm2 : AdmissibleTuple (b ∘ (D.refl ∘ D.inclPos)) (fun i => π i ∘ (D.refl ∘ D.inclPos)) :=
        admissibleTuple_comp_isometry hneg_isom hadm
      have hsupp1 : Function.support (b ∘ D.inclPos) ⊆ Metric.ball (p_l l) r := fun x hx => by
        have : D.inclPos x ∈ Metric.ball (D.inclPos (p_l l)) r := hsupp hx
        simpa [Metric.mem_ball, D.inclPos_isom.dist_eq] using this
      have hsupp2 : Function.support (b ∘ (D.refl ∘ D.inclPos)) ⊆ Metric.ball (p_l l) r := fun x hx => by
        have hmem : D.refl (D.inclPos x) ∈ Metric.ball (D.inclPos (p_l l)) r := hsupp hx
        rw [Metric.mem_ball, ← hrefl_pl l, D.refl_isom.dist_eq, D.inclPos_isom.dist_eq] at hmem
        exact hmem
      dsimp only [Q_of, Q_r, H_pos, H_neg, currentSub, currentPushforward, currentPushforwardMasked]
      simp only [hadm, ↓reduceIte]
      have hcomp_b : (b ∘ D.refl) ∘ D.inclPos = b ∘ (D.refl ∘ D.inclPos) := rfl
      have hcomp_π : (fun i => (π i ∘ D.refl) ∘ D.inclPos) = (fun i => π i ∘ (D.refl ∘ D.inclPos)) := rfl
      rw [hcomp_b, hcomp_π, hHr_eq _ _ hadm1 hsupp1, hHr_eq _ _ hadm2 hsupp2]
    · have h1 := currentMass_sub_le hHp_int.1 hHn_int.1
      have h2 := currentMass_pushforwardMasked_le D.inclPos_isom hHr_int.1
      have h3 := currentMass_pushforwardMasked_le hneg_isom hHr_int.1
      have hKsq : (Real.toNNReal (max 1 (L' l / Real.pi)) : ℝ) ^ 2 ≤ 4 := by
        have h0 : 0 ≤ (Real.toNNReal (max 1 (L' l / Real.pi)) : ℝ) := NNReal.coe_nonneg _
        nlinarith
      have hHr_4 : currentMass H_r ≤ 2 * Real.pi * r ^ 2 := by
        have : (Real.toNNReal (max 1 (L' l / Real.pi)) : ℝ) ^ 2 * (Real.pi * r ^ 2 / 2) ≤
            4 * (Real.pi * r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hKsq (by positivity)
        linarith
      linarith
  have hfill_lb : ∀ (l : ℕ) (r : ℝ), a' < r → ∀ (Φ_F : HalfPlane → X),
      (∀ z : HalfPlane, Φ_F z ∈ Set.range F) →
      ENNReal.ofReal (c₀ / 4) ≤
        fillingDensity (p_l l) r (currentSub (halfPlaneCurrent Φ_F) (halfPlaneCurrent (Ψ_of l (p_l l)))) := by
    intro l r hr Φ_F hΦ_F
    have hr_pos : 0 < r := ha'_pos.trans hr
    have hS_lb : ENNReal.ofReal c₀ ≤ fillingDensity (D.inclPos (p_l l)) r (S l) :=
      hkl5 D.cat0 (S l) (hS_min l) (D.inclPos (p_l l)) (ht_l l) r hr_pos
    have hQS_ub : fillingDensity (D.inclPos (p_l l)) r (currentSub (Q_of l (p_l l)) (S l)) <
        ENNReal.ofReal (c₀ / 2) :=
      hkl6 (D.inclPos (p_l l)) (S l) (Q_of l (p_l l)) (hS_min l) (hS_fill l (p_l l) (hp_l_F l))
        (hQ_density l) r hr
    have hS_eq : S l = currentSub (Q_of l (p_l l)) (currentSub (Q_of l (p_l l)) (S l)) := by
      ext b π; simp [currentSub]
    have htri1 : fillingDensity (D.inclPos (p_l l)) r (S l) ≤
        fillingDensity (D.inclPos (p_l l)) r (Q_of l (p_l l)) +
        fillingDensity (D.inclPos (p_l l)) r (currentSub (Q_of l (p_l l)) (S l)) := by
      conv_lhs => rw [hS_eq]
      exact fillingDensity_sub_triangle (D.inclPos (p_l l)) r hr_pos _ _
    have hQ_lb : ENNReal.ofReal (c₀ / 2) ≤ fillingDensity (D.inclPos (p_l l)) r (Q_of l (p_l l)) := by
      have hc₀_split : ENNReal.ofReal c₀ = ENNReal.ofReal (c₀ / 2) + ENNReal.ofReal (c₀ / 2) := by
        rw [← ENNReal.ofReal_add (half_pos hc₀_pos).le (half_pos hc₀_pos).le, add_halves]
      have hsum : ENNReal.ofReal (c₀ / 2) + ENNReal.ofReal (c₀ / 2) ≤
          fillingDensity (D.inclPos (p_l l)) r (Q_of l (p_l l)) + ENNReal.ofReal (c₀ / 2) :=
        hc₀_split ▸ hS_lb.trans (htri1.trans (add_le_add le_rfl hQS_ub.le))
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
    let A : MetricFunctional X 2 := currentSub (halfPlaneCurrent Φ_F) (halfPlaneCurrent (Ψ_of l (p_l l)))
    let A_pos : MetricFunctional D.Xhat 2 := currentPushforward D.inclPos A
    let A_diff : MetricFunctional D.Xhat 2 := currentSub (currentPushforward D.refl A_pos) A_pos
    have hQ_eq_Adiff : ∀ b π, AdmissibleTuple b π → Q_of l (p_l l) b π = A_diff b π := by
      intro b π hadm
      have hadm1 : AdmissibleTuple (b ∘ D.inclPos) (fun i => π i ∘ D.inclPos) :=
        admissibleTuple_comp_isometry D.inclPos_isom hadm
      have hadm2 : AdmissibleTuple ((b ∘ D.refl) ∘ D.inclPos) (fun i => (π i ∘ D.refl) ∘ D.inclPos) :=
        admissibleTuple_comp_isometry D.inclPos_isom (admissibleTuple_comp_isometry D.refl_isom hadm)
      have hΦ_eq : currentPushforward D.refl (currentPushforward D.inclPos (halfPlaneCurrent Φ_F)) b π =
          currentPushforward D.inclPos (halfPlaneCurrent Φ_F) b π := by
        dsimp only [currentPushforward, halfPlaneCurrent]
        simp only [hadm1, hadm2, ↓reduceIte]
        have hfix : ∀ z : HalfPlane, D.refl (D.inclPos (Φ_F z)) = D.inclPos (Φ_F z) := fun z => by
          rw [D.refl_pos]; exact ((D.seam (Φ_F z) (Φ_F z)).mpr ⟨rfl, hΦ_F z⟩).symm
        simp only [Function.comp_apply, hfix]
      dsimp only [Q_of, A_diff, A_pos, A, currentSub, currentPushforward] at hΦ_eq ⊢
      linarith
    have hfd_eq : fillingDensity (D.inclPos (p_l l)) r (Q_of l (p_l l)) =
        fillingDensity (D.inclPos (p_l l)) r A_diff := by
      unfold fillingDensity
      congr 1; ext m
      refine exists_congr fun V => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_left fun _ => forall₂_congr fun b π => forall_congr' fun hadm =>
          forall_congr' fun _ => by rw [hQ_eq_Adiff b π hadm]
    have htri2 : fillingDensity (D.inclPos (p_l l)) r A_diff ≤
        fillingDensity (D.inclPos (p_l l)) r (currentPushforward D.refl A_pos) +
        fillingDensity (D.inclPos (p_l l)) r A_pos :=
      fillingDensity_sub_triangle (D.inclPos (p_l l)) r hr_pos _ _
    have hrefl_fd : fillingDensity (D.inclPos (p_l l)) r (currentPushforward D.refl A_pos) =
        fillingDensity (D.inclPos (p_l l)) r A_pos := by
      have h := fillingDensity_refl_eq D (D.inclPos (p_l l)) hr_pos A_pos
      rwa [hrefl_pl l] at h
    have hincl_fd : fillingDensity (D.inclPos (p_l l)) r A_pos ≤ fillingDensity (p_l l) r A :=
      fillingDensity_pushforward_isometry_le D.inclPos_isom (p_l l) hr_pos A
    have h2_le : ENNReal.ofReal (c₀ / 2) ≤
        fillingDensity (p_l l) r A + fillingDensity (p_l l) r A := by
      calc ENNReal.ofReal (c₀ / 2) ≤ fillingDensity (D.inclPos (p_l l)) r (Q_of l (p_l l)) := hQ_lb
        _ = fillingDensity (D.inclPos (p_l l)) r A_diff := hfd_eq
        _ ≤ fillingDensity (D.inclPos (p_l l)) r (currentPushforward D.refl A_pos) +
              fillingDensity (D.inclPos (p_l l)) r A_pos := htri2
        _ = fillingDensity (D.inclPos (p_l l)) r A_pos +
              fillingDensity (D.inclPos (p_l l)) r A_pos := by rw [hrefl_fd]
        _ ≤ fillingDensity (p_l l) r A + fillingDensity (p_l l) r A := add_le_add hincl_fd hincl_fd
    by_contra hlt
    push Not at hlt
    have hlt2 : fillingDensity (p_l l) r A + fillingDensity (p_l l) r A <
        ENNReal.ofReal (c₀ / 4) + ENNReal.ofReal (c₀ / 4) :=
      ENNReal.add_lt_add hlt hlt
    have hsum4 : ENNReal.ofReal (c₀ / 4) + ENNReal.ofReal (c₀ / 4) = ENNReal.ofReal (c₀ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hsum4] at hlt2
    exact not_lt_of_ge h2_le hlt2
  let m_l : ℕ → ℤ := fun l => -Int.floor (t_l l / τ)
  let γ_l : ℕ → (X ≃ᵢ X) := fun l => g ^ m_l l
  let rem_l : ℕ → ℝ := fun l => t_l l + (m_l l : ℝ) * τ
  have hrem_mem : ∀ l, rem_l l ∈ Set.Icc (0 : ℝ) τ := fun l => by
    dsimp only [rem_l, m_l]
    have h1 : (Int.floor (t_l l / τ) : ℝ) ≤ t_l l / τ := Int.floor_le _
    have h2 : t_l l / τ < (Int.floor (t_l l / τ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h1' := (le_div_iff₀ hτ).mp h1
    have h2' := (div_lt_iff₀ hτ).mp h2
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hγp_bdd : ∀ l, dist (c 0) (γ_l l (p_l l)) ≤ a + τ := fun l => by
    have haxis_m : γ_l l (c (t_l l)) = c (rem_l l) := isometryEquiv_zpow_axis g c τ haxis (m_l l) (t_l l)
    have h1 : dist (c 0) (c (rem_l l)) = rem_l l := by
      rw [hc, zero_sub, abs_neg, abs_of_nonneg (hrem_mem l).1]
    have h2 : dist (c (rem_l l)) (γ_l l (p_l l)) ≤ a := by
      rw [← haxis_m, (γ_l l).isometry.dist_eq]
      exact hg₀_near (t_l l)
    linarith [dist_triangle (c 0) (c (rem_l l)) (γ_l l (p_l l)), (hrem_mem l).2]
  let F_l : ℕ → EuclideanSpace ℝ (Fin 2) → X := fun l w => γ_l l (F (v₀ + t_l l • e₀.1 + w))
  let Ψ_l : ℕ → HalfPlane → X := fun l z => γ_l l (Ψ_of l (p_l l) z)
  have hF_l_flat : ∀ l, IsFlat 2 (F_l l) := fun l =>
    Isometry.of_dist_eq fun u w => by
      dsimp only [F_l]; rw [(γ_l l).isometry.dist_eq, hF.dist_eq, dist_eq_norm, dist_eq_norm]
      have : (v₀ + t_l l • e₀.1 + u) - (v₀ + t_l l • e₀.1 + w) = u - w := by abel
      rw [this]
  have hF_l_0 : ∀ l, F_l l 0 = γ_l l (p_l l) := fun l => by simp [F_l, p_l]
  have hΨ_l_0 : ∀ l, Ψ_l l ⟨0, le_rfl⟩ = γ_l l (p_l l) := fun l => by
    dsimp only [Ψ_l]
    have h0 := (hΨ_of l (p_l l)).1 ⟨0, le_rfl⟩
    rw [norm_zero, dist_eq_zero] at h0
    rw [← h0]
  have hΨ_l_lip2 : ∀ l, LipschitzWith 2 (Ψ_l l) := fun l => by
    have hK_le2 : Real.toNNReal (max 1 (L' l / Real.pi)) ≤ 2 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_ofNat]
      exact max_le (by norm_num) ((div_le_iff₀ Real.pi_pos).mpr (by linarith [hL'_le l]))
    have h1 := ((γ_l l).isometry.lipschitzWith.comp (hΨ_of l (p_l l)).2.1)
    rw [one_mul] at h1
    exact h1.weaken hK_le2
  obtain ⟨φ₁, F_tilde, hφ₁_mono, _hFt_lip, hFt_lim⟩ :=
    exists_subseq_tendsto_of_lipschitz (0 : EuclideanSpace ℝ (Fin 2)) 1 (a + τ) F_l (c 0)
      (fun l => (hF_l_flat l).lipschitzWith) (fun l => by rw [hF_l_0]; exact hγp_bdd l)
  obtain ⟨φ₂, Ψ_inf, hφ₂_mono, _hΨinf_lip2, hΨinf_lim⟩ :=
    exists_subseq_tendsto_of_lipschitz (⟨0, le_rfl⟩ : HalfPlane) 2 (a + τ)
      (fun k => Ψ_l (φ₁ k)) (c 0)
      (fun k => hΨ_l_lip2 (φ₁ k)) (fun k => by rw [hΨ_l_0]; exact hγp_bdd (φ₁ k))
  obtain ⟨s_inf, hs_inf_mem, φ₃, hφ₃_mono, hrem_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k => hrem_mem (φ₁ (φ₂ k)))
  let φ : ℕ → ℕ := fun k => φ₁ (φ₂ (φ₃ k))
  have hφ_mono : StrictMono φ := (hφ₁_mono.comp hφ₂_mono).comp hφ₃_mono
  have hF_lim : ∀ w : EuclideanSpace ℝ (Fin 2), Tendsto (fun k => F_l (φ k) w) atTop (nhds (F_tilde w)) :=
    fun w => (hFt_lim w).comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  have hΨ_lim : ∀ z : HalfPlane, Tendsto (fun k => Ψ_l (φ k) z) atTop (nhds (Ψ_inf z)) :=
    fun z => (hΨinf_lim z).comp hφ₃_mono.tendsto_atTop
  let p_inf : X := F_tilde 0
  have hp_lim : Tendsto (fun k => γ_l (φ k) (p_l (φ k))) atTop (nhds p_inf) := by
    simpa [hF_l_0] using hF_lim 0
  have hF_tilde_flat : IsFlat 2 F_tilde :=
    Isometry.of_dist_eq fun u w =>
      tendsto_nhds_unique ((hF_lim u).dist (hF_lim w))
        (by simp_rw [(hF_l_flat _).dist_eq]; exact tendsto_const_nhds)
  have hF_tilde_P : Set.range F_tilde ⊆ P_c := by
    rintro _ ⟨w, rfl⟩
    refine hPc_closed.mem_of_tendsto (hF_lim w) (Eventually.of_forall fun k => ?_)
    exact isometryEquiv_zpow_mem_of_inv g hPc_inv (m_l (φ k)) _ (hF_P ⟨_, rfl⟩)
  have hF_tilde_near_c : ∀ s : ℝ, dist (c (s_inf + s)) (F_tilde (s • e₀.1)) ≤ a := by
    intro s
    have hc_isom : Isometry c := Isometry.of_dist_eq fun t₁ t₂ => by rw [hc, Real.dist_eq]
    have hlim_c : Tendsto (fun k => c (rem_l (φ k) + s)) atTop (nhds (c (s_inf + s))) :=
      (hc_isom.continuous.continuousAt.tendsto.comp (hrem_lim.add tendsto_const_nhds))
    refine le_of_tendsto (hlim_c.dist (hF_lim (s • e₀.1))) (Eventually.of_forall fun k => ?_)
    have hax : γ_l (φ k) (c (t_l (φ k) + s)) = c (rem_l (φ k) + s) := by
      rw [isometryEquiv_zpow_axis g c τ haxis]; congr 1; dsimp [rem_l]; ring
    rw [← hax]
    dsimp only [F_l]
    rw [(γ_l (φ k)).isometry.dist_eq]
    have harg : v₀ + t_l (φ k) • e₀.1 + s • e₀.1 = v₀ + (t_l (φ k) + s) • e₀.1 := by module
    rw [harg]
    exact hg₀_near (t_l (φ k) + s)
  have hc_near_tilde : ∀ t : ℝ, ∃ u : EuclideanSpace ℝ (Fin 2), dist (c t) (F_tilde u) ≤ a := fun t =>
    ⟨(t - s_inf) • e₀.1, by simpa [add_sub_cancel] using hF_tilde_near_c (t - s_inf)⟩
  have hΨ_inf_lip1 : LipschitzWith 1 Ψ_inf := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [NNReal.coe_one, one_mul]
    have hK_lim : Tendsto (fun k => max 1 (L' (φ k) / Real.pi) * dist z₁ z₂) atTop (nhds (dist z₁ z₂)) := by
      have h1 : Tendsto (fun k => max (1 : ℝ) (L' (φ k) / Real.pi)) atTop (nhds 1) := by
        have hdiv : Tendsto (fun k => L' (φ k) / Real.pi) atTop (nhds 1) := by
          have := (hL'_lim.comp hφ_mono.tendsto_atTop).div_const Real.pi
          rwa [div_self Real.pi_pos.ne'] at this
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hdiv
      simpa using h1.mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto ((hΨ_lim z₁).dist (hΨ_lim z₂)) hK_lim (Eventually.of_forall fun k => ?_)
    dsimp only [Ψ_l]
    rw [(γ_l (φ k)).isometry.dist_eq]
    have hlip := (hΨ_of (φ k) (p_l (φ k))).2.1.dist_le_mul z₁ z₂
    rwa [Real.coe_toNNReal _ (by positivity)] at hlip
  have hΨ_inf_rad : ∀ z : HalfPlane, dist p_inf (Ψ_inf z) = ‖z.1‖ := fun z =>
    tendsto_nhds_unique (hp_lim.dist (hΨ_lim z))
      (by
        have hconst : ∀ k, dist (γ_l (φ k) (p_l (φ k))) (Ψ_l (φ k) z) = ‖z.1‖ := fun k => by
          dsimp only [Ψ_l]; rw [(γ_l (φ k)).isometry.dist_eq, (hΨ_of (φ k) (p_l (φ k))).1]
        simp_rw [hconst]; exact tendsto_const_nhds)
  have hΨ_l_bdy_pos : ∀ (l : ℕ) (r : ℝ), 0 ≤ r →
      Ψ_of l (p_l l) ⟨EuclideanSpace.single 0 r, by simp [EuclideanSpace.single]⟩ =
        F (v₀ + t_l l • e₀.1 + r • (w₀ (idx l)).1) := by
    intro l r hr
    let ρ₁ : GeodesicRay (p_l l) :=
      { toFun := fun t => Ψ_of l (p_l l)
          ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ) * Real.cos 0, (t : ℝ) * Real.sin 0], by simp⟩
        map_zero' := by
          have := (hΨ_of l (p_l l)).1
            ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos 0, (0 : ℝ) * Real.sin 0], by simp⟩
          have hn0 : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos 0, (0 : ℝ) * Real.sin 0]‖ = 0 := by
            rw [norm_eq_zero]; ext i; fin_cases i <;> simp
          rw [hn0, dist_eq_zero] at this; exact this.symm
        dist_eq := fun r₁ r₂ => (hΨ_of l (p_l l)).2.2.1 0 le_rfl Real.pi_pos.le r₁ r₂ }
    let ρ₂ : GeodesicRay (p_l l) :=
      { toFun := fun t => F (v₀ + t_l l • e₀.1 + (t : ℝ) • (w₀ (idx l)).1)
        map_zero' := by simp [p_l]
        dist_eq := fun r₁ r₂ => by
          rw [hF.dist_eq, dist_eq_norm]
          have : (v₀ + t_l l • e₀.1 + (r₁ : ℝ) • (w₀ (idx l)).1) -
              (v₀ + t_l l • e₀.1 + (r₂ : ℝ) • (w₀ (idx l)).1) = ((r₁ : ℝ) - (r₂ : ℝ)) • (w₀ (idx l)).1 := by module
          rw [this, norm_smul, Real.norm_eq_abs, (w₀ (idx l)).2, mul_one] }
    have hbdd : ∃ C : ℝ, ∀ t : NNReal, dist (ρ₁ t) (ρ₂ t) ≤ C := by
      obtain ⟨C₁, hC₁⟩ := (hΨ_of l (p_l l)).2.2.2 0 le_rfl Real.pi_pos.le
      obtain ⟨C₂, hC₂⟩ := hw₀'_bdd l
      refine ⟨C₁ + C₂ + ‖v₀ + t_l l • e₀.1‖, fun t => ?_⟩
      have h1 : dist (ρ₁ t) (α' l 0 t) ≤ C₁ := by simpa [ρ₁] using hC₁ t
      have h2 : dist (α' l 0 t) (F ((t : ℝ) • (w₀ (idx l)).1)) ≤ C₂ := by rw [dist_comm]; exact hC₂ t
      have h3 : dist (F ((t : ℝ) • (w₀ (idx l)).1)) (ρ₂ t) = ‖v₀ + t_l l • e₀.1‖ := by
        dsimp only [ρ₂]; rw [hF.dist_eq, dist_eq_norm]
        have : (t : ℝ) • (w₀ (idx l)).1 - (v₀ + t_l l • e₀.1 + (t : ℝ) • (w₀ (idx l)).1) =
            -(v₀ + t_l l • e₀.1) := by abel
        rw [this, norm_neg]
      linarith [dist_triangle (ρ₁ t) (α' l 0 t) (ρ₂ t), dist_triangle (α' l 0 t) (F ((t : ℝ) • (w₀ (idx l)).1)) (ρ₂ t)]
    have heq := congrArg (fun ρ : GeodesicRay (p_l l) => ρ ⟨r, hr⟩) (ray_eq_of_bdd_dist hcat hbdd)
    have hz_eq : (⟨EuclideanSpace.single 0 r, by simp [EuclideanSpace.single]⟩ : HalfPlane) =
        ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos 0, r * Real.sin 0], by simp⟩ := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hz_eq]; exact heq
  have hΨ_l_bdy_neg : ∀ (l : ℕ) (r : ℝ), 0 ≤ r →
      Ψ_of l (p_l l) ⟨EuclideanSpace.single 0 (-r), by simp [EuclideanSpace.single]⟩ =
        F (v₀ + t_l l • e₀.1 + r • (w₁ (idx l)).1) := by
    intro l r hr
    let ρ₁ : GeodesicRay (p_l l) :=
      { toFun := fun t => Ψ_of l (p_l l)
          ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ) * Real.cos Real.pi, (t : ℝ) * Real.sin Real.pi], by simp⟩
        map_zero' := by
          have := (hΨ_of l (p_l l)).1
            ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos Real.pi, (0 : ℝ) * Real.sin Real.pi], by simp⟩
          have hn0 : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(0 : ℝ) * Real.cos Real.pi, (0 : ℝ) * Real.sin Real.pi]‖ = 0 := by
            rw [norm_eq_zero]; ext i; fin_cases i <;> simp
          rw [hn0, dist_eq_zero] at this; exact this.symm
        dist_eq := fun r₁ r₂ => (hΨ_of l (p_l l)).2.2.1 Real.pi Real.pi_pos.le le_rfl r₁ r₂ }
    let ρ₂ : GeodesicRay (p_l l) :=
      { toFun := fun t => F (v₀ + t_l l • e₀.1 + (t : ℝ) • (w₁ (idx l)).1)
        map_zero' := by simp [p_l]
        dist_eq := fun r₁ r₂ => by
          rw [hF.dist_eq, dist_eq_norm]
          have : (v₀ + t_l l • e₀.1 + (r₁ : ℝ) • (w₁ (idx l)).1) -
              (v₀ + t_l l • e₀.1 + (r₂ : ℝ) • (w₁ (idx l)).1) = ((r₁ : ℝ) - (r₂ : ℝ)) • (w₁ (idx l)).1 := by module
          rw [this, norm_smul, Real.norm_eq_abs, (w₁ (idx l)).2, mul_one] }
    have hbdd : ∃ C : ℝ, ∀ t : NNReal, dist (ρ₁ t) (ρ₂ t) ≤ C := by
      obtain ⟨C₁, hC₁⟩ := (hΨ_of l (p_l l)).2.2.2 Real.pi Real.pi_pos.le le_rfl
      obtain ⟨C₂, hC₂⟩ := hw₁'_bdd l
      refine ⟨C₁ + C₂ + ‖v₀ + t_l l • e₀.1‖, fun t => ?_⟩
      have h1 : dist (ρ₁ t) (α' l (L' l) t) ≤ C₁ := by
        have := hC₁ t; rwa [div_mul_cancel₀ (L' l) Real.pi_pos.ne'] at this
      have h2 : dist (α' l (L' l) t) (F ((t : ℝ) • (w₁ (idx l)).1)) ≤ C₂ := by rw [dist_comm]; exact hC₂ t
      have h3 : dist (F ((t : ℝ) • (w₁ (idx l)).1)) (ρ₂ t) = ‖v₀ + t_l l • e₀.1‖ := by
        dsimp only [ρ₂]; rw [hF.dist_eq, dist_eq_norm]
        have : (t : ℝ) • (w₁ (idx l)).1 - (v₀ + t_l l • e₀.1 + (t : ℝ) • (w₁ (idx l)).1) =
            -(v₀ + t_l l • e₀.1) := by abel
        rw [this, norm_neg]
      linarith [dist_triangle (ρ₁ t) (α' l (L' l) t) (ρ₂ t), dist_triangle (α' l (L' l) t) (F ((t : ℝ) • (w₁ (idx l)).1)) (ρ₂ t)]
    have heq := congrArg (fun ρ : GeodesicRay (p_l l) => ρ ⟨r, hr⟩) (ray_eq_of_bdd_dist hcat hbdd)
    have hz_eq : (⟨EuclideanSpace.single 0 (-r), by simp [EuclideanSpace.single]⟩ : HalfPlane) =
        ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos Real.pi, r * Real.sin Real.pi], by simp⟩ := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hz_eq]; exact heq
  have hΨ_inf_bdy : ∀ s : ℝ,
      Ψ_inf ⟨EuclideanSpace.single 0 s, by simp [EuclideanSpace.single]⟩ = F_tilde (s • w_pos.1) := by
    intro s
    rcases le_total 0 s with hs | hs
    · have hlim1 := hΨ_lim ⟨EuclideanSpace.single 0 s, by simp [EuclideanSpace.single]⟩
      have hlim2 : Tendsto (fun k => F_l (φ k) (s • (w₀ (idx (φ k))).1)) atTop (nhds (F_tilde (s • w_pos.1))) := by
        have hF_base := hF_lim (s • w_pos.1)
        rw [Metric.tendsto_nhds] at hF_base ⊢
        intro ε hε
        have hw_ev := Metric.tendsto_nhds.mp (hw₀_lim.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop))
          (ε / (2 * (s + 1))) (by positivity)
        filter_upwards [hF_base (ε / 2) (half_pos hε), hw_ev] with k hkF hkw
        have h1 : dist (F_l (φ k) (s • (w₀ (idx (φ k))).1)) (F_l (φ k) (s • w_pos.1)) ≤ ε / 2 := by
          rw [(hF_l_flat (φ k)).dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hs, ← dist_eq_norm]
          have hkw' : dist (w₀ (idx (φ k))).1 w_pos.1 < ε / (2 * (s + 1)) := hkw
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (s + 1))).mp hkw'
          nlinarith
        linarith [dist_triangle (F_l (φ k) (s • (w₀ (idx (φ k))).1)) (F_l (φ k) (s • w_pos.1)) (F_tilde (s • w_pos.1))]
      have heq_k : ∀ k, Ψ_l (φ k) ⟨EuclideanSpace.single 0 s, by simp [EuclideanSpace.single]⟩ =
          F_l (φ k) (s • (w₀ (idx (φ k))).1) := fun k => by
        dsimp only [Ψ_l, F_l]; rw [hΨ_l_bdy_pos (φ k) s hs]
      exact tendsto_nhds_unique (hlim1.congr heq_k) hlim2
    · let r : ℝ := -s
      have hr : 0 ≤ r := neg_nonneg.mpr hs
      have hlim1 := hΨ_lim ⟨EuclideanSpace.single 0 (-r), by simp [EuclideanSpace.single]⟩
      have hlim2 : Tendsto (fun k => F_l (φ k) (r • (w₁ (idx (φ k))).1)) atTop (nhds (F_tilde (r • w_neg.1))) := by
        have hF_base := hF_lim (r • w_neg.1)
        rw [Metric.tendsto_nhds] at hF_base ⊢
        intro ε hε
        have hw_ev := Metric.tendsto_nhds.mp (hw₁_lim.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop))
          (ε / (2 * (r + 1))) (by positivity)
        filter_upwards [hF_base (ε / 2) (half_pos hε), hw_ev] with k hkF hkw
        have h1 : dist (F_l (φ k) (r • (w₁ (idx (φ k))).1)) (F_l (φ k) (r • w_neg.1)) ≤ ε / 2 := by
          rw [(hF_l_flat (φ k)).dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hr, ← dist_eq_norm]
          have hkw' : dist (w₁ (idx (φ k))).1 w_neg.1 < ε / (2 * (r + 1)) := hkw
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r + 1))).mp hkw'
          nlinarith
        linarith [dist_triangle (F_l (φ k) (r • (w₁ (idx (φ k))).1)) (F_l (φ k) (r • w_neg.1)) (F_tilde (r • w_neg.1))]
      have heq_k : ∀ k, Ψ_l (φ k) ⟨EuclideanSpace.single 0 (-r), by simp [EuclideanSpace.single]⟩ =
          F_l (φ k) (r • (w₁ (idx (φ k))).1) := fun k => by
        dsimp only [Ψ_l, F_l]; rw [hΨ_l_bdy_neg (φ k) r hr]
      have hres := tendsto_nhds_unique (hlim1.congr heq_k) hlim2
      have hneg_r : -r = s := neg_neg s
      have hrw : r • w_neg.1 = s • w_pos.1 := by
        rw [hw_neg_eq, smul_neg, ← neg_smul, hneg_r]
      simpa [hneg_r, hrw] using hres
  have hΨ_inf_flat : IsFlatHalfPlane Ψ_inf := by
    refine isFlatHalfPlane_of_lip_radial_line hcat p_inf Ψ_inf hΨ_inf_lip1 hΨ_inf_rad fun s t => ?_
    rw [hΨ_inf_bdy s, hΨ_inf_bdy t, hF_tilde_flat.dist_eq, dist_eq_norm, ← sub_smul, norm_smul,
        Real.norm_eq_abs, w_pos.2, mul_one]
  let ray_tilde_pos : GeodesicRay (F_tilde 0) :=
    { toFun := fun t => F_tilde ((t : ℝ) • w_pos.1)
      map_zero' := by simp
      dist_eq := fun r₁ r₂ => by
        rw [hF_tilde_flat.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, w_pos.2, mul_one] }
  let ray_tilde_neg : GeodesicRay (F_tilde 0) :=
    { toFun := fun t => F_tilde ((-(t : ℝ)) • w_pos.1)
      map_zero' := by simp
      dist_eq := fun r₁ r₂ => by
        rw [hF_tilde_flat.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, w_pos.2, mul_one]
        have : -(r₁ : ℝ) - -(r₂ : ℝ) = -((r₁ : ℝ) - (r₂ : ℝ)) := by ring
        rw [this, abs_neg] }
  let ξ_tilde_pos : GeodesicRay o := changeBasepoint hcat o ray_tilde_pos
  let ξ_tilde_neg : GeodesicRay o := changeBasepoint hcat o ray_tilde_neg
  have htilde_ends : LineHasEndpoints (fun s => F_tilde (0 + s • w_pos.1)) ξ_tilde_pos ξ_tilde_neg := by
    refine ⟨⟨dist o (F_tilde 0), fun t => ?_⟩, ⟨dist o (F_tilde 0), fun t => ?_⟩⟩
    · dsimp only; rw [zero_add, dist_comm]; exact changeBasepoint_dist_le hcat o ray_tilde_pos t
    · dsimp only; rw [zero_add, dist_comm]; exact changeBasepoint_dist_le hcat o ray_tilde_neg t
  have hF_tilde_gp : ∃ C : ℝ, ∀ t : NNReal, dist (F_tilde ((t : ℝ) • e₀.1)) (g_pos t) ≤ C := by
    obtain ⟨C, hC⟩ := hc_ends.1
    refine ⟨a + |s_inf| + C, fun t => ?_⟩
    have h1 := hF_tilde_near_c (t : ℝ); rw [dist_comm] at h1
    have h2 : dist (c (s_inf + (t : ℝ))) (c (t : ℝ)) = |s_inf| := by
      rw [hc, add_sub_cancel_right]
    linarith [dist_triangle (F_tilde ((t : ℝ) • e₀.1)) (c (s_inf + (t : ℝ))) (g_pos t),
      dist_triangle (c (s_inf + (t : ℝ))) (c (t : ℝ)) (g_pos t), hC t]
  let neg_e₀ : SphereVec 2 := ⟨-e₀.1, by simp [e₀.2]⟩
  have hF_tilde_gn : ∃ C : ℝ, ∀ t : NNReal, dist (F_tilde ((t : ℝ) • neg_e₀.1)) (g_neg t) ≤ C := by
    obtain ⟨C, hC⟩ := hc_ends.2
    refine ⟨a + |s_inf| + C, fun t => ?_⟩
    have h1 := hF_tilde_near_c (-(t : ℝ)); rw [dist_comm, neg_smul, ← smul_neg] at h1
    have h2 : dist (c (s_inf + -(t : ℝ))) (c (-(t : ℝ))) = |s_inf| := by
      rw [hc, add_sub_cancel_right]
    linarith [dist_triangle (F_tilde ((t : ℝ) • neg_e₀.1)) (c (s_inf + -(t : ℝ))) (g_neg t),
      dist_triangle (c (s_inf + -(t : ℝ))) (c (-(t : ℝ))) (g_neg t), hC t]
  have hF_gp : ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • e₀.1)) (g_pos t) ≤ C := by
    obtain ⟨C, hC⟩ := hg₀_pos
    refine ⟨‖v₀‖ + C, fun t => ?_⟩
    have h1 : dist (F ((t : ℝ) • e₀.1)) (F (v₀ + (t : ℝ) • e₀.1)) = ‖v₀‖ := by
      rw [hF.dist_eq, dist_eq_norm]; have : (t : ℝ) • e₀.1 - (v₀ + (t : ℝ) • e₀.1) = -v₀ := by abel
      rw [this, norm_neg]
    linarith [dist_triangle (F ((t : ℝ) • e₀.1)) (F (v₀ + (t : ℝ) • e₀.1)) (g_pos t), hC t]
  have hF_gn : ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • neg_e₀.1)) (g_neg t) ≤ C := by
    obtain ⟨C, hC⟩ := hg₀_neg
    refine ⟨‖v₀‖ + C, fun t => ?_⟩
    have h1 : dist (F ((t : ℝ) • neg_e₀.1)) (F (v₀ - (t : ℝ) • e₀.1)) = ‖v₀‖ := by
      dsimp only [neg_e₀]; rw [hF.dist_eq, dist_eq_norm, smul_neg]
      have : -((t : ℝ) • e₀.1) - (v₀ - (t : ℝ) • e₀.1) = -v₀ := by abel
      rw [this, norm_neg]
    linarith [dist_triangle (F ((t : ℝ) • neg_e₀.1)) (F (v₀ - (t : ℝ) • e₀.1)) (g_neg t), hC t]
  have hF_tilde_ξp : ∃ C : ℝ, ∀ t : NNReal, dist (F_tilde ((t : ℝ) • w_pos.1)) (ξ_tilde_pos t) ≤ C :=
    ⟨dist o (F_tilde 0), fun t => by rw [dist_comm]; exact changeBasepoint_dist_le hcat o ray_tilde_pos t⟩
  have hF_tilde_ξn : ∃ C : ℝ, ∀ t : NNReal, dist (F_tilde ((t : ℝ) • w_neg.1)) (ξ_tilde_neg t) ≤ C :=
    ⟨dist o (F_tilde 0), fun t => by
      rw [hw_neg_eq, smul_neg, ← neg_smul, dist_comm]
      exact changeBasepoint_dist_le hcat o ray_tilde_neg t⟩
  have hang_pp : titsAngle ξ_tilde_pos g_pos = titsAngle ξ_pos g_pos := by
    rw [flat_ray_titsAngle_eq_sphereDist hcat hF_tilde_flat hF_tilde_ξp hF_tilde_gp,
        flat_ray_titsAngle_eq_sphereDist hcat hF hw_pos_bdd hF_gp]
  have hang_pn : titsAngle ξ_tilde_pos g_neg = titsAngle ξ_pos g_neg := by
    rw [flat_ray_titsAngle_eq_sphereDist hcat hF_tilde_flat hF_tilde_ξp hF_tilde_gn,
        flat_ray_titsAngle_eq_sphereDist hcat hF hw_pos_bdd hF_gn]
  have hang_np : titsAngle ξ_tilde_neg g_pos = titsAngle ξ_neg g_pos := by
    rw [flat_ray_titsAngle_eq_sphereDist hcat hF_tilde_flat hF_tilde_ξn hF_tilde_gp,
        flat_ray_titsAngle_eq_sphereDist hcat hF hw_neg_bdd hF_gp]
  have hang_nn : titsAngle ξ_tilde_neg g_neg = titsAngle ξ_neg g_neg := by
    rw [flat_ray_titsAngle_eq_sphereDist hcat hF_tilde_flat hF_tilde_ξn hF_tilde_gn,
        flat_ray_titsAngle_eq_sphereDist hcat hF hw_neg_bdd hF_gn]
  have hdisj_bd := rt_half_plane_step3b hcat inp F hF v₀ e₀ w_pos t_l γ_l φ
    (fun k => w₀ (idx (φ k))) (fun k => w₁ (idx (φ k)))
    (by simpa [Function.comp_def, idx] using hw₀_lim.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop))
    (by simpa [Function.comp_def, idx, hw_neg_eq] using hw₁_lim.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop))
    Ψ_of (fun l z => (hΨ_of l (p_l l)).1 z) hΨ_l_lip2
    (fun k r hr => hΨ_l_bdy_pos (φ k) r hr) (fun k r hr => hΨ_l_bdy_neg (φ k) r hr)
    F_tilde hF_tilde_flat Ψ_inf hΨ_inf_flat hF_lim hΨ_lim hΨ_inf_rad hΨ_inf_bdy
    c₀ a' hc₀_pos ha'_pos hfill_lb
  exact ⟨F_tilde, Ψ_inf, w_pos, 0, ξ_tilde_pos, ξ_tilde_neg,
    hF_tilde_flat, hF_tilde_P, hc_near_tilde, hΨ_inf_flat,
    fun s => by rw [zero_add]; exact hΨ_inf_bdy s,
    htilde_ends, hang_pp, hang_pn, hang_np, hang_nn, hdisj_bd⟩
end HalfPlaneProp
end SubgroupsCAT0Tits
