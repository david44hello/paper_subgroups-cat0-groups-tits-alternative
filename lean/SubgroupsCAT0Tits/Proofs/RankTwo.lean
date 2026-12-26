-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Paper.Statements
public import SubgroupsCAT0Tits.Proofs.Amenability
public import SubgroupsCAT0Tits.Proofs.CAT0Basics
public import SubgroupsCAT0Tits.Proofs.VisualBoundary
public import SubgroupsCAT0Tits.Proofs.Busemann
public import SubgroupsCAT0Tits.Proofs.MissingDist
public import SubgroupsCAT0Tits.Proofs.HigherRankHelpers
public import SubgroupsCAT0Tits.Proofs.RankTwoPrelims
public import SubgroupsCAT0Tits.Proofs.PeriodicHalfPlane
public import SubgroupsCAT0Tits.Proofs.RankTwoHalfPlane

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.CompactOpen

/-!
# Theorem 1.1 / Theorem 2.1 (`thm:intro_rank_two` / `thm:rank_two`): Strong Tits Alternative in Flat Rank ≤ 2

Completes Section 2 of "Subgroups of CAT(0) groups and the Tits alternative" (v1):
- `lemma_rt_ends_in_S` (`lem:rt_ends_in_S`): for every hyperbolic element `g ∈ H`, both axis
  endpoints `g^+, g^-` lie in `S = supp ν`.
- `proposition_rt_sphere_in_S` (`prop:rt_sphere_in_S`): produces a 2-flat `F ⊂ P(c)` within
  bounded distance `a` of the axis `c` whose boundary circle `σ = ∂F` is contained in `S`.
- `lemma_rt_local_geod` (`lem:rt_local_geod`): at every antipodal pair `ξ^+, ξ^- ∈ σ`, builds
  a sequence of Tits local geodesics off `σ` of lengths converging to `π` with endpoints
  converging to `ξ^+, ξ^-`.
- `theorem_2_1 : Paper.Theorem_2_1_Stmt`: combines `lem:rt_exists`, `prop:rt_sphere_in_S`,
  `lem:rt_local_geod`, `prop:rt_half_plane`, and `lem:rt_no_accum` to prove the strong Tits
  alternative for every subgroup of a geometric CAT(0) group of flat rank at most `2` using
  only published classical inputs (`RankTwoPublishedInputs`).
-/

@[expose] public section

namespace SubgroupsCAT0Tits

open Filter MeasureTheory Topology Boundary

/-! ### Helpers: `flatBoundary`, Tits Geodesics, and Line Extraction in `Y_g` -/

private lemma ray_of_flat_dir {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) {F : EuclideanSpace ℝ (Fin 2) → X} (hF : IsFlat 2 F)
    (u : SphereVec 2) :
    ∃ q : GeodesicRay o, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u.1)) (q t) ≤ C := by
  let ρ : GeodesicRay (F 0) :=
    { toFun := fun t => F ((t : ℝ) • u.1)
      map_zero' := by simp
      dist_eq := fun s t => by
        rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, u.2, mul_one] }
  obtain ⟨q, _, _, _, _, hq, _⟩ := exists_ray_from_asymptotic hcat o ρ
  exact ⟨q, dist o (F 0), fun t => by rw [dist_comm]; exact hq t⟩

private lemma mem_flatBoundary_iff_dir {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) {F : EuclideanSpace ℝ (Fin 2) → X} (hF : IsFlat 2 F)
    (q : GeodesicRay o) :
    q ∈ flatBoundary o F ↔
      ∃ u : SphereVec 2, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u.1)) (q t) ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    have hF_closed : IsClosed (Set.range F) := hF.isClosedEmbedding.isClosed_range
    have hF_ne : (Set.range F).Nonempty := ⟨F 0, 0, rfl⟩
    have hF_conv : IsClosedConvex (Set.range F) := by
      refine ⟨hF_closed, ?_⟩
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ γ hγ t ht
      let γ' : ℝ → X := fun s => F ((1 - s) • u + s • v)
      have hγ' : IsGeodesicSegment (F u) (F v) γ' := by
        refine ⟨by simp [γ'], by simp [γ'], fun s₁ _ s₂ _ => ?_⟩
        dsimp only [γ']
        rw [hF.dist_eq, hF.dist_eq, dist_eq_norm, dist_eq_norm]
        have hsub : ((1 - s₁) • u + s₁ • v) - ((1 - s₂) • u + s₂ • v) = (s₁ - s₂) • (v - u) := by
          module
        rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
      have hγ_eq : γ t = γ' t := by
        have h0 := dist_geodesic_le_of_same_origin hcat hγ hγ' ht
        rw [dist_self, mul_zero] at h0
        exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
      rw [hγ_eq]
      exact ⟨_, rfl⟩
    obtain ⟨ρ, _, _, _, _, hρ_asym, _⟩ := exists_ray_from_asymptotic hcat (F 0) q
    have hρ_in : ∀ t : NNReal, ρ t ∈ Set.range F := by
      intro t
      have hbdd : ∀ s : NNReal, Metric.infDist (ρ s) (Set.range F) ≤ C + dist (F 0) o := by
        intro s
        calc Metric.infDist (ρ s) (Set.range F)
            ≤ Metric.infDist (q s) (Set.range F) + dist (ρ s) (q s) :=
              Metric.infDist_le_infDist_add_dist
          _ ≤ C + dist (F 0) o := add_le_add (hC s) (hρ_asym s)
      by_contra hnot
      have hpos : 0 < Metric.infDist (ρ t) (Set.range F) := by
        have hne0 : Metric.infDist (ρ t) (Set.range F) ≠ 0 := by
          intro h0
          have hmem : ρ t ∈ closure (Set.range F) := (Metric.mem_closure_iff_infDist_zero hF_ne).mpr h0
          rw [hF_closed.closure_eq] at hmem
          exact hnot hmem
        exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne0)
      have h0_inf : Metric.infDist (ρ 0) (Set.range F) = 0 := by
        rw [ρ.map_zero']; exact Metric.infDist_zero_of_mem ⟨0, rfl⟩
      have ht_pos : (0 : ℝ) < (t : ℝ) := by
        by_contra hle; push Not at hle
        have : t = 0 := Subtype.ext (le_antisymm hle t.coe_nonneg)
        rw [this, h0_inf] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨N, hN⟩ := exists_nat_gt ((C + dist (F 0) o) / Metric.infDist (ρ t) (Set.range F) + 1)
      have hN1 : (1 : ℝ) < (N : ℝ) := by
        have : 0 ≤ (C + dist (F 0) o) / Metric.infDist (ρ t) (Set.range F) :=
          div_nonneg (le_trans Metric.infDist_nonneg (hbdd t)) hpos.le
        linarith
      let S_pt : NNReal := ⟨(N : ℝ) * (t : ℝ), mul_nonneg (Nat.cast_nonneg N) t.coe_nonneg⟩
      let y_S := nearestProj hF_closed hF_ne (ρ S_pt)
      have hyS_mem : y_S ∈ Set.range F := nearestProj_mem hF_closed hF_ne (ρ S_pt)
      have hseg_ρ : IsGeodesicSegment (F 0) (ρ S_pt) (fun s => ρ (Real.toNNReal (s * (S_pt : ℝ)))) := by
        refine ⟨by simp [ρ.map_zero'], by simp [Real.toNNReal_coe], fun s₁ hs₁ s₂ hs₂ => ?_⟩
        rw [ρ.dist_eq, Real.coe_toNNReal _ (mul_nonneg hs₁.1 S_pt.coe_nonneg),
          Real.coe_toNNReal _ (mul_nonneg hs₂.1 S_pt.coe_nonneg), ← sub_mul, abs_mul,
          abs_of_nonneg S_pt.coe_nonneg, dist_comm (F 0) (ρ S_pt), ray_dist_base ρ S_pt]
      obtain ⟨γF, hγF⟩ := hcat.1 (F 0) y_S
      have hinv : (1 : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
      have hconv := dist_geodesic_convex hcat hseg_ρ hγF hinv
      have hγF_mem : γF (1 / (N : ℝ)) ∈ Set.range F :=
        hF_conv.2 (F 0) ⟨0, rfl⟩ y_S hyS_mem γF hγF _ hinv
      have hpt_eq : ρ (Real.toNNReal (1 / (N : ℝ) * (S_pt : ℝ))) = ρ t := by
        congr 1; apply Subtype.ext
        change ((Real.toNNReal (1 / (N : ℝ) * (S_pt : ℝ)) : NNReal) : ℝ) = (t : ℝ)
        rw [Real.coe_toNNReal _ (mul_nonneg hinv.1 S_pt.coe_nonneg)]
        change 1 / (N : ℝ) * ((N : ℝ) * (t : ℝ)) = (t : ℝ)
        field_simp [show (N : ℝ) ≠ 0 by linarith]
      rw [hpt_eq, dist_self, mul_zero, zero_add] at hconv
      have hinf_le : Metric.infDist (ρ t) (Set.range F) ≤ dist (ρ t) (γF (1 / (N : ℝ))) :=
        Metric.infDist_le_dist_of_mem hγF_mem
      have hd_eq : dist (ρ S_pt) y_S = Metric.infDist (ρ S_pt) (Set.range F) :=
        dist_nearestProj_eq_infDist hF_closed hF_ne (ρ S_pt)
      have hbound : Metric.infDist (ρ t) (Set.range F) * (N : ℝ) ≤ C + dist (F 0) o := by
        have h1 : Metric.infDist (ρ t) (Set.range F) ≤ 1 / (N : ℝ) * (C + dist (F 0) o) := by
          calc Metric.infDist (ρ t) (Set.range F)
              ≤ 1 / (N : ℝ) * dist (ρ S_pt) y_S := hinf_le.trans hconv
            _ = 1 / (N : ℝ) * Metric.infDist (ρ S_pt) (Set.range F) := by rw [hd_eq]
            _ ≤ 1 / (N : ℝ) * (C + dist (F 0) o) :=
                mul_le_mul_of_nonneg_left (hbdd S_pt) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (N : ℝ) by linarith)
        have hcancel : 1 / (N : ℝ) * (C + dist (F 0) o) * (N : ℝ) = C + dist (F 0) o := by
          field_simp [show (N : ℝ) ≠ 0 by linarith]
        linarith
      have hlt : C + dist (F 0) o < Metric.infDist (ρ t) (Set.range F) * (N : ℝ) := by
        have h1 : (C + dist (F 0) o) / Metric.infDist (ρ t) (Set.range F) < (N : ℝ) := by linarith
        have := (div_lt_iff₀ hpos).mp h1
        linarith
      linarith
    choose w hw using hρ_in
    let hw_ray : GeodesicRay (0 : EuclideanSpace ℝ (Fin 2)) :=
      { toFun := w
        map_zero' := hF.injective ((hw 0).trans ρ.map_zero')
        dist_eq := fun s t => by
          rw [← hF.dist_eq, hw s, hw t, ρ.dist_eq] }
    have hw_unit : ‖w 1‖ = 1 := by
      have := hw_ray.dist_eq 1 0
      rw [hw_ray.map_zero', dist_zero_right] at this
      simpa [hw_ray] using this
    let u : SphereVec 2 := ⟨w 1, hw_unit⟩
    have hw_eq : ∀ t : NNReal, w t = (t : ℝ) • u.1 := fun t => by
      simpa [hw_ray, u] using eucl_ray_eval hw_ray t
    refine ⟨u, dist (F 0) o, fun t => ?_⟩
    rw [← hw_eq t, hw t]
    exact hρ_asym t
  · rintro ⟨u, C, hC⟩
    refine ⟨C, fun t => ?_⟩
    calc Metric.infDist (q t) (Set.range F)
        ≤ dist (q t) (F ((t : ℝ) • u.1)) := Metric.infDist_le_dist_of_mem ⟨_, rfl⟩
      _ = dist (F ((t : ℝ) • u.1)) (q t) := dist_comm _ _
      _ ≤ C := hC t

private lemma isClosed_flatBoundary_tits {X : Type*} [MetricSpace X] [ProperSpace X]
    (hcat : IsCAT0 X) (o : X) {F : EuclideanSpace ℝ (Fin 2) → X} (hF : IsFlat 2 F)
    (u : ℕ → GeodesicRay o) (p : GeodesicRay o)
    (hu : ∀ n, u n ∈ flatBoundary o F)
    (hlim : Tendsto (fun n => titsAngle (u n) p) atTop (nhds 0)) :
    p ∈ flatBoundary o F := by
  have hdir : ∀ n, ∃ v : SphereVec 2, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • v.1)) (u n t) ≤ C :=
    fun n => (mem_flatBoundary_iff_dir hcat o hF (u n)).mp (hu n)
  choose v hv using hdir
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_sphere 0 1
  have hv_mem : ∀ n, (v n).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun n => by simp [(v n).2]
  obtain ⟨v₀_vec, hv₀_mem, φ, hφ, hv_lim⟩ := hcomp.tendsto_subseq hv_mem
  have hv₀_norm : ‖v₀_vec‖ = 1 := by simpa [Metric.mem_sphere] using hv₀_mem
  let v₀ : SphereVec 2 := ⟨v₀_vec, hv₀_norm⟩
  obtain ⟨q₀, hq₀⟩ := ray_of_flat_dir hcat o hF v₀
  have hdist_lim : Tendsto (fun k => titsAngle (u (φ k)) q₀) atTop (nhds 0) := by
    have heq : (fun k => titsAngle (u (φ k)) q₀) = fun k => sphereDist (v (φ k)) v₀ := by
      funext k
      exact flat_ray_titsAngle_eq_sphereDist hcat hF (hv (φ k)) hq₀
    rw [heq]
    have hinner : Tendsto (fun k => inner ℝ (v (φ k)).1 v₀.1) atTop (nhds (inner ℝ v₀.1 v₀.1)) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hv_lim
    rw [real_inner_self_eq_norm_sq, v₀.2, one_pow] at hinner
    have harc : Tendsto (fun k => Real.arccos (inner ℝ (v (φ k)).1 v₀.1)) atTop (nhds (Real.arccos 1)) :=
      Real.continuous_arccos.continuousAt.tendsto.comp hinner
    simpa [sphereDist, Real.arccos_one] using harc
  have hp_eq : p = q₀ := by
    have hcone1 : Tendsto (fun k => u (φ k)) atTop (nhds p) :=
      tendsto_cone_of_tendsto_titsAngle (hlim.comp hφ.tendsto_atTop)
    have hcone2 : Tendsto (fun k => u (φ k)) atTop (nhds q₀) :=
      tendsto_cone_of_tendsto_titsAngle hdist_lim
    exact tendsto_nhds_unique hcone1 hcone2
  rw [hp_eq]
  exact (mem_flatBoundary_iff_dir hcat o hF q₀).mpr ⟨v₀, hq₀⟩

private lemma isTitsGeodesic_sub {X : Type*} [MetricSpace X] {o : X}
    {p q : GeodesicRay o} {L : ℝ} {γ : ℝ → GeodesicRay o}
    (hγ : IsTitsGeodesic p q L γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    IsTitsGeodesic (γ a) (γ b) (b - a) (fun t => γ (a + t)) := by
  refine ⟨by linarith, by simp, by simp [add_sub_cancel], fun s hs t ht => ?_⟩
  have h := hγ.2.2.2 (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa [add_sub_add_left_eq_sub] using h

private lemma isTitsGeodesic_rev {X : Type*} [MetricSpace X] {o : X}
    {p q : GeodesicRay o} {L : ℝ} {γ : ℝ → GeodesicRay o}
    (hγ : IsTitsGeodesic p q L γ) :
    IsTitsGeodesic q p L (fun t => γ (L - t)) := by
  refine ⟨hγ.1, by simp [hγ.2.2.1], by simp [hγ.2.1], fun s hs t ht => ?_⟩
  have h := hγ.2.2.2 (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub : |(L - s) - (L - t)| = |s - t| := by
    have : (L - s) - (L - t) = -(s - t) := by ring
    rw [this, abs_neg]
  rw [hsub] at h
  exact h

/-- For two points `p, q ∈ flatBoundary o F` with `titsAngle p q < π`, the unique short Tits
geodesic between them stays inside `flatBoundary o F`. -/
private lemma flatBoundary_geodesic_mem {X : Type} [MetricSpace X] [ProperSpace X]
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X) (o : X)
    {F : EuclideanSpace ℝ (Fin 2) → X} (hF : IsFlat 2 F)
    {p q : GeodesicRay o} (hp : p ∈ flatBoundary o F) (hq : q ∈ flatBoundary o F)
    (hlt : titsAngle p q < Real.pi)
    {γ : ℝ → GeodesicRay o} (hγ : IsTitsGeodesic p q (titsAngle p q) γ) :
    ∀ t ∈ Set.Icc (0 : ℝ) (titsAngle p q), γ t ∈ flatBoundary o F := by
  obtain ⟨u, hu⟩ := (mem_flatBoundary_iff_dir hcat o hF p).mp hp
  obtain ⟨v, hv⟩ := (mem_flatBoundary_iff_dir hcat o hF q).mp hq
  have hcat1 := hinputs.bh99_cat1_tits o hcat
  have hL : titsAngle p q = sphereDist u v := flat_ray_titsAngle_eq_sphereDist hcat hF hu hv
  by_cases h0 : titsAngle p q = 0
  · intro t ht
    have ht0 : t = 0 := le_antisymm (ht.2.trans h0.le) ht.1
    rw [ht0, hγ.2.1]; exact hp
  · have hpos : 0 < titsAngle p q := lt_of_le_of_ne (titsAngle_nonneg _ _) (Ne.symm h0)
    have hsin_pos : 0 < Real.sin (sphereDist u v) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    let L := sphereDist u v
    have hL_eq : L = titsAngle p q := hL.symm
    have hw_norm : ∀ t ∈ Set.Icc (0 : ℝ) L,
        ‖(Real.sin (L - t) / Real.sin L) • u.1 + (Real.sin t / Real.sin L) • v.1‖ = 1 := by
      intro t ht
      have hsq : ‖(Real.sin (L - t) / Real.sin L) • u.1 +
          (Real.sin t / Real.sin L) • v.1‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, u.2, v.2, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hcos : inner ℝ u.1 v.1 = Real.cos L := by
          dsimp only [L, sphereDist]
          have habs := abs_real_inner_le_norm u.1 v.1
          rw [u.2, v.2, mul_one] at habs
          rw [Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
        rw [hcos]
        have hsin_ne : Real.sin L ≠ 0 := hsin_pos.ne'
        have htrig : Real.sin (L - t) ^ 2 + 2 * Real.sin (L - t) * Real.sin t * Real.cos L +
            Real.sin t ^ 2 = Real.sin L ^ 2 := by
          rw [Real.sin_sub]
          have h1 := Real.sin_sq_add_cos_sq L
          have h2 := Real.sin_sq_add_cos_sq t
          nlinarith
        field_simp [hsin_ne]
        linarith
      nlinarith [norm_nonneg ((Real.sin (L - t) / Real.sin L) • u.1 +
        (Real.sin t / Real.sin L) • v.1)]
    let w : ∀ t ∈ Set.Icc (0 : ℝ) L, SphereVec 2 := fun t ht =>
      ⟨(Real.sin (L - t) / Real.sin L) • u.1 + (Real.sin t / Real.sin L) • v.1, hw_norm t ht⟩
    have hw_dist : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) L) t (ht : t ∈ Set.Icc (0 : ℝ) L),
        sphereDist (w s hs) (w t ht) = |s - t| := by
      intro s hs t ht
      dsimp only [sphereDist, w]
      have hcos : inner ℝ u.1 v.1 = Real.cos L := by
        dsimp only [L, sphereDist]
        have habs := abs_real_inner_le_norm u.1 v.1
        rw [u.2, v.2, mul_one] at habs
        rw [Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
      have hinner : inner ℝ
          ((Real.sin (L - s) / Real.sin L) • u.1 + (Real.sin s / Real.sin L) • v.1)
          ((Real.sin (L - t) / Real.sin L) • u.1 + (Real.sin t / Real.sin L) • v.1) =
          Real.cos |s - t| := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [RCLike.conj_to_real]
        have hvu : inner ℝ v.1 u.1 = Real.cos L := by rw [real_inner_comm, hcos]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, u.2, v.2, one_pow,
          hcos, hvu, Real.cos_abs]
        have hsin_ne : Real.sin L ≠ 0 := hsin_pos.ne'
        have htrig : Real.sin (L - s) * Real.sin (L - t) +
            Real.sin (L - s) * Real.sin t * Real.cos L +
            Real.sin s * Real.sin (L - t) * Real.cos L +
            Real.sin s * Real.sin t = Real.sin L ^ 2 * Real.cos (s - t) := by
          rw [Real.sin_sub, Real.sin_sub, Real.cos_sub]
          have h1 : Real.cos L ^ 2 = 1 - Real.sin L ^ 2 := by linarith [Real.sin_sq_add_cos_sq L]
          calc (Real.sin L * Real.cos s - Real.cos L * Real.sin s) *
                (Real.sin L * Real.cos t - Real.cos L * Real.sin t) +
              (Real.sin L * Real.cos s - Real.cos L * Real.sin s) * Real.sin t * Real.cos L +
              Real.sin s * (Real.sin L * Real.cos t - Real.cos L * Real.sin t) * Real.cos L +
              Real.sin s * Real.sin t
              = Real.sin L ^ 2 * (Real.cos s * Real.cos t) +
                Real.sin s * Real.sin t * (1 - Real.cos L ^ 2) := by ring
            _ = Real.sin L ^ 2 * (Real.cos s * Real.cos t + Real.sin s * Real.sin t) := by
                rw [h1]; ring
        field_simp [hsin_ne]
        linarith [htrig]
      rw [hinner, Real.arccos_cos (abs_nonneg _) (by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])]
    let η : ℝ → GeodesicRay o := fun t =>
      if ht : t ∈ Set.Icc (0 : ℝ) L then Classical.choose (ray_of_flat_dir hcat o hF (w t ht))
      else p
    have hη_spec : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) L),
        ∃ C : ℝ, ∀ r : NNReal, dist (F ((r : ℝ) • (w t ht).1)) (η t r) ≤ C := fun t ht => by
      dsimp only [η]; simp only [ht, ↓reduceDIte]
      exact Classical.choose_spec (ray_of_flat_dir hcat o hF (w t ht))
    have hη_geod : IsTitsGeodesic p q L η := by
      have hη0 : η 0 = p := by
        have h0in : (0 : ℝ) ∈ Set.Icc (0 : ℝ) L := ⟨le_rfl, by linarith⟩
        have hw0 : w 0 h0in = u := by
          apply Subtype.ext; dsimp [w]
          rw [sub_zero, div_self hsin_pos.ne', Real.sin_zero, zero_div, zero_smul, add_zero, one_smul]
        have ha : titsAngle (η 0) p = 0 := by
          rw [flat_ray_titsAngle_eq_sphereDist hcat hF (hη_spec 0 h0in) hu, hw0]
          dsimp [sphereDist]; rw [real_inner_self_eq_norm_sq, u.2, one_pow, Real.arccos_one]
        exact (titsAngle_eq_zero_iff hinputs hcat _ _).mp ha
      have hηL : η L = q := by
        have hLin : L ∈ Set.Icc (0 : ℝ) L := ⟨by linarith, le_rfl⟩
        have hwL : w L hLin = v := by
          apply Subtype.ext; dsimp [w]
          rw [sub_self, Real.sin_zero, zero_div, zero_smul, zero_add, div_self hsin_pos.ne', one_smul]
        have ha : titsAngle (η L) q = 0 := by
          rw [flat_ray_titsAngle_eq_sphereDist hcat hF (hη_spec L hLin) hv, hwL]
          dsimp [sphereDist]; rw [real_inner_self_eq_norm_sq, v.2, one_pow, Real.arccos_one]
        exact (titsAngle_eq_zero_iff hinputs hcat _ _).mp ha
      refine ⟨by linarith, hη0, hηL, fun s hs t ht => ?_⟩
      have hang : titsAngle (η s) (η t) = |s - t| := by
        rw [flat_ray_titsAngle_eq_sphereDist hcat hF (hη_spec s hs) (hη_spec t ht), hw_dist s hs t ht]
      have hlt_st : titsAngle (η s) (η t) < Real.pi := by
        rw [hang]; rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rw [titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hcat hlt_st, hang]
    obtain ⟨γ₀, _, hγ₀_uniq⟩ := hcat1.2.2.2.2.2.2.2.1 p q hlt
    intro t ht
    have htL : t ∈ Set.Icc (0 : ℝ) L := by rwa [hL_eq]
    have h1 := hγ₀_uniq γ hγ t ht
    have h2 := hγ₀_uniq η (by rwa [← hL_eq]) t ht
    rw [h1, ← h2]
    exact (mem_flatBoundary_iff_dir hcat o hF (η t)).mpr ⟨w t htL, hη_spec t htL⟩

/-! ### Section 1: `lem:rt_ends_in_S` — Axis Endpoints Lie in `S = supp ν` -/

/-- **Lemma `lem:rt_ends_in_S`:** If `H ≤ Γ` contains no nonabelian free subgroup, then for
every hyperbolic element `g ∈ H` with axis `c` and parallel-set data from `bh99_geometric_semisimple`,
both axis endpoints `g^+, g^-` lie in `S = supp ν`. -/
theorem lemma_rt_ends_in_S {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs) (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) [Countable H] (hfg : Group.FG H) (o : X)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o) (ℓ : ℝ) (hℓ : 0 < ℓ) (hlin : HasLinearDrift μ o ℓ)
    (rw : RandomWalkHittingData hact.1 (fun h : H => hact.2.1 h.1) o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H)
    (g : H) (c : ℝ → X) (τ : ℝ) (Y_g : Set X) (o_Y : Y_g) (P_emb : ℝ → Y_g → X)
    (g_bar : Y_g → Y_g)
    (hc : IsGeodesicLine c) (hτ : 0 < τ) (hg_axis : ∀ t : ℝ, (g : Γ) • c t = c (t + τ))
    (hY_conv : IsClosedConvex Y_g) (hP0 : ∀ y : Y_g, P_emb 0 y = y.1)
    (hPc : ∀ t : ℝ, P_emb t o_Y = c t)
    (hP_dist : ∀ s t : ℝ, ∀ x y : Y_g,
      dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2)
    (hg_bar_isom : Isometry g_bar) (hg_bar_fix : g_bar o_Y = o_Y)
    (hg_prod : ∀ (t : ℝ) (y : Y_g), (g : Γ) • P_emb t y = P_emb (t + τ) (g_bar y))
    (g_pos g_neg : GeodesicRay o) (hends : LineHasEndpoints c g_pos g_neg)
    (hparallel_bd : ∀ q : GeodesicRay o, titsAngle g_pos q + titsAngle q g_neg = Real.pi →
      q = g_pos ∨ q = g_neg ∨
      ∃ (y : GeodesicRay o_Y) (θ : ℝ), 0 < θ ∧ θ < Real.pi ∧
        ∃ C : ℝ, ∀ t : NNReal,
          dist (P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
            (q t) ≤ C) :
    g_pos ∈ hitSupport rw.ν ∧ g_neg ∈ hitSupport rw.ν := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have _ : T2Space (GeodesicRay o) := ray_t2Space o
  have _ : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hact.1 o
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hiso : ∀ h : H, Isometry (fun x : X => h • x) := fun h => hact.2.1 h.1
  have hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X :=
    ⟨Γ, inferInstance, inferInstance, ⟨hact.2.1, hact.2.2.2⟩⟩
  have hcat1 := hinputs.bh99_cat1_tits o hact.1
  obtain ⟨c_pos', c_neg', hc_ends', hc_pi'⟩ := exists_line_endpoints hact.1 o hc
  have hgn_pi : titsAngle g_pos g_neg = Real.pi := by
    have h1 : g_pos = c_pos' := by
      obtain ⟨C₁, hC₁⟩ := hends.1; obtain ⟨C₂, hC₂⟩ := hc_ends'.1
      refine ray_eq_of_bdd_dist hact.1 ⟨C₁ + C₂, fun t => ?_⟩
      have ha := hC₁ t; rw [dist_comm] at ha
      linarith [dist_triangle (g_pos t) (c (t : ℝ)) (c_pos' t), hC₂ t]
    have h2 : g_neg = c_neg' := by
      obtain ⟨C₁, hC₁⟩ := hends.2; obtain ⟨C₂, hC₂⟩ := hc_ends'.2
      refine ray_eq_of_bdd_dist hact.1 ⟨C₁ + C₂, fun t => ?_⟩
      have ha := hC₁ t; rw [dist_comm] at ha
      linarith [dist_triangle (g_neg t) (c (-(t : ℝ))) (c_neg' t), hC₂ t]
    rw [h1, h2]; exact hc_pi'
  obtain ⟨T_pos, T_neg, _, _, hT_pres, hT_bd, _, hT_ang⟩ :=
    lemma_rt_operators hact.1 hiso o g c τ Y_g o_Y P_emb g_bar
      hc hτ hg_axis hY_conv hP0 hPc hP_dist hg_bar_isom hg_bar_fix hg_prod
      g_pos g_neg hends hparallel_bd
  obtain ⟨_, hS_ae_pi⟩ :=
    proposition_rt_minimal hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw hnoF
  have hS_cl : IsClosed (hitSupport rw.ν) := isClosed_hitSupport rw.ν
  have hS_ne : (hitSupport rw.ν).Nonempty := hitSupport_nonempty hact.1 rw.ν
  have hS_arcs : ∀ p ∈ hitSupport rw.ν, ∀ ζ ∈ hitSupport rw.ν, titsAngle p ζ = Real.pi →
      ∃ γ : ℝ → GeodesicRay o, IsTitsGeodesic p ζ Real.pi γ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, γ t ∈ hitSupport rw.ν := by
    have hprop := proposition_rt_arcs hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw hnoF
      (hitSupport rw.ν) Set.Subset.rfl hS_ne hS_cl rw.hitSupport_invariant Real.pi
      (by linarith [Real.pi_pos]) le_rfl hS_ae_pi (fun _ _ _ _ => titsAngle_le_pi _ _)
    intro p hp ζ hζ hpi
    obtain ⟨γ, hγ, hγS, _⟩ := hprop.2 p hp ζ hζ hpi
    exact ⟨γ, hγ, hγS⟩
  have prove_end : ∀ (end1 end2 : GeodesicRay o) (T : GeodesicRay o → GeodesicRay o),
      titsAngle end1 end2 = Real.pi →
      (∀ p ∈ hitSupport rw.ν, T p ∈ hitSupport rw.ν) →
      (∀ p : GeodesicRay o, titsAngle end1 (T p) + titsAngle (T p) end2 = Real.pi) →
      (∀ p : GeodesicRay o, titsAngle end2 (T p) = titsAngle end2 p) →
      end1 ∈ hitSupport rw.ν := by
    intro end1 end2 T hend_pi hT_S hT_sum hT_ang2
    let K : Set (GeodesicRay o) :=
      hitSupport rw.ν ∩ {q | titsAngle end1 q + titsAngle q end2 = Real.pi}
    have hK_ne : K.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hS_ne
      exact ⟨T p₀, hT_S p₀ hp₀, hT_sum p₀⟩
    have hK_cl : IsClosed K := by
      have hset : {q : GeodesicRay o | titsAngle end1 q + titsAngle q end2 = Real.pi} =
          {q | titsAngle end1 q + titsAngle q end2 ≤ Real.pi} := by
        ext q; simp only [Set.mem_ofPred_eq]
        exact ⟨le_of_eq, fun h => le_antisymm h (pi_le_titsAngle_add_of_eq_pi hact.1 hend_pi)⟩
      dsimp only [K]
      rw [hset]
      refine hS_cl.inter (IsSeqClosed.isClosed fun u q hu hlim => ?_)
      have h1 : ∀ n, titsAngle end1 (u n) ∈ Set.Icc (0 : ℝ) Real.pi :=
        fun n => ⟨titsAngle_nonneg _ _, titsAngle_le_pi _ _⟩
      obtain ⟨a₁, -, φ, hφ, ha₁⟩ := isCompact_Icc.tendsto_subseq h1
      have h2 : ∀ k, titsAngle (u (φ k)) end2 ∈ Set.Icc (0 : ℝ) Real.pi :=
        fun k => ⟨titsAngle_nonneg _ _, titsAngle_le_pi _ _⟩
      obtain ⟨a₂, -, ψ, hψ, ha₂⟩ := isCompact_Icc.tendsto_subseq h2
      have hle1 : titsAngle end1 q ≤ a₁ :=
        titsAngle_le_of_tendsto_lim tendsto_const_nhds (hlim.comp (hφ.comp hψ).tendsto_atTop)
          (ha₁.comp hψ.tendsto_atTop)
      have hle2 : titsAngle q end2 ≤ a₂ :=
        titsAngle_le_of_tendsto_lim (hlim.comp (hφ.comp hψ).tendsto_atTop) tendsto_const_nhds ha₂
      have hsum : a₁ + a₂ ≤ Real.pi :=
        le_of_tendsto ((ha₁.comp hψ.tendsto_atTop).add ha₂)
          (Eventually.of_forall fun k => hu (φ (ψ k)))
      change titsAngle end1 q + titsAngle q end2 ≤ Real.pi
      linarith
    have hK_comp : IsCompact K := hK_cl.isCompact
    have hcont : ContinuousOn (fun q : GeodesicRay o => titsAngle end2 q) K := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun ⟨q, hqK⟩ => ?_
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let U : Set K := Subtype.val ⁻¹'
        ({p : GeodesicRay o | titsAngle end2 q - ε < titsAngle end2 p} ∩
         {p : GeodesicRay o | titsAngle end1 q - ε < titsAngle end1 p})
      have hU_open : IsOpen U :=
        ((isOpen_titsAngle_right_gt o end2 _).inter
          (isOpen_titsAngle_right_gt o end1 _)).preimage continuous_subtype_val
      have hq_mem : (⟨q, hqK⟩ : K) ∈ U := by
        show titsAngle end2 q - ε < titsAngle end2 q ∧ titsAngle end1 q - ε < titsAngle end1 q
        exact ⟨by linarith, by linarith⟩
      refine Filter.mem_of_superset (hU_open.mem_nhds hq_mem) fun ⟨p, hpK⟩ hpU => ?_
      change dist (titsAngle end2 p) (titsAngle end2 q) < ε
      rw [Real.dist_eq, abs_lt]
      have hq_sum : titsAngle end1 q + titsAngle q end2 = Real.pi := hqK.2
      have hp_sum : titsAngle end1 p + titsAngle p end2 = Real.pi := hpK.2
      have h1 : titsAngle end2 q - ε < titsAngle end2 p := hpU.1
      have h2 : titsAngle end1 q - ε < titsAngle end1 p := hpU.2
      rw [titsAngle_symm q end2] at hq_sum
      rw [titsAngle_symm p end2] at hp_sum
      constructor <;> linarith
    obtain ⟨q₀, hq₀K, hq₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont
    let α₀ : ℝ := titsAngle end2 q₀
    have hS_le : ∀ p ∈ hitSupport rw.ν, titsAngle end2 p ≤ α₀ := fun p hp => by
      rw [← hT_ang2 p]
      exact hq₀_max ⟨hT_S p hp, hT_sum p⟩
    by_cases hα₀_pi : α₀ = Real.pi
    · have h1 : titsAngle end1 q₀ = 0 := by
        have hsum : titsAngle end1 q₀ + titsAngle q₀ end2 = Real.pi := hq₀K.2
        rw [titsAngle_symm q₀ end2] at hsum
        dsimp only [α₀] at hα₀_pi
        linarith
      have hq₀_eq : end1 = q₀ := (titsAngle_eq_zero_iff hinputs hact.1 end1 q₀).mp h1
      rw [hq₀_eq]; exact hq₀K.1
    · exfalso
      have hα₀_lt : α₀ < Real.pi := lt_of_le_of_ne (titsAngle_le_pi _ _) hα₀_pi
      have hα₀_pos : 0 < α₀ := by
        by_contra hle; push Not at hle
        have hα₀_zero : α₀ = 0 := le_antisymm hle (titsAngle_nonneg _ _)
        have hS_sing : ∀ p ∈ hitSupport rw.ν, p = end2 := fun p hp => by
          have : titsAngle end2 p = 0 := le_antisymm ((hS_le p hp).trans hα₀_zero.le) (titsAngle_nonneg _ _)
          exact ((titsAngle_eq_zero_iff hinputs hact.1 end2 p).mp this).symm
        have hS_full : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.1 ∈ hitSupport rw.ν ∧ p.2 ∈ hitSupport rw.ν := by
          have hmeas : MeasurableSet (hitSupport rw.ν ×ˢ hitSupport rw.ν) :=
            hS_cl.measurableSet.prod hS_cl.measurableSet
          rw [ae_iff]
          have hEq : {a : GeodesicRay o × GeodesicRay o |
              ¬(a.1 ∈ hitSupport rw.ν ∧ a.2 ∈ hitSupport rw.ν)} =
              (hitSupport rw.ν ×ˢ hitSupport rw.ν)ᶜ := by ext ⟨a, b⟩; simp
          rw [hEq, prob_compl_eq_zero_iff hmeas, Measure.prod_prod,
            measure_hitSupport_eq_one hact.1 rw.ν, mul_one]
        obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ := (hS_full.and rw.antipodal_ae).exists
        rw [hS_sing u hu, hS_sing v hv, titsAngle_self] at huv
        linarith [Real.pi_pos]
      have hq₀_end2 : titsAngle q₀ end2 = α₀ := by rw [titsAngle_symm]
      obtain ⟨σ₀, hσ₀_geod, hσ₀_uniq⟩ :=
        hcat1.2.2.2.2.2.2.2.1 q₀ end2 (by rw [hq₀_end2]; exact hα₀_lt)
      rw [hq₀_end2] at hσ₀_geod hσ₀_uniq
      let A : Set (GeodesicRay o) := {ζ ∈ hitSupport rw.ν | titsAngle q₀ ζ = Real.pi}
      have hA_one : rw.ν A = 1 := by
        have hS_ae : ∀ᵐ ζ ∂rw.ν, ζ ∈ hitSupport rw.ν := by
          rw [ae_iff]; exact measure_hitSupport_compl_eq_zero hact.1 rw.ν
        have hA_ae : ∀ᵐ ζ ∂rw.ν, ζ ∈ A := by
          filter_upwards [hS_ae, hS_ae_pi q₀ hq₀K.1] with ζ h1 h2
          exact ⟨h1, h2⟩
        have hmeas : MeasurableSet A :=
          hS_cl.measurableSet.inter ((measurable_titsAngle hact.1 o).comp
            (measurable_const.prodMk measurable_id) (measurableSet_singleton Real.pi))
        rw [← prob_compl_eq_zero_iff hmeas]
        rwa [ae_iff] at hA_ae
      let x : ℕ → GeodesicRay o := fun n => σ₀ (1 / ((n : ℝ) + 1))
      let I : Set ℕ := {n : ℕ | 1 / ((n : ℝ) + 1) < α₀ ∧ x n ∈ hitSupport rw.ν}
      let E : ℕ → Set (GeodesicRay o) := fun n =>
        {ζ ∈ hitSupport rw.ν | titsAngle (x n) ζ ≤ Real.pi - 1 / ((n : ℝ) + 1)}
      have hA_sub : A ⊆ ⋃ n ∈ I, E n := by
        intro ζ hζA
        obtain ⟨γ, hγ_geod, hγ_S⟩ := hS_arcs q₀ hq₀K.1 ζ hζA.1 hζA.2
        let t_step : ℝ := min ((Real.pi - α₀) / 2) (Real.pi / 2)
        have ht_pos : 0 < t_step := lt_min (by linarith) (by linarith [Real.pi_pos])
        have ht_le_pi : t_step ≤ Real.pi := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
        have hsum_lt : α₀ + t_step < Real.pi := by
          have : t_step ≤ (Real.pi - α₀) / 2 := min_le_left _ _
          linarith
        have hmeet : ∃ s ∈ Set.Ioc (0 : ℝ) α₀, ∃ u ∈ Set.Ioc (0 : ℝ) t_step, σ₀ s = γ u := by
          by_contra hdisj
          push Not at hdisj
          have hγ_sub : IsTitsGeodesic q₀ (γ t_step) t_step γ := by
            have := isTitsGeodesic_sub hγ_geod le_rfl ht_pos.le ht_le_pi
            simpa [hγ_geod.2.1] using this
          have hcat_res := lemma_rt_tripod_concat hinputs hact.1 hcoc hrank hσ₀_geod hγ_sub hsum_lt hdisj
          have hle := hS_le (γ t_step) (hγ_S t_step ⟨ht_pos.le, ht_le_pi⟩)
          linarith [hcat_res.1]
        obtain ⟨s, ⟨hs0, hsα⟩, u, ⟨hu0, hut⟩, hsu⟩ := hmeet
        have hs_lt_pi : s < Real.pi := lt_of_le_of_lt hsα hα₀_lt
        have hu_lt_pi : u < Real.pi := lt_of_le_of_lt hut (by linarith)
        have hdist_su : s = u := by
          have h1 := hσ₀_geod.2.2.2 0 ⟨le_rfl, hα₀_pos.le⟩ s ⟨hs0.le, hsα⟩
          have h2 := hγ_geod.2.2.2 0 ⟨le_rfl, Real.pi_pos.le⟩ u ⟨hu0.le, hu_lt_pi.le⟩
          rw [hσ₀_geod.2.1, zero_sub, abs_neg, abs_of_pos hs0] at h1
          rw [hγ_geod.2.1, zero_sub, abs_neg, abs_of_pos hu0] at h2
          rw [hsu] at h1
          have heq := h1.symm.trans h2
          exact (ENNReal.ofReal_eq_ofReal_iff hs0.le hu0.le).mp heq
        subst hdist_su
        have hseg_eq : ∀ r ∈ Set.Icc (0 : ℝ) s, σ₀ r = γ r := by
          have hang_q0_s : titsAngle q₀ (σ₀ s) = s := by
            have h1 := hσ₀_geod.2.2.2 0 ⟨le_rfl, hα₀_pos.le⟩ s ⟨hs0.le, hsα⟩
            rw [hσ₀_geod.2.1, zero_sub, abs_neg, abs_of_pos hs0] at h1
            exact titsAngle_eq_of_titsDist_eq hinputs hact.1 hs0.le hs_lt_pi.le h1
          obtain ⟨η, _, hη_uniq⟩ := hcat1.2.2.2.2.2.2.2.1 q₀ (σ₀ s) (by rw [hang_q0_s]; exact hs_lt_pi)
          rw [hang_q0_s] at hη_uniq
          have hσ_sub : IsTitsGeodesic q₀ (σ₀ s) s σ₀ := by
            have := isTitsGeodesic_sub hσ₀_geod le_rfl hs0.le hsα
            simpa [hσ₀_geod.2.1] using this
          have hγ_sub : IsTitsGeodesic q₀ (σ₀ s) s γ := by
            have := isTitsGeodesic_sub hγ_geod le_rfl hs0.le hs_lt_pi.le
            simpa [hγ_geod.2.1, hsu] using this
          intro r hr
          rw [hη_uniq σ₀ hσ_sub r hr, hη_uniq γ hγ_sub r hr]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hs0 hα₀_pos)
        have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hn_s : 1 / ((n : ℝ) + 1) < s := lt_of_lt_of_le hn (min_le_left _ _)
        have hn_α : 1 / ((n : ℝ) + 1) < α₀ := lt_of_lt_of_le hn (min_le_right _ _)
        have hxn_eq : x n = γ (1 / ((n : ℝ) + 1)) :=
          hseg_eq (1 / ((n : ℝ) + 1)) ⟨hn_pos.le, hn_s.le⟩
        have hxn_S : x n ∈ hitSupport rw.ν := by
          rw [hxn_eq]; exact hγ_S _ ⟨hn_pos.le, le_trans hn_s.le hs_lt_pi.le⟩
        have hxn_ang : titsAngle (x n) ζ ≤ Real.pi - 1 / ((n : ℝ) + 1) := by
          rw [hxn_eq]
          have h1 := hγ_geod.2.2.2 (1 / ((n : ℝ) + 1)) ⟨hn_pos.le, le_trans hn_s.le hs_lt_pi.le⟩
            Real.pi ⟨Real.pi_pos.le, le_rfl⟩
          rw [hγ_geod.2.2.1] at h1
          have habs : |1 / ((n : ℝ) + 1) - Real.pi| = Real.pi - 1 / ((n : ℝ) + 1) := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hn_α, hα₀_lt])]
          rw [habs] at h1
          exact titsAngle_le_of_titsDist_le hinputs hact.1 (by linarith [hn_α, hα₀_lt]) h1.le
        exact Set.mem_biUnion ⟨hn_α, hxn_S⟩ ⟨hζA.1, hxn_ang⟩
      have hE_zero : ∀ n ∈ I, rw.ν (E n) = 0 := by
        intro n hnI
        have hae := hS_ae_pi (x n) hnI.2
        have hsub : E n ⊆ {ζ : GeodesicRay o | titsAngle (x n) ζ ≠ Real.pi} := by
          intro ζ hζE hpi
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith [hζE.2]
        have h0 : rw.ν {ζ : GeodesicRay o | titsAngle (x n) ζ ≠ Real.pi} = 0 := by
          rwa [ae_iff] at hae
        exact le_antisymm ((measure_mono hsub).trans h0.le) bot_le
      have hunion_zero : rw.ν (⋃ n ∈ I, E n) = 0 :=
        (measure_biUnion_null_iff (Set.to_countable I)).mpr hE_zero
      have h1_le_0 : (1 : ENNReal) ≤ 0 := by
        calc (1 : ENNReal) = rw.ν A := hA_one.symm
          _ ≤ rw.ν (⋃ n ∈ I, E n) := measure_mono hA_sub
          _ = 0 := hunion_zero
      exact absurd h1_le_0 (by simp)
  refine ⟨prove_end g_pos g_neg T_pos hgn_pi
      (fun p hp => (hT_pres _ hS_cl rw.hitSupport_invariant p hp).1)
      (fun p => (hT_bd p).1)
      (fun p => (hT_ang p).1),
    prove_end g_neg g_pos T_neg (by rw [titsAngle_symm]; exact hgn_pi)
      (fun p hp => (hT_pres _ hS_cl rw.hitSupport_invariant p hp).2)
      (fun p => by
        have h := (hT_bd p).2
        rw [titsAngle_symm g_neg (T_neg p), titsAngle_symm (T_neg p) g_pos]
        linarith)
      (fun p => (hT_ang p).2)⟩

/-! ### Section 2: `prop:rt_sphere_in_S` — Extracting a Flat Plane `F ⊂ P(c)` with `∂F ⊂ S` -/

private lemma exists_line_between_rays_of_discrete_tits {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) {o_Y : Y} (y z : GeodesicRay o_Y) (hyz : y ≠ z)
    (hdisc : ∀ p q : GeodesicRay o_Y, p ≠ q → titsAngle p q = Real.pi) :
    ∃ ℓ : ℝ → Y, IsGeodesicLine ℓ ∧ LineHasEndpoints ℓ y z := by
  have hseg : ∀ n : ℕ, ∃ γ : ℝ → Y, IsGeodesicSegment (y n) (z n) γ :=
    fun n => hcat.1 (y n) (z n)
  choose γ hγ using hseg
  have hseg_cl : ∀ n : ℕ, IsClosed (γ n '' Set.Icc (0 : ℝ) 1) := fun n =>
    (isCompact_Icc.image_of_continuousOn (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ => ?_
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let D := dist (y n) (z n)
      by_cases hD : D = 0
      · refine Filter.Eventually.of_forall fun ⟨t, ht⟩ => ?_
        have := (hγ n).2.2 t ht s hs
        dsimp only [D] at hD
        rw [hD, mul_zero] at this
        simpa [this] using hε
      · have hDpos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD)
        have hball : Metric.ball (⟨s, hs⟩ : Set.Icc (0 : ℝ) 1) (ε / D) ∈ nhds ⟨s, hs⟩ :=
          Metric.ball_mem_nhds _ (div_pos hε hDpos)
        refine Filter.mem_of_superset hball fun ⟨t, ht⟩ htb => ?_
        have hlt : |t - s| < ε / D := by
          simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using htb
        change dist (γ n t) (γ n s) < ε
        rw [(hγ n).2.2 t ht s hs]
        exact (lt_div_iff₀ hDpos).mp hlt)).isClosed
  have hseg_conv : ∀ n : ℕ, IsClosedConvex (γ n '' Set.Icc (0 : ℝ) 1) := fun n => by
    refine ⟨hseg_cl n, ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ α hα t ht
    let α' : ℝ → Y := fun u => γ n ((1 - u) * s₁ + u * s₂)
    have hα' : IsGeodesicSegment (γ n s₁) (γ n s₂) α' := by
      refine ⟨by simp [α'], by simp [α'], fun u₁ hu₁ u₂ hu₂ => ?_⟩
      dsimp only [α']
      have h1 : (1 - u₁) * s₁ + u₁ * s₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hu₁.1, hu₁.2, hs₁.1, hs₂.1], by nlinarith [hu₁.1, hu₁.2, hs₁.2, hs₂.2]⟩
      have h2 : (1 - u₂) * s₁ + u₂ * s₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hu₂.1, hu₂.2, hs₁.1, hs₂.1], by nlinarith [hu₂.1, hu₂.2, hs₁.2, hs₂.2]⟩
      rw [(hγ n).2.2 _ h1 _ h2, (hγ n).2.2 s₁ hs₁ s₂ hs₂]
      have halg : ((1 - u₁) * s₁ + u₁ * s₂) - ((1 - u₂) * s₁ + u₂ * s₂) = (u₁ - u₂) * (s₂ - s₁) := by ring
      rw [halg, abs_mul, abs_sub_comm s₂ s₁, mul_assoc]
    have heq : α t = α' t := by
      have h0 := dist_geodesic_le_of_same_origin hcat hα hα' ht
      rw [dist_self, mul_zero] at h0
      exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
    rw [heq]
    exact ⟨(1 - t) * s₁ + t * s₂,
      ⟨by nlinarith [ht.1, ht.2, hs₁.1, hs₂.1], by nlinarith [ht.1, ht.2, hs₁.2, hs₂.2]⟩, rfl⟩
  have hseg_ne : ∀ n : ℕ, (γ n '' Set.Icc (0 : ℝ) 1).Nonempty :=
    fun n => ⟨y n, 0, ⟨le_rfl, zero_le_one⟩, (hγ n).1⟩
  let m : ℕ → Y := fun n => nearestProj (hseg_cl n) (hseg_ne n) o_Y
  have hm_mem : ∀ n : ℕ, m n ∈ γ n '' Set.Icc (0 : ℝ) 1 :=
    fun n => nearestProj_mem (hseg_cl n) (hseg_ne n) o_Y
  choose tm htm_icc htm_eq using hm_mem
  have hm_min : ∀ n (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → dist o_Y (m n) ≤ dist o_Y (γ n s) :=
    fun n s hs => nearestProj_le (hseg_cl n) (hseg_ne n) o_Y ⟨s, hs, rfl⟩
  have hm_pyth : ∀ n (q : GeodesicRay o_Y) (s_end : ℝ), s_end ∈ Set.Icc (0 : ℝ) 1 →
      γ n s_end = q n →
      dist o_Y (m n) ^ 2 + dist (m n) (q n) ^ 2 ≤ ((n : ℝ)) ^ 2 := by
    intro n q s_end hs_end hq_end
    have hsq := nearest_proj_sq_add_le hcat (hseg_conv n) (nearestProj_mem (hseg_cl n) (hseg_ne n) o_Y)
      (fun x hx => nearestProj_le (hseg_cl n) (hseg_ne n) o_Y hx) ⟨s_end, hs_end, hq_end⟩
    have hq_dist : dist o_Y (q n) = (n : ℝ) := by
      rw [dist_comm]; simpa using ray_dist_base q (n : NNReal)
    rwa [hq_dist] at hsq
  have hm_bdd : ∃ R : ℝ, ∀ n : ℕ, dist o_Y (m n) ≤ R := by
    by_contra hunb
    push Not at hunb
    have hex : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ (k : ℝ) + 1 < dist o_Y (m n) := by
      intro k
      by_contra hnone; push Not at hnone
      have hfin : ∃ M : ℝ, ∀ i < k, dist o_Y (m i) ≤ M :=
        ⟨∑ i ∈ Finset.range k, dist o_Y (m i), fun i hi =>
          Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_range.mpr hi)⟩
      obtain ⟨M, hM⟩ := hfin
      obtain ⟨n, hn⟩ := hunb (max ((k : ℝ) + 1) M)
      by_cases hnk : k ≤ n
      · linarith [hnone n hnk, le_max_left ((k : ℝ) + 1) M]
      · linarith [hM n (Nat.lt_of_not_ge hnk), le_max_right ((k : ℝ) + 1) M]
    choose idx hidx_ge hidx_gt using hex
    have hinf : Tendsto (fun k => dist o_Y (m (idx k))) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨K, hK⟩ := exists_nat_gt B
      exact ⟨K, fun k hk => le_trans hK.le (by
        have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith [hidx_gt k])⟩
    obtain ⟨φ, w, hφ, hw_lim⟩ := exists_tendstoRay_subseq hcat hinf
    have hang_le : ∀ (q : GeodesicRay o_Y) (s_end : ℝ), s_end ∈ Set.Icc (0 : ℝ) 1 →
        (∀ n, γ n s_end = q n) → titsAngle w q ≤ Real.pi / 2 := by
      intro q s_end hs_end hq_end
      have hsin_le : Real.sin (titsAngle w q / 2) ≤ Real.sin (Real.pi / 4) := by
        rw [sin_half_titsAngle]
        refine ciSup_le fun r => ?_
        have hr_pos : 0 < r.1 := r.2
        let r' : NNReal := ⟨r.1, hr_pos.le⟩
        have hlim_r : Tendsto (fun j => rayProj hcat o_Y (m (idx (φ j))) r') atTop (nhds (w r')) :=
          (tendstoRay_iff_rayProj hcat).mp hw_lim |>.2 r'
        have hdist_lim : Tendsto (fun j => dist (rayProj hcat o_Y (m (idx (φ j))) r') (q r'))
            atTop (nhds (dist (w r') (q r'))) :=
          (continuous_id.dist continuous_const).continuousAt.tendsto.comp hlim_r
        have hle_ev : ∀ᶠ j in atTop, dist (rayProj hcat o_Y (m (idx (φ j))) r') (q r') ≤
            Real.sqrt 2 * r.1 := by
          obtain ⟨J, hJ⟩ := exists_nat_gt r.1
          filter_upwards [eventually_ge_atTop J] with j hj
          let n := idx (φ j)
          have hnj : (j : ℝ) ≤ (n : ℝ) := by
            have h1 : j ≤ φ j := hφ.id_le j
            exact_mod_cast le_trans h1 (hidx_ge (φ j))
          have hr_lt_n : r.1 < (n : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le hJ (Nat.cast_le.mpr hj)) hnj
          have hr_lt_d : r.1 < dist o_Y (m n) := by
            have h1 : (j : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.mpr (hφ.id_le j)
            have h2 := hidx_gt (φ j)
            have h3 : (J : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
            linarith
          have hd_pos : 0 < dist o_Y (m n) := lt_trans hr_pos hr_lt_d
          have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hr_pos hr_lt_n
          have hcat_cmp := hcat.2 o_Y (m n) (q n) (geoSeg hcat o_Y (m n))
            (fun t => q (Real.toNNReal (t * ((n : NNReal) : ℝ))))
            (geoSeg_spec hcat o_Y (m n)) (seg_of_ray q (n : NNReal))
            (r.1 / dist o_Y (m n)) ⟨div_nonneg hr_pos.le hd_pos.le, (div_le_one hd_pos).mpr hr_lt_d.le⟩
            (r.1 / (n : ℝ)) ⟨div_nonneg hr_pos.le hn_pos.le, (div_le_one hn_pos).mpr hr_lt_n.le⟩
          have hleft1 : geoSeg hcat o_Y (m n) (r.1 / dist o_Y (m n)) = rayProj hcat o_Y (m n) r' := by
            change geoSeg hcat o_Y (m n) (r.1 / dist o_Y (m n)) =
              geoSeg hcat o_Y (m n) (min 1 (r.1 / dist o_Y (m n)))
            rw [min_eq_right ((div_le_one hd_pos).mpr hr_lt_d.le)]
          have hleft2 : q (Real.toNNReal ((r.1 / (n : ℝ)) * ((n : NNReal) : ℝ))) = q r' := by
            congr 1; apply Subtype.ext
            change ((Real.toNNReal ((r.1 / (n : ℝ)) * (n : ℝ)) : NNReal) : ℝ) = r.1
            rw [Real.coe_toNNReal _ (mul_nonneg (div_nonneg hr_pos.le hn_pos.le) (Nat.cast_nonneg n))]
            exact div_mul_cancel₀ _ hn_pos.ne'
          rw [hleft1, hleft2] at hcat_cmp
          have hqn : dist o_Y (q n) = (n : ℝ) := by rw [dist_comm]; simpa using ray_dist_base q (n : NNReal)
          rw [hqn] at hcat_cmp
          have hpyth := hm_pyth n q s_end hs_end (hq_end n)
          have htu_pos : 0 ≤ (r.1 / dist o_Y (m n)) * (r.1 / (n : ℝ)) := by positivity
          have hstep : dist (rayProj hcat o_Y (m n) r') (q r') ^ 2 ≤ 2 * r.1 ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left
              (show dist (m n) (q n) ^ 2 ≤ (n : ℝ) ^ 2 - dist o_Y (m n) ^ 2 by linarith) htu_pos
            have halg : ((r.1 / dist o_Y (m n)) ^ 2 - (r.1 / dist o_Y (m n)) * (r.1 / (n : ℝ))) *
                  dist o_Y (m n) ^ 2 +
                ((r.1 / (n : ℝ)) ^ 2 - (r.1 / dist o_Y (m n)) * (r.1 / (n : ℝ))) * (n : ℝ) ^ 2 +
                (r.1 / dist o_Y (m n)) * (r.1 / (n : ℝ)) * ((n : ℝ) ^ 2 - dist o_Y (m n) ^ 2) =
                2 * r.1 ^ 2 - 2 * r.1 ^ 2 * (dist o_Y (m n) / (n : ℝ)) := by
              field_simp [hd_pos.ne', hn_pos.ne']; ring
            have hnonneg : 0 ≤ 2 * r.1 ^ 2 * (dist o_Y (m n) / (n : ℝ)) := by positivity
            linarith
          have hsq2 : (Real.sqrt 2 * r.1) ^ 2 = 2 * r.1 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
          nlinarith [dist_nonneg (x := rayProj hcat o_Y (m n) r') (y := q r'),
            mul_nonneg (Real.sqrt_nonneg 2) hr_pos.le]
        have hlim_le : dist (w r') (q r') ≤ Real.sqrt 2 * r.1 :=
          le_of_tendsto hdist_lim hle_ev
        rw [Real.sin_pi_div_four]
        have hdiv : dist (w r') (q r') / (2 * r.1) ≤ Real.sqrt 2 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        exact hdiv
      have harc := Real.arcsin_le_arcsin hsin_le
      rw [Real.arcsin_sin (by linarith [titsAngle_nonneg w q, Real.pi_pos])
            (by linarith [titsAngle_le_pi w q]),
          Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at harc
      linarith
    have hwy : titsAngle w y ≤ Real.pi / 2 := hang_le y 0 ⟨le_rfl, zero_le_one⟩ (fun n => (hγ n).1)
    have hwz : titsAngle w z ≤ Real.pi / 2 := hang_le z 1 ⟨zero_le_one, le_rfl⟩ (fun n => (hγ n).2.1)
    have hwy_eq : w = y := by
      by_contra hne; have := hdisc w y hne; linarith [Real.pi_pos]
    have hwz_eq : w = z := by
      by_contra hne; have := hdisc w z hne; linarith [Real.pi_pos]
    exact hyz (hwy_eq.symm.trans hwz_eq)
  obtain ⟨R, hR⟩ := hm_bdd
  let D : ℕ → ℝ := fun n => dist (y n) (z n)
  let dy : ℕ → ℝ := fun n => dist (m n) (y n)
  let dz : ℕ → ℝ := fun n => dist (m n) (z n)
  have hdy_ge : ∀ n : ℕ, (n : ℝ) - R ≤ dy n := fun n => by
    have h1 : dist o_Y (y n) = (n : ℝ) := by rw [dist_comm]; simpa using ray_dist_base y (n : NNReal)
    have h2 := dist_triangle o_Y (m n) (y n)
    linarith [hR n]
  have hdz_ge : ∀ n : ℕ, (n : ℝ) - R ≤ dz n := fun n => by
    have h1 : dist o_Y (z n) = (n : ℝ) := by rw [dist_comm]; simpa using ray_dist_base z (n : NNReal)
    have h2 := dist_triangle o_Y (m n) (z n)
    linarith [hR n]
  have hD_eq : ∀ n : ℕ, dy n + dz n = D n := fun n => by
    dsimp only [dy, dz, D]
    have h1 := (hγ n).2.2 (tm n) (htm_icc n) 0 ⟨le_rfl, zero_le_one⟩
    have h2 := (hγ n).2.2 (tm n) (htm_icc n) 1 ⟨zero_le_one, le_rfl⟩
    rw [htm_eq n, (hγ n).1, sub_zero, abs_of_nonneg (htm_icc n).1] at h1
    rw [htm_eq n, (hγ n).2.1, abs_sub_comm, abs_of_nonneg (by linarith [(htm_icc n).2])] at h2
    linarith
  let f : ℕ → ℝ → Y := fun n t =>
    if hD : D n = 0 then m n
    else γ n (max 0 (min 1 (tm n - t / D n)))
  have hf_lip : ∀ n, LipschitzWith 1 (f n) := by
    intro n
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [NNReal.coe_one, one_mul]
    by_cases hD : D n = 0
    · simp [f, hD]
    · have hDpos : 0 < D n := lt_of_le_of_ne dist_nonneg (Ne.symm hD)
      dsimp only [f]; simp only [hD, ↓reduceDIte]
      have hs : max 0 (min 1 (tm n - s / D n)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have ht : max 0 (min 1 (tm n - t / D n)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [(hγ n).2.2 _ hs _ ht]
      have hclamp : |max 0 (min 1 (tm n - s / D n)) - max 0 (min 1 (tm n - t / D n))| ≤
          |(tm n - s / D n) - (tm n - t / D n)| := by
        have hmin1 : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
          rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
          · rw [min_eq_left hca, min_eq_left hcb, sub_self, abs_zero]; exact abs_nonneg _
          · rw [min_eq_left hca, min_eq_right hbc, abs_of_nonneg (by linarith)]
            exact le_trans (by linarith) (le_abs_self (a - b))
          · rw [min_eq_right hac, min_eq_left hcb, abs_sub_comm, abs_of_nonneg (by linarith)]
            exact le_trans (by linarith) (neg_le_abs (a - b))
          · rw [min_eq_right hac, min_eq_right hbc]
        rw [max_comm 0 _, max_comm 0 _]
        exact (abs_max_sub_max_le_abs _ _ 0).trans (hmin1 _ _ 1)
      have halg : |(tm n - s / D n) - (tm n - t / D n)| * D n = |s - t| := by
        have : (tm n - s / D n) - (tm n - t / D n) = -(s - t) / D n := by ring
        rw [this, abs_div, abs_neg, abs_of_pos hDpos, div_mul_cancel₀ _ hDpos.ne']
      calc |max 0 (min 1 (tm n - s / D n)) - max 0 (min 1 (tm n - t / D n))| * D n
          ≤ |(tm n - s / D n) - (tm n - t / D n)| * D n :=
            mul_le_mul_of_nonneg_right hclamp hDpos.le
        _ = |s - t| := halg
  have hf0_bdd : ∀ n : ℕ, dist (f n 0) o_Y ≤ R := fun n => by
    have hf0 : f n 0 = m n := by
      dsimp only [f]; split_ifs with hD
      · rfl
      · rw [zero_div, sub_zero, min_eq_right (htm_icc n).2, max_eq_right (htm_icc n).1, htm_eq n]
    rw [hf0, dist_comm]; exact hR n
  obtain ⟨φ, ℓ, hφ, hℓ_lim, _⟩ := extract_1lip_limit o_Y f
    (fun n s₁ s₂ => by simpa [Real.dist_eq] using (hf_lip n).dist_le_mul s₁ s₂) R hf0_bdd
  have hℓ_line : IsGeodesicLine ℓ := by
    intro s t
    have hlim_d : Tendsto (fun k => dist (f (φ k) s) (f (φ k) t)) atTop (nhds (dist (ℓ s) (ℓ t))) :=
      (hℓ_lim s).dist (hℓ_lim t)
    have hev : ∀ᶠ k in atTop, dist (f (φ k) s) (f (φ k) t) = |s - t| := by
      obtain ⟨K, hK⟩ := exists_nat_gt (max |s| |t| + R + 1)
      filter_upwards [eventually_ge_atTop K] with k hk
      let n := φ k
      have hnk : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hk (hφ.id_le k)
      have hdy_s : |s| < dy n := by linarith [hK, hnk, hdy_ge n, le_max_left |s| |t|]
      have hdz_s : |s| < dz n := by linarith [hK, hnk, hdz_ge n, le_max_left |s| |t|]
      have hdy_t : |t| < dy n := by linarith [hK, hnk, hdy_ge n, le_max_right |s| |t|]
      have hdz_t : |t| < dz n := by linarith [hK, hnk, hdz_ge n, le_max_right |s| |t|]
      have hD_pos : 0 < D n := by linarith [hD_eq n, abs_nonneg s]
      have htm_eq_dy : tm n * D n = dy n := by
        dsimp only [dy, D]
        have h1 := (hγ n).2.2 (tm n) (htm_icc n) 0 ⟨le_rfl, zero_le_one⟩
        rw [htm_eq n, (hγ n).1, sub_zero, abs_of_nonneg (htm_icc n).1] at h1
        exact h1.symm
      have h1mtm_eq_dz : (1 - tm n) * D n = dz n := by linarith [hD_eq n, htm_eq_dy]
      have hclamp_eq : ∀ u : ℝ, |u| < dy n → |u| < dz n →
          max 0 (min 1 (tm n - u / D n)) = tm n - u / D n := by
        intro u h1 h2
        have hlo : 0 ≤ tm n - u / D n := by
          rw [sub_nonneg, div_le_iff₀ hD_pos]; linarith [le_abs_self u, htm_eq_dy, h1]
        have hhi : tm n - u / D n ≤ 1 := by
          have : (-u) / D n ≤ 1 - tm n := by
            rw [div_le_iff₀ hD_pos]; linarith [neg_le_abs u, h1mtm_eq_dz, h2]
          rw [neg_div] at this
          linarith
        rw [min_eq_right hhi, max_eq_right hlo]
      have hD_ne : D (φ k) ≠ 0 := hD_pos.ne'
      simp only [f, hD_ne, ↓reduceDIte]
      rw [hclamp_eq s hdy_s hdz_s, hclamp_eq t hdy_t hdz_t]
      have hs_in : tm n - s / D n ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hclamp_eq s hdy_s hdz_s]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have ht_in : tm n - t / D n ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hclamp_eq t hdy_t hdz_t]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [(hγ n).2.2 _ hs_in _ ht_in]
      have : (tm n - s / D n) - (tm n - t / D n) = -(s - t) / D n := by ring
      rw [this, abs_div, abs_neg, abs_of_pos hD_pos, div_mul_cancel₀ _ hD_pos.ne']
    exact tendsto_nhds_unique hlim_d (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hℓ_pos_end : ∃ C : ℝ, ∀ t : NNReal, dist (ℓ (t : ℝ)) (y t) ≤ C := by
    refine ⟨2 * R, fun t => ?_⟩
    have hlim_d : Tendsto (fun k => dist (f (φ k) (t : ℝ)) (y t)) atTop (nhds (dist (ℓ (t : ℝ)) (y t))) :=
      (hℓ_lim (t : ℝ)).dist tendsto_const_nhds
    refine le_of_tendsto hlim_d ?_
    obtain ⟨K, hK⟩ := exists_nat_gt ((t : ℝ) + R + 1)
    filter_upwards [eventually_ge_atTop K] with k hk
    let n := φ k
    have hnk : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hk (hφ.id_le k)
    have hdy_t : (t : ℝ) < dy n := by linarith [hK, hnk, hdy_ge n]
    have hdz_t : (t : ℝ) < dz n := by linarith [hK, hnk, hdz_ge n]
    have hD_pos : 0 < D n := by linarith [hD_eq n, t.coe_nonneg]
    have hdy_pos : 0 < dy n := lt_of_le_of_lt t.coe_nonneg hdy_t
    have htm_eq_dy : tm n * D n = dy n := by
      dsimp only [dy, D]
      have h1 := (hγ n).2.2 (tm n) (htm_icc n) 0 ⟨le_rfl, zero_le_one⟩
      rw [htm_eq n, (hγ n).1, sub_zero, abs_of_nonneg (htm_icc n).1] at h1
      exact h1.symm
    have hfn_eq : f n (t : ℝ) = γ n (tm n - (t : ℝ) / D n) := by
      dsimp only [f]; simp only [hD_pos.ne', ↓reduceDIte]
      have hlo : 0 ≤ tm n - (t : ℝ) / D n := by rw [sub_nonneg, div_le_iff₀ hD_pos]; linarith [htm_eq_dy]
      have hhi : tm n - (t : ℝ) / D n ≤ 1 := by
        have : 0 ≤ (t : ℝ) / D n := div_nonneg t.coe_nonneg hD_pos.le
        linarith [(htm_icc n).2]
      rw [min_eq_right hhi, max_eq_right hlo]
    let α : ℝ → Y := fun u => γ n ((1 - u) * tm n)
    have hα_seg : IsGeodesicSegment (m n) (y n) α := by
      refine ⟨by simp [α, htm_eq n], by simp [α, (hγ n).1], fun u₁ hu₁ u₂ hu₂ => ?_⟩
      dsimp only [α]
      have h1 : (1 - u₁) * tm n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (by linarith [hu₁.2]) (htm_icc n).1,
         by nlinarith [hu₁.1, hu₁.2, (htm_icc n).1, (htm_icc n).2]⟩
      have h2 : (1 - u₂) * tm n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (by linarith [hu₂.2]) (htm_icc n).1,
         by nlinarith [hu₂.1, hu₂.2, (htm_icc n).1, (htm_icc n).2]⟩
      have hstep1 := (hγ n).2.2 _ h1 _ h2
      have hstep2 := (hγ n).2.2 (tm n) (htm_icc n) 0 ⟨le_rfl, zero_le_one⟩
      rw [htm_eq n, (hγ n).1, sub_zero, abs_of_nonneg (htm_icc n).1] at hstep2
      rw [hstep1, hstep2]
      have halg : (1 - u₁) * tm n - (1 - u₂) * tm n = -(u₁ - u₂) * tm n := by ring
      rw [halg, abs_mul, abs_neg, mul_assoc, abs_of_nonneg (htm_icc n).1]
    let u : ℝ := (t : ℝ) / dy n
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg t.coe_nonneg hdy_pos.le, (div_le_one hdy_pos).mpr hdy_t.le⟩
    have hαu : α u = f n (t : ℝ) := by
      rw [hfn_eq]; dsimp only [α, u]
      congr 1; field_simp [hD_pos.ne', hdy_pos.ne']; nlinarith [htm_eq_dy]
    have hconv := dist_geodesic_convex hcat hα_seg (seg_of_ray y (n : NNReal)) hu
    rw [hαu, dist_self, mul_zero, add_zero] at hconv
    have hseg_y : dist (y (Real.toNNReal (u * ((n : NNReal) : ℝ)))) (y t) = |u * (n : ℝ) - (t : ℝ)| := by
      have hcast : ((n : NNReal) : ℝ) = (n : ℝ) := by simp
      rw [y.dist_eq, hcast, Real.coe_toNNReal _ (mul_nonneg hu.1 (Nat.cast_nonneg n))]
    have hdiff_le : |u * (n : ℝ) - (t : ℝ)| ≤ R := by
      have h1 : u * (n : ℝ) - (t : ℝ) = ((t : ℝ) / dy n) * ((n : ℝ) - dy n) := by
        dsimp only [u]; field_simp [hdy_pos.ne']
      rw [h1, abs_mul, abs_of_nonneg (div_nonneg t.coe_nonneg hdy_pos.le)]
      have hndy : |(n : ℝ) - dy n| ≤ R := by
        have ha : (n : ℝ) - dy n ≤ R := by linarith [hdy_ge n]
        have hb : dy n - (n : ℝ) ≤ R := by
          have : dist (m n) (y n) ≤ dist (m n) o_Y + dist o_Y (y n) := dist_triangle _ _ _
          have hyn : dist o_Y (y n) = (n : ℝ) := by rw [dist_comm]; simpa using ray_dist_base y (n : NNReal)
          rw [dist_comm (m n) o_Y, hyn] at this
          linarith [hR n]
        exact abs_sub_le_iff.mpr ⟨ha, hb⟩
      calc ((t : ℝ) / dy n) * |(n : ℝ) - dy n|
          ≤ 1 * R := mul_le_mul ((div_le_one hdy_pos).mpr hdy_t.le) hndy (abs_nonneg _) zero_le_one
        _ = R := one_mul R
    have h1mu : (1 - u) * dist (m n) o_Y ≤ R := by
      rw [dist_comm]
      calc (1 - u) * dist o_Y (m n) ≤ 1 * R := mul_le_mul (by linarith [hu.1]) (hR n) dist_nonneg zero_le_one
        _ = R := one_mul R
    linarith [dist_triangle (f n (t : ℝ)) (y (Real.toNNReal (u * ((n : NNReal) : ℝ)))) (y t)]
  have hℓ_neg_end : ∃ C : ℝ, ∀ t : NNReal, dist (ℓ (-(t : ℝ))) (z t) ≤ C := by
    refine ⟨2 * R, fun t => ?_⟩
    have hlim_d : Tendsto (fun k => dist (f (φ k) (-(t : ℝ))) (z t)) atTop (nhds (dist (ℓ (-(t : ℝ))) (z t))) :=
      (hℓ_lim (-(t : ℝ))).dist tendsto_const_nhds
    refine le_of_tendsto hlim_d ?_
    obtain ⟨K, hK⟩ := exists_nat_gt ((t : ℝ) + R + 1)
    filter_upwards [eventually_ge_atTop K] with k hk
    let n := φ k
    have hnk : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hk (hφ.id_le k)
    have hdy_t : (t : ℝ) < dy n := by linarith [hK, hnk, hdy_ge n]
    have hdz_t : (t : ℝ) < dz n := by linarith [hK, hnk, hdz_ge n]
    have hD_pos : 0 < D n := by linarith [hD_eq n, t.coe_nonneg]
    have hdz_pos : 0 < dz n := lt_of_le_of_lt t.coe_nonneg hdz_t
    have h1mtm_eq_dz : (1 - tm n) * D n = dz n := by
      dsimp only [dz, D]
      have h1 := (hγ n).2.2 (tm n) (htm_icc n) 1 ⟨zero_le_one, le_rfl⟩
      rw [htm_eq n, (hγ n).2.1, abs_sub_comm, abs_of_nonneg (by linarith [(htm_icc n).2])] at h1
      exact h1.symm
    have hfn_eq : f n (-(t : ℝ)) = γ n (tm n + (t : ℝ) / D n) := by
      dsimp only [f]; simp only [hD_pos.ne', ↓reduceDIte]
      have hneg : tm n - -(t : ℝ) / D n = tm n + (t : ℝ) / D n := by ring
      rw [hneg]
      have hlo : 0 ≤ tm n + (t : ℝ) / D n := add_nonneg (htm_icc n).1 (div_nonneg t.coe_nonneg hD_pos.le)
      have hhi : tm n + (t : ℝ) / D n ≤ 1 := by
        have : (t : ℝ) / D n ≤ 1 - tm n := by rw [div_le_iff₀ hD_pos]; linarith [h1mtm_eq_dz]
        linarith
      rw [min_eq_right hhi, max_eq_right hlo]
    let α : ℝ → Y := fun u => γ n (tm n + u * (1 - tm n))
    have hα_seg : IsGeodesicSegment (m n) (z n) α := by
      refine ⟨by simp [α, htm_eq n], by simp [α, (hγ n).2.1], fun u₁ hu₁ u₂ hu₂ => ?_⟩
      dsimp only [α]
      have h1 : tm n + u₁ * (1 - tm n) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hu₁.1, (htm_icc n).1, (htm_icc n).2],
         by nlinarith [hu₁.2, (htm_icc n).1, (htm_icc n).2]⟩
      have h2 : tm n + u₂ * (1 - tm n) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hu₂.1, (htm_icc n).1, (htm_icc n).2],
         by nlinarith [hu₂.2, (htm_icc n).1, (htm_icc n).2]⟩
      have hstep1 := (hγ n).2.2 _ h1 _ h2
      have hstep2 := (hγ n).2.2 (tm n) (htm_icc n) 1 ⟨zero_le_one, le_rfl⟩
      rw [htm_eq n, (hγ n).2.1, abs_sub_comm, abs_of_nonneg (by linarith [(htm_icc n).2])] at hstep2
      rw [hstep1, hstep2]
      have halg : (tm n + u₁ * (1 - tm n)) - (tm n + u₂ * (1 - tm n)) = (u₁ - u₂) * (1 - tm n) := by ring
      rw [halg, abs_mul, abs_of_nonneg (show 0 ≤ 1 - tm n by linarith [(htm_icc n).2]), mul_assoc]
    let u : ℝ := (t : ℝ) / dz n
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg t.coe_nonneg hdz_pos.le, (div_le_one hdz_pos).mpr hdz_t.le⟩
    have hαu : α u = f n (-(t : ℝ)) := by
      rw [hfn_eq]; dsimp only [α, u]
      congr 1; field_simp [hD_pos.ne', hdz_pos.ne']; nlinarith [h1mtm_eq_dz]
    have hconv := dist_geodesic_convex hcat hα_seg (seg_of_ray z (n : NNReal)) hu
    rw [hαu, dist_self, mul_zero, add_zero] at hconv
    have hseg_z : dist (z (Real.toNNReal (u * ((n : NNReal) : ℝ)))) (z t) = |u * (n : ℝ) - (t : ℝ)| := by
      have hcast : ((n : NNReal) : ℝ) = (n : ℝ) := by simp
      rw [z.dist_eq, hcast, Real.coe_toNNReal _ (mul_nonneg hu.1 (Nat.cast_nonneg n))]
    have hdiff_le : |u * (n : ℝ) - (t : ℝ)| ≤ R := by
      have h1 : u * (n : ℝ) - (t : ℝ) = ((t : ℝ) / dz n) * ((n : ℝ) - dz n) := by
        dsimp only [u]; field_simp [hdz_pos.ne']
      rw [h1, abs_mul, abs_of_nonneg (div_nonneg t.coe_nonneg hdz_pos.le)]
      have hndz : |(n : ℝ) - dz n| ≤ R := by
        have ha : (n : ℝ) - dz n ≤ R := by linarith [hdz_ge n]
        have hb : dz n - (n : ℝ) ≤ R := by
          have : dist (m n) (z n) ≤ dist (m n) o_Y + dist o_Y (z n) := dist_triangle _ _ _
          have hzn : dist o_Y (z n) = (n : ℝ) := by rw [dist_comm]; simpa using ray_dist_base z (n : NNReal)
          rw [dist_comm (m n) o_Y, hzn] at this
          linarith [hR n]
        exact abs_sub_le_iff.mpr ⟨ha, hb⟩
      calc ((t : ℝ) / dz n) * |(n : ℝ) - dz n|
          ≤ 1 * R := mul_le_mul ((div_le_one hdz_pos).mpr hdz_t.le) hndz (abs_nonneg _) zero_le_one
        _ = R := one_mul R
    have h1mu : (1 - u) * dist (m n) o_Y ≤ R := by
      rw [dist_comm]
      calc (1 - u) * dist o_Y (m n) ≤ 1 * R := mul_le_mul (by linarith [hu.1]) (hR n) dist_nonneg zero_le_one
        _ = R := one_mul R
    linarith [dist_triangle (f n (-(t : ℝ))) (z (Real.toNNReal (u * ((n : NNReal) : ℝ)))) (z t)]
  exact ⟨ℓ, hℓ_line, hℓ_pos_end, hℓ_neg_end⟩

/-- **Proposition `prop:rt_sphere_in_S`:** If `H ≤ Γ` contains no nonabelian free subgroup and
`g ∈ H` is hyperbolic with axis `c` and parallel set `P(c) ≅ ℝ × Y_g`, then there exist `a > 0`
and a 2-flat `F : ℝ² → X` inside `P(c)` with `c ⊂ N_a(F)` whose ideal boundary circle
`∂F` is contained in `S = supp ν` and contains `g^±`. -/
theorem proposition_rt_sphere_in_S {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs) (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) [Countable H] (hfg : Group.FG H) (o : X)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o) (ℓ : ℝ) (hℓ : 0 < ℓ) (hlin : HasLinearDrift μ o ℓ)
    (rw : RandomWalkHittingData hact.1 (fun h : H => hact.2.1 h.1) o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H)
    (g : H) (c : ℝ → X) (τ : ℝ) (Y_g : Set X) (o_Y : Y_g) (P_emb : ℝ → Y_g → X)
    (g_bar : Y_g → Y_g)
    (hc : IsGeodesicLine c) (hτ : 0 < τ) (hg_axis : ∀ t : ℝ, (g : Γ) • c t = c (t + τ))
    (hY_conv : IsClosedConvex Y_g) (hP0 : ∀ y : Y_g, P_emb 0 y = y.1)
    (hPc : ∀ t : ℝ, P_emb t o_Y = c t)
    (hP_dist : ∀ s t : ℝ, ∀ x y : Y_g,
      dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2)
    (hg_bar_isom : Isometry g_bar) (hg_bar_fix : g_bar o_Y = o_Y)
    (hg_prod : ∀ (t : ℝ) (y : Y_g), (g : Γ) • P_emb t y = P_emb (t + τ) (g_bar y))
    (g_pos g_neg : GeodesicRay o) (hends : LineHasEndpoints c g_pos g_neg)
    (hparallel_bd : ∀ q : GeodesicRay o, titsAngle g_pos q + titsAngle q g_neg = Real.pi →
      q = g_pos ∨ q = g_neg ∨
      ∃ (y : GeodesicRay o_Y) (θ : ℝ), 0 < θ ∧ θ < Real.pi ∧
        ∃ C : ℝ, ∀ t : NNReal,
          dist (P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
            (q t) ≤ C) :
    ∃ (a : ℝ) (F : EuclideanSpace ℝ (Fin 2) → X),
      0 < a ∧ IsFlat 2 F ∧
      Set.range F ⊆ Set.range (fun p : ℝ × Y_g => P_emb p.1 p.2) ∧
      (∀ t : ℝ, ∃ u : EuclideanSpace ℝ (Fin 2), dist (c t) (F u) ≤ a) ∧
      flatBoundary o F ⊆ hitSupport rw.ν ∧
      g_pos ∈ flatBoundary o F ∧ g_neg ∈ flatBoundary o F := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X :=
    ⟨Γ, inferInstance, inferInstance, ⟨hact.2.1, hact.2.2.2⟩⟩
  have hcat1 := hinputs.bh99_cat1_tits o hact.1
  obtain ⟨hg_pos_S, hg_neg_S⟩ :=
    lemma_rt_ends_in_S hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw hnoF
      g c τ Y_g o_Y P_emb g_bar hc hτ hg_axis hY_conv hP0 hPc hP_dist
      hg_bar_isom hg_bar_fix hg_prod g_pos g_neg hends hparallel_bd
  obtain ⟨hS_min, hS_ae_pi⟩ :=
    proposition_rt_minimal hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw hnoF
  have hS_cl : IsClosed (hitSupport rw.ν) := isClosed_hitSupport rw.ν
  have hS_ne : (hitSupport rw.ν).Nonempty := hitSupport_nonempty hact.1 rw.ν
  obtain ⟨c_pos', c_neg', hc_ends', hc_pi'⟩ := exists_line_endpoints hact.1 o hc
  have hgn_pi : titsAngle g_pos g_neg = Real.pi := by
    have h1 : g_pos = c_pos' := by
      obtain ⟨C₁, hC₁⟩ := hends.1; obtain ⟨C₂, hC₂⟩ := hc_ends'.1
      refine ray_eq_of_bdd_dist hact.1 ⟨C₁ + C₂, fun t => ?_⟩
      have ha := hC₁ t; rw [dist_comm] at ha
      linarith [dist_triangle (g_pos t) (c (t : ℝ)) (c_pos' t), hC₂ t]
    have h2 : g_neg = c_neg' := by
      obtain ⟨C₁, hC₁⟩ := hends.2; obtain ⟨C₂, hC₂⟩ := hc_ends'.2
      refine ray_eq_of_bdd_dist hact.1 ⟨C₁ + C₂, fun t => ?_⟩
      have ha := hC₁ t; rw [dist_comm] at ha
      linarith [dist_triangle (g_neg t) (c (-(t : ℝ))) (c_neg' t), hC₂ t]
    rw [h1, h2]; exact hc_pi'
  have hprop := proposition_rt_arcs hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw hnoF
    (hitSupport rw.ν) Set.Subset.rfl hS_ne hS_cl rw.hitSupport_invariant Real.pi
    (by linarith [Real.pi_pos]) le_rfl hS_ae_pi (fun _ _ _ _ => titsAngle_le_pi _ _)
  obtain ⟨γ, hγ_geod, hγ_S, _⟩ := hprop.2 g_pos hg_pos_S g_neg hg_neg_S hgn_pi
  let q_mid := γ (Real.pi / 2)
  have hmid1 : titsAngle g_pos q_mid = Real.pi / 2 := by
    have h1 := hγ_geod.2.2.2 0 ⟨le_rfl, Real.pi_pos.le⟩ (Real.pi / 2)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hγ_geod.2.1, zero_sub, abs_neg, abs_of_pos (by linarith [Real.pi_pos])] at h1
    exact titsAngle_eq_of_titsDist_eq hinputs hact.1 (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) h1
  have hmid2 : titsAngle q_mid g_neg = Real.pi / 2 := by
    have h1 := hγ_geod.2.2.2 (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    rw [hγ_geod.2.2.1] at h1
    have habs : |Real.pi / 2 - Real.pi| = Real.pi / 2 := by
      rw [abs_sub_comm, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
        abs_of_pos (by linarith [Real.pi_pos])]
    rw [habs] at h1
    exact titsAngle_eq_of_titsDist_eq hinputs hact.1 (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) h1
  have hmid_ne1 : q_mid ≠ g_pos := fun h => by
    rw [h, titsAngle_self] at hmid1; linarith [Real.pi_pos]
  have hmid_ne2 : q_mid ≠ g_neg := fun h => by
    rw [h, titsAngle_self] at hmid2; linarith [Real.pi_pos]
  rcases hparallel_bd q_mid (by linarith) with h | h | ⟨y, θ, hθ0, hθpi, Cy, hCy⟩
  · exact absurd h hmid_ne1
  · exact absurd h hmid_ne2
  · let H_y : HalfPlane → X := fun w => P_emb (w.1 0) (y ⟨w.1 1, w.2⟩)
    have hHy : IsFlatHalfPlane H_y := by
      refine Isometry.of_dist_eq fun w₁ w₂ => ?_
      have hsq : dist (H_y w₁) (H_y w₂) ^ 2 = dist w₁ w₂ ^ 2 := by
        change dist (P_emb (w₁.1 0) (y ⟨w₁.1 1, w₁.2⟩)) (P_emb (w₂.1 0) (y ⟨w₂.1 1, w₂.2⟩)) ^ 2 = _
        rw [hP_dist]
        have hy_d : dist (y ⟨w₁.1 1, w₁.2⟩).1 (y ⟨w₂.1 1, w₂.2⟩).1 = |w₁.1 1 - w₂.1 1| :=
          y.dist_eq ⟨w₁.1 1, w₁.2⟩ ⟨w₂.1 1, w₂.2⟩
        rw [hy_d, sq_abs, Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [dist_nonneg (x := H_y w₁) (y := H_y w₂), dist_nonneg (x := w₁) (y := w₂)]
    have hy0_eq : y.toFun 0 = o_Y := y.map_zero'
    have hHy_0 : halfPlaneRay hact.1 o H_y hHy 0 le_rfl Real.pi_pos.le = g_pos := by
      obtain ⟨C₁, hC₁⟩ := hends.1
      refine ray_eq_of_bdd_dist hact.1 ⟨dist o (H_y ⟨0, le_rfl⟩) + C₁, fun t => ?_⟩
      have h1 := dist_rayChangeBase_le hact.1 (H_y ⟨0, le_rfl⟩) o
        (halfPlaneOriginRay H_y hHy 0 le_rfl Real.pi_pos.le) t
      have h2 : halfPlaneOriginRay H_y hHy 0 le_rfl Real.pi_pos.le t = c (t : ℝ) := by
        change P_emb ((t : ℝ) * Real.cos 0) (y.toFun ⟨(t : ℝ) * Real.sin 0, _⟩) = c (t : ℝ)
        simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero]
        exact (congrArg (P_emb (t : ℝ)) y.map_zero').trans (hPc (t : ℝ))
      rw [h2] at h1
      have h1' : dist (halfPlaneRay hact.1 o H_y hHy 0 le_rfl Real.pi_pos.le t) (c (t : ℝ)) ≤
          dist o (H_y ⟨0, le_rfl⟩) := h1
      linarith [dist_triangle (halfPlaneRay hact.1 o H_y hHy 0 le_rfl Real.pi_pos.le t) (c (t : ℝ)) (g_pos t),
        hC₁ t]
    have hHy_pi : halfPlaneRay hact.1 o H_y hHy Real.pi Real.pi_pos.le le_rfl = g_neg := by
      obtain ⟨C₂, hC₂⟩ := hends.2
      refine ray_eq_of_bdd_dist hact.1 ⟨dist o (H_y ⟨0, le_rfl⟩) + C₂, fun t => ?_⟩
      have h1 := dist_rayChangeBase_le hact.1 (H_y ⟨0, le_rfl⟩) o
        (halfPlaneOriginRay H_y hHy Real.pi Real.pi_pos.le le_rfl) t
      have h2 : halfPlaneOriginRay H_y hHy Real.pi Real.pi_pos.le le_rfl t = c (-(t : ℝ)) := by
        change P_emb ((t : ℝ) * Real.cos Real.pi) (y.toFun ⟨(t : ℝ) * Real.sin Real.pi, _⟩) = c (-(t : ℝ))
        simp only [Real.cos_pi, mul_neg_one, Real.sin_pi, mul_zero]
        exact (congrArg (P_emb (-(t : ℝ))) y.map_zero').trans (hPc (-(t : ℝ)))
      rw [h2] at h1
      have h1' : dist (halfPlaneRay hact.1 o H_y hHy Real.pi Real.pi_pos.le le_rfl t) (c (-(t : ℝ))) ≤
          dist o (H_y ⟨0, le_rfl⟩) := h1
      linarith [dist_triangle (halfPlaneRay hact.1 o H_y hHy Real.pi Real.pi_pos.le le_rfl t)
        (c (-(t : ℝ))) (g_neg t), hC₂ t]
    have hHy_θ : halfPlaneRay hact.1 o H_y hHy θ hθ0.le hθpi.le = q_mid := by
      refine ray_eq_of_bdd_dist hact.1 ⟨dist o (H_y ⟨0, le_rfl⟩) + Cy, fun t => ?_⟩
      have h1 := dist_rayChangeBase_le hact.1 (H_y ⟨0, le_rfl⟩) o
        (halfPlaneOriginRay H_y hHy θ hθ0.le hθpi.le) t
      have h2 : halfPlaneOriginRay H_y hHy θ hθ0.le hθpi.le t =
          P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))) := by
        change P_emb ((t : ℝ) * Real.cos θ) (y ⟨(t : ℝ) * Real.sin θ, _⟩) = _
        congr 2; apply Subtype.ext
        change (t : ℝ) * Real.sin θ = ((Real.toNNReal ((t : ℝ) * Real.sin θ) : NNReal) : ℝ)
        rw [Real.coe_toNNReal _ (mul_nonneg t.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hθpi.le))]
      rw [h2] at h1
      have h1' : dist (halfPlaneRay hact.1 o H_y hHy θ hθ0.le hθpi.le t)
          (P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ)))) ≤
          dist o (H_y ⟨0, le_rfl⟩) := h1
      linarith [dist_triangle (halfPlaneRay hact.1 o H_y hHy θ hθ0.le hθpi.le t)
        (P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ)))) (q_mid t), hCy t]
    have hθ_half : θ = Real.pi / 2 := by
      have h1 := titsAngle_halfPlaneRay hact.1 o H_y hHy 0 le_rfl Real.pi_pos.le θ hθ0.le hθpi.le
      rw [hHy_0, hHy_θ, hmid1, zero_sub, abs_neg, abs_of_pos hθ0] at h1
      exact h1.symm
    have hHy_half : halfPlaneRay hact.1 o H_y hHy (Real.pi / 2)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) = q_mid := by
      subst hθ_half; exact hHy_θ
    let I_y : ℝ → GeodesicRay o := fun φ =>
      if h : 0 ≤ φ ∧ φ ≤ Real.pi then halfPlaneRay hact.1 o H_y hHy φ h.1 h.2 else g_pos
    have hIy_geod1 : IsTitsGeodesic g_pos q_mid (Real.pi / 2) I_y := by
      refine ⟨by linarith [Real.pi_pos], by simp [I_y, Real.pi_pos.le, hHy_0], ?_, fun s hs t ht => ?_⟩
      · dsimp only [I_y]
        have hmem : 0 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        simp only [hmem, and_self, ↓reduceDIte]
        exact hHy_half
      · dsimp only [I_y]
        have hs' : 0 ≤ s ∧ s ≤ Real.pi := ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
        have ht' : 0 ≤ t ∧ t ≤ Real.pi := ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
        simp only [hs', ht', and_self, ↓reduceDIte]
        have hang := titsAngle_halfPlaneRay hact.1 o H_y hHy s hs'.1 hs'.2 t ht'.1 ht'.2
        have hlt : titsAngle (halfPlaneRay hact.1 o H_y hHy s hs'.1 hs'.2)
            (halfPlaneRay hact.1 o H_y hHy t ht'.1 ht'.2) < Real.pi := by
          rw [hang, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
        rw [titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hact.1 hlt, hang]
    have hIy_geod2 : IsTitsGeodesic q_mid g_neg (Real.pi / 2) (fun t => I_y (Real.pi / 2 + t)) := by
      refine ⟨by linarith [Real.pi_pos], ?_, ?_, fun s hs t ht => ?_⟩
      · dsimp only [I_y]
        have hmem : 0 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        simp only [add_zero, hmem, and_self, ↓reduceDIte]
        exact hHy_half
      · dsimp only [I_y]
        have hmem : 0 ≤ Real.pi ∧ Real.pi ≤ Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
        rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
        simp only [hmem, and_self, ↓reduceDIte]; exact hHy_pi
      · dsimp only [I_y]
        have hs' : 0 ≤ Real.pi / 2 + s ∧ Real.pi / 2 + s ≤ Real.pi :=
          ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
        have ht' : 0 ≤ Real.pi / 2 + t ∧ Real.pi / 2 + t ≤ Real.pi :=
          ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
        simp only [hs', ht', and_self, ↓reduceDIte]
        have hang := titsAngle_halfPlaneRay hact.1 o H_y hHy _ hs'.1 hs'.2 _ ht'.1 ht'.2
        have hsub : (Real.pi / 2 + s) - (Real.pi / 2 + t) = s - t := by ring
        rw [hsub] at hang
        have hlt : titsAngle (halfPlaneRay hact.1 o H_y hHy _ hs'.1 hs'.2)
            (halfPlaneRay hact.1 o H_y hHy _ ht'.1 ht'.2) < Real.pi := by
          rw [hang, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
        rw [titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hact.1 hlt, hang]
    have hIy_sub_S : halfPlaneBoundary o H_y ⊆ hitSupport rw.ν := by
      intro p hp
      obtain ⟨φ, hφ0, hφpi, rfl⟩ := (mem_halfPlaneBoundary_iff hact.1 o H_y hHy p).mp hp
      by_cases hle : φ ≤ Real.pi / 2
      · obtain ⟨η₁, _, hη₁_uniq⟩ := hcat1.2.2.2.2.2.2.2.1 g_pos q_mid (by linarith [Real.pi_pos])
        rw [hmid1] at hη₁_uniq
        have hγ_sub1 : IsTitsGeodesic g_pos q_mid (Real.pi / 2) γ :=
          ⟨by linarith [Real.pi_pos], hγ_geod.2.1, rfl, fun s hs t ht =>
            hγ_geod.2.2.2 s ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩ t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩⟩
        have h1 := hη₁_uniq I_y hIy_geod1 φ ⟨hφ0, hle⟩
        have h2 := hη₁_uniq γ hγ_sub1 φ ⟨hφ0, hle⟩
        have heq : halfPlaneRay hact.1 o H_y hHy φ hφ0 hφpi = γ φ := by
          have : I_y φ = γ φ := h1.trans h2.symm
          simpa [I_y, hφ0, hφpi] using this
        rw [heq]; exact hγ_S φ ⟨hφ0, hφpi⟩
      · push Not at hle
        obtain ⟨η₂, _, hη₂_uniq⟩ := hcat1.2.2.2.2.2.2.2.1 q_mid g_neg (by linarith [Real.pi_pos])
        rw [hmid2] at hη₂_uniq
        have hγ_sub2 : IsTitsGeodesic q_mid g_neg (Real.pi / 2) (fun t => γ (Real.pi / 2 + t)) :=
          ⟨by linarith [Real.pi_pos], by simp [q_mid],
            by dsimp only; rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]; exact hγ_geod.2.2.1,
            fun s hs t ht => by
              have h := hγ_geod.2.2.2 (Real.pi / 2 + s) ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
                (Real.pi / 2 + t) ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
              simpa [add_sub_add_left_eq_sub] using h⟩
        have ht_in : φ - Real.pi / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith⟩
        have h1 := hη₂_uniq (fun t => I_y (Real.pi / 2 + t)) hIy_geod2 (φ - Real.pi / 2) ht_in
        have h2 := hη₂_uniq (fun t => γ (Real.pi / 2 + t)) hγ_sub2 (φ - Real.pi / 2) ht_in
        have heq : halfPlaneRay hact.1 o H_y hHy φ hφ0 hφpi = γ φ := by
          have : I_y (Real.pi / 2 + (φ - Real.pi / 2)) = γ (Real.pi / 2 + (φ - Real.pi / 2)) :=
            h1.trans h2.symm
          rw [add_sub_cancel] at this
          simpa [I_y, hφ0, hφpi] using this
        rw [heq]; exact hγ_S φ ⟨hφ0, hφpi⟩
    let z : GeodesicRay o_Y :=
      { toFun := fun t => g_bar (y t)
        map_zero' := by rw [y.map_zero', hg_bar_fix]
        dist_eq := fun s t => by rw [hg_bar_isom.dist_eq, y.dist_eq] }
    have hzy : z ≠ y := by
      intro heq_zy
      have hg_fix_y : ∀ t : NNReal, g_bar (y t) = y t := fun t =>
        congrArg (fun r : GeodesicRay o_Y => r t) heq_zy
      let a_iso : X ≃ᵢ X :=
        { toFun := fun x => (g : Γ) • x
          invFun := fun x => ((g⁻¹ : H) : Γ) • x
          left_inv := fun x => by change ((g⁻¹ : H) : Γ) • ((g : Γ) • x) = x; rw [← mul_smul]; simp
          right_inv := fun x => by change (g : Γ) • (((g⁻¹ : H) : Γ) • x) = x; rw [← mul_smul]; simp
          isometry_toFun := hact.2.1 g.1 }
      have ha_trans : ∀ w : HalfPlane,
          a_iso (H_y w) = H_y ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w.1 0 + τ, w.1 1], w.2⟩ := by
        intro w
        change (g : Γ) • P_emb (w.1 0) (y ⟨w.1 1, w.2⟩) = P_emb (w.1 0 + τ) (y ⟨w.1 1, w.2⟩)
        rw [hg_prod]
        exact congrArg (P_emb (w.1 0 + τ)) (hg_fix_y ⟨w.1 1, w.2⟩)
      have hfin := cor_rt_finite_of_two hact.1 ⟨hact.2.1, hact.2.2.2⟩ hrank hinputs o H_y hHy a_iso τ hτ
        ha_trans (hitSupport rw.ν) (by
          intro J lam φ hJ_open hlam_pos hlam_lt hJ_eq hφ_iso p₁ hp₁ p₂ hp₂ p₃ hp₃
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨h12, h13, h23⟩
          rw [hJ_eq] at hp₁ hp₂ hp₃
          obtain ⟨s₁, hs₁, hp₁_eq⟩ := hp₁.2
          obtain ⟨s₂, hs₂, hp₂_eq⟩ := hp₂.2
          obtain ⟨s₃, hs₃, hp₃_eq⟩ := hp₃.2
          have hs_ne12 : s₁ ≠ s₂ := fun h => h12 (by rw [← hp₁_eq, ← hp₂_eq, h])
          have hs_ne13 : s₁ ≠ s₃ := fun h => h13 (by rw [← hp₁_eq, ← hp₃_eq, h])
          have hs_ne23 : s₂ ≠ s₃ := fun h => h23 (by rw [← hp₂_eq, ← hp₃_eq, h])
          -- Sort `s₁, s₂, s₃` into `a < b < c` in `(0, lam)` with `φ a, φ b, φ c ∈ hitSupport rw.ν`.
          have hsorted : ∃ a b c : ℝ,
              a ∈ Set.Ioo (0 : ℝ) lam ∧ b ∈ Set.Ioo (0 : ℝ) lam ∧ c ∈ Set.Ioo (0 : ℝ) lam ∧
              a < b ∧ b < c ∧
              φ a ∈ hitSupport rw.ν ∧ φ b ∈ hitSupport rw.ν ∧ φ c ∈ hitSupport rw.ν := by
            have hp1M : φ s₁ ∈ hitSupport rw.ν := hp₁_eq ▸ hp₁.1
            have hp2M : φ s₂ ∈ hitSupport rw.ν := hp₂_eq ▸ hp₂.1
            have hp3M : φ s₃ ∈ hitSupport rw.ν := hp₃_eq ▸ hp₃.1
            rcases lt_or_gt_of_ne hs_ne12 with h12' | h21'
            · rcases lt_or_gt_of_ne hs_ne23 with h23' | h32'
              · exact ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, h12', h23', hp1M, hp2M, hp3M⟩
              · rcases lt_or_gt_of_ne hs_ne13 with h13' | h31'
                · exact ⟨s₁, s₃, s₂, hs₁, hs₃, hs₂, h13', h32', hp1M, hp3M, hp2M⟩
                · exact ⟨s₃, s₁, s₂, hs₃, hs₁, hs₂, h31', h12', hp3M, hp1M, hp2M⟩
            · rcases lt_or_gt_of_ne hs_ne13 with h13' | h31'
              · exact ⟨s₂, s₁, s₃, hs₂, hs₁, hs₃, h21', h13', hp2M, hp1M, hp3M⟩
              · rcases lt_or_gt_of_ne hs_ne23 with h23' | h32'
                · exact ⟨s₂, s₃, s₁, hs₂, hs₃, hs₁, h23', h31', hp2M, hp3M, hp1M⟩
                · exact ⟨s₃, s₂, s₁, hs₃, hs₂, hs₁, h32', h21', hp3M, hp2M, hp1M⟩
          obtain ⟨a, b, c, ha, hb, hc_in, hab, hbc, haM, hbM, hcM⟩ := hsorted
          -- Shrink `(0, lam)` to `[a / 2, (c + lam) / 2] ⊂ (0, lam)`!
          let lo := a / 2
          let hi := (c + lam) / 2
          let lam' := hi - lo
          have hlo_pos : 0 < lo := by dsimp [lo]; linarith [ha.1]
          have hhi_lt : hi < lam := by dsimp [hi]; linarith [hc_in.2]
          have hlam'_pos : 0 < lam' := by dsimp [lam', lo, hi]; linarith [ha.1, hc_in.2]
          have hlam'_lt : lam' < Real.pi / 2 := by dsimp [lam', lo, hi]; linarith [ha.1, hc_in.2]
          let ψ : ℝ → GeodesicRay o := fun t => φ (lo + t)
          have hψ_geod : IsTitsGeodesic (ψ 0) (ψ lam') lam' ψ := by
            refine ⟨hlam'_pos.le, by simp [ψ], by simp [ψ, lam'], fun s hs t ht => ?_⟩
            dsimp only [ψ]
            have hs' : lo + s ∈ Set.Ioo (0 : ℝ) lam :=
              ⟨by linarith [hs.1], by dsimp [lam'] at hs; linarith [hs.2]⟩
            have ht' : lo + t ∈ Set.Ioo (0 : ℝ) lam :=
              ⟨by linarith [ht.1], by dsimp [lam'] at ht; linarith [ht.2]⟩
            simpa [add_sub_add_left_eq_sub] using hφ_iso (lo + s) hs' (lo + t) ht'
          have hψ_open : IsTitsOpen (ψ '' Set.Ioo (0 : ℝ) lam') := by
            rintro q ⟨t, ht, rfl⟩
            have hlt_in : lo + t ∈ Set.Ioo (0 : ℝ) lam :=
              ⟨by linarith [ht.1], by dsimp [lam'] at ht; linarith [ht.2]⟩
            have hqJ : φ (lo + t) ∈ J := by rw [hJ_eq]; exact ⟨lo + t, hlt_in, rfl⟩
            obtain ⟨r_J, hrJ_pos, hrJ⟩ := hJ_open (φ (lo + t)) hqJ
            let r_rad := min r_J (min t (lam' - t))
            refine ⟨r_rad, lt_min hrJ_pos (lt_min ht.1 (by linarith [ht.2])), fun q' hq' => ?_⟩
            have hq'_J : q' ∈ J := hrJ q' (lt_of_lt_of_le hq' (min_le_left _ _))
            rw [hJ_eq] at hq'_J
            obtain ⟨s', hs', rfl⟩ := hq'_J
            have hd_eq : titsAngle (φ (lo + t)) (φ s') = |(lo + t) - s'| := by
              have hd := hφ_iso (lo + t) hlt_in s' hs'
              have habs_lt : |(lo + t) - s'| < Real.pi := by
                rw [abs_lt]; constructor <;> linarith [hlt_in.1, hlt_in.2, hs'.1, hs'.2, hlam_lt, Real.pi_pos]
              exact titsAngle_eq_of_titsDist_eq hinputs hact.1 (abs_nonneg _) habs_lt.le hd
            rw [hd_eq] at hq'
            have h1 : |(lo + t) - s'| < t := lt_of_lt_of_le hq' ((min_le_right _ _).trans (min_le_left _ _))
            have h2 : |(lo + t) - s'| < lam' - t := lt_of_lt_of_le hq' ((min_le_right _ _).trans (min_le_right _ _))
            refine ⟨s' - lo, ⟨by linarith [(abs_lt.mp h1).2], by linarith [(abs_lt.mp h2).1]⟩, ?_⟩
            simp [ψ]
          exact lemma_rt_two hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw hnoF
            (hitSupport rw.ν) Set.Subset.rfl hS_ne hS_cl rw.hitSupport_invariant hS_min
            hlam'_pos hlam'_lt hψ_geod hψ_open
            (show a - lo ∈ Set.Ioo (0 : ℝ) lam' from ⟨by dsimp [lo]; linarith [ha.1], by dsimp [lam', lo, hi]; linarith [hab, hbc, hc_in.2]⟩)
            (show b - lo ∈ Set.Ioo (0 : ℝ) lam' from ⟨by dsimp [lo]; linarith [ha.1, hab], by dsimp [lam', lo, hi]; linarith [hbc, hc_in.2]⟩)
            (show c - lo ∈ Set.Ioo (0 : ℝ) lam' from ⟨by dsimp [lo]; linarith [ha.1, hab, hbc], by dsimp [lam', lo, hi]; linarith [hc_in.2]⟩)
            (by linarith) (by linarith)
            (by simpa [ψ] using haM) (by simpa [ψ] using hbM) (by simpa [ψ] using hcM))
      -- Contradiction: `I_y` injects `Set.Icc (0 : ℝ) Real.pi` into `hitSupport rw.ν ∩ halfPlaneBoundary o H_y`!
      have hinf : (hitSupport rw.ν ∩ halfPlaneBoundary o H_y).Infinite := by
        have hsub : Set.range (fun n : ℕ => halfPlaneRay hact.1 o H_y hHy (Real.pi / ((n : ℝ) + 2))
            (by positivity) (div_le_self Real.pi_pos.le (by linarith))) ⊆
            hitSupport rw.ν ∩ halfPlaneBoundary o H_y := by
          rintro _ ⟨n, rfl⟩
          have hmem : halfPlaneRay hact.1 o H_y hHy (Real.pi / ((n : ℝ) + 2))
              (by positivity) (div_le_self Real.pi_pos.le (by linarith)) ∈ halfPlaneBoundary o H_y :=
            (mem_halfPlaneBoundary_iff hact.1 o H_y hHy _).mpr ⟨_, _, _, rfl⟩
          exact ⟨hIy_sub_S hmem, hmem⟩
        refine Set.Infinite.mono hsub (Set.infinite_range_of_injective fun m n hmn => ?_)
        have h0 : titsAngle (halfPlaneRay hact.1 o H_y hHy (Real.pi / ((m : ℝ) + 2))
              (by positivity) (div_le_self Real.pi_pos.le (by linarith)))
            (halfPlaneRay hact.1 o H_y hHy (Real.pi / ((n : ℝ) + 2))
              (by positivity) (div_le_self Real.pi_pos.le (by linarith))) = 0 := by
          rw [hmn, titsAngle_self]
        rw [titsAngle_halfPlaneRay] at h0
        have heq : Real.pi / ((m : ℝ) + 2) = Real.pi / ((n : ℝ) + 2) := sub_eq_zero.mp (abs_eq_zero.mp h0)
        have hden : (m : ℝ) + 2 = (n : ℝ) + 2 := by
          have := (div_eq_div_iff (by positivity) (by positivity)).mp heq
          nlinarith [Real.pi_pos]
        exact_mod_cast (add_right_cancel hden)
      exact hinf hfin
    -- Build `H_z` and show `halfPlaneBoundary o H_z ⊆ hitSupport rw.ν`!
    let H_z : HalfPlane → X := fun w => P_emb (w.1 0) (z ⟨w.1 1, w.2⟩)
    have hHz : IsFlatHalfPlane H_z := by
      refine Isometry.of_dist_eq fun w₁ w₂ => ?_
      have hsq : dist (H_z w₁) (H_z w₂) ^ 2 = dist w₁ w₂ ^ 2 := by
        change dist (P_emb (w₁.1 0) (z ⟨w₁.1 1, w₁.2⟩)) (P_emb (w₂.1 0) (z ⟨w₂.1 1, w₂.2⟩)) ^ 2 = _
        rw [hP_dist]
        have hz_d : dist (z ⟨w₁.1 1, w₁.2⟩).1 (z ⟨w₂.1 1, w₂.2⟩).1 = |w₁.1 1 - w₂.1 1| :=
          z.dist_eq ⟨w₁.1 1, w₁.2⟩ ⟨w₂.1 1, w₂.2⟩
        rw [hz_d, sq_abs, Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [dist_nonneg (x := H_z w₁) (y := H_z w₂), dist_nonneg (x := w₁) (y := w₂)]
    have hHz_cl : IsClosed (Set.range H_z) := (isClosedConvex_range_halfPlane hact.1 hHz).1
    have hHz_ne : (Set.range H_z).Nonempty := ⟨H_z ⟨0, le_rfl⟩, _, rfl⟩
    have hIz_sub_S : halfPlaneBoundary o H_z ⊆ hitSupport rw.ν := by
      intro p hp
      obtain ⟨C, hC⟩ := hp
      let q := boundaryAct hact.1 (fun h : H => hact.2.1 h.1) o g⁻¹ p
      have hq_Hy : q ∈ halfPlaneBoundary o H_y := by
        refine ⟨C + dist o (g⁻¹ • o) + τ, fun t => ?_⟩
        have hinf : Metric.infDist (q t) (Set.range H_y) ≤
            Metric.infDist (g⁻¹ • p t) (Set.range H_y) + dist (q t) (g⁻¹ • p t) :=
          Metric.infDist_le_infDist_add_dist
        have hq_dist : dist (q t) (g⁻¹ • p t) ≤ dist o (g⁻¹ • o) := by
          have h := dist_boundaryAct_le hact.1 (fun h : H => hact.2.1 h.1) o g⁻¹ p t
          exact h
        have hinf_g : Metric.infDist (g⁻¹ • p t) (Set.range H_y) ≤ Metric.infDist (p t) (Set.range H_z) := by
          let y_near := nearestProj hHz_cl hHz_ne (p t)
          have hy_near_mem : y_near ∈ Set.range H_z := nearestProj_mem hHz_cl hHz_ne (p t)
          obtain ⟨w, hw⟩ := hy_near_mem
          let w' : HalfPlane := ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w.1 0 - τ, w.1 1], w.2⟩
          have hw_eq : (g : Γ) • H_y w' = H_z w := by
            change (g : Γ) • P_emb (w.1 0 - τ) (y ⟨w.1 1, w.2⟩) = P_emb (w.1 0) (g_bar (y ⟨w.1 1, w.2⟩))
            rw [hg_prod]; simp
          have hinv_eq : ((g⁻¹ : H) : Γ) • y_near = H_y w' := by
            rw [← hw, ← hw_eq, ← mul_smul]; simp
          calc Metric.infDist (((g⁻¹ : H) : Γ) • p t) (Set.range H_y)
              ≤ dist (((g⁻¹ : H) : Γ) • p t) (H_y w') := Metric.infDist_le_dist_of_mem ⟨w', rfl⟩
            _ = dist (((g⁻¹ : H) : Γ) • p t) (((g⁻¹ : H) : Γ) • y_near) := by rw [hinv_eq]
            _ = dist (p t) y_near := (hact.2.1 g⁻¹.1).dist_eq _ _
            _ = Metric.infDist (p t) (Set.range H_z) := dist_nearestProj_eq_infDist hHz_cl hHz_ne (p t)
        linarith [hC t, hτ]
      have hq_S : q ∈ hitSupport rw.ν := hIy_sub_S hq_Hy
      have hp_eq : boundaryAct hact.1 (fun h : H => hact.2.1 h.1) o g q = p := by
        dsimp only [q]
        rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one]
      rw [← hp_eq]
      exact rw.hitSupport_invariant g q hq_S
    -- `Y_g` is proper CAT(0) with discrete Tits boundary, so extract a geodesic line `ℓ_Y : ℝ → Y_g`
    -- joining `y` and `z`!
    have hY_cat0 : IsCAT0 Y_g := by
      refine ⟨fun x y => ?_, fun x y z γ η hγ hη t ht u hu => ?_⟩
      · obtain ⟨γ, hγ⟩ := hact.1.1 x.1 y.1
        refine ⟨fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then
            ⟨γ t, hY_conv.2 x.1 x.2 y.1 y.2 γ hγ t ht⟩ else x, ?_⟩
        refine ⟨by simp [hγ.1], by simp [hγ.2.1], fun s hs t ht => ?_⟩
        simp only [hs, ht, ↓reduceDIte]
        exact hγ.2.2 s hs t ht
      · exact hact.1.2 x.1 y.1 z.1 (fun s => (γ s).1) (fun s => (η s).1)
          ⟨congrArg Subtype.val hγ.1, congrArg Subtype.val hγ.2.1, fun s hs r hr => hγ.2.2 s hs r hr⟩
          ⟨congrArg Subtype.val hη.1, congrArg Subtype.val hη.2.1, fun s hs r hr => hη.2.2 s hs r hr⟩
          t ht u hu
    have _ : ProperSpace Y_g := ⟨fun x r => by
      have hcomp : IsCompact (Metric.closedBall x.1 r ∩ Y_g) :=
        (isCompact_closedBall x.1 r).inter_right hY_conv.1
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have hEq : (Subtype.val : Y_g → X) '' Metric.closedBall x r = Metric.closedBall x.1 r ∩ Y_g := by
        ext u; simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨v, hv⟩, hdv, rfl⟩; exact ⟨hdv, hv⟩
        · rintro ⟨hdu, hu⟩; exact ⟨⟨u, hu⟩, hdu, rfl⟩
      rw [hEq]; exact hcomp⟩
    have hY_disc : ∀ p q : GeodesicRay o_Y, p ≠ q → titsAngle p q = Real.pi :=
      titsAngle_eq_pi_of_parallel_factor hinputs hact.1 hcoc hrank Y_g hY_conv o_Y P_emb hP0 hP_dist
    obtain ⟨ℓ_Y, hℓY_line, ⟨C_y, hC_y⟩, ⟨C_z, hC_z⟩⟩ :=
      exists_line_between_rays_of_discrete_tits hY_cat0 y z hzy.symm hY_disc
    -- Form the 2-flat `F (u) = P_emb (u 0) (ℓ_Y (u 1))`!
    let F : EuclideanSpace ℝ (Fin 2) → X := fun u => P_emb (u 0) (ℓ_Y (u 1))
    have hF_flat : IsFlat 2 F := by
      refine Isometry.of_dist_eq fun u v => ?_
      have hsq : dist (F u) (F v) ^ 2 = dist u v ^ 2 := by
        dsimp only [F]
        rw [hP_dist]
        change (u 0 - v 0) ^ 2 + dist (ℓ_Y (u 1)) (ℓ_Y (v 1)) ^ 2 = _
        rw [hℓY_line (u 1) (v 1), sq_abs, dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [dist_nonneg (x := F u) (y := F v), dist_nonneg (x := u) (y := v)]
    let a : ℝ := dist o_Y.1 (ℓ_Y 0).1 + 1
    have ha_pos : 0 < a := by dsimp [a]; linarith [dist_nonneg (x := o_Y.1) (y := (ℓ_Y 0).1)]
    have hc_near : ∀ t : ℝ, ∃ u : EuclideanSpace ℝ (Fin 2), dist (c t) (F u) ≤ a := fun t => by
      refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0], ?_⟩
      have hsq : dist (c t) (F ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0])) ^ 2 =
          dist o_Y.1 (ℓ_Y 0).1 ^ 2 := by
        rw [← hPc t]; dsimp only [F]
        have h0 : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0]) 0 = t := rfl
        have h1 : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0]) 1 = 0 := rfl
        rw [h0, h1, hP_dist]; ring
      have heq : dist (c t) (F ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0])) = dist o_Y.1 (ℓ_Y 0).1 := by
        nlinarith [dist_nonneg (x := c t) (y := F ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0])),
          dist_nonneg (x := o_Y.1) (y := (ℓ_Y 0).1)]
      rw [heq]; dsimp [a]; linarith
    have hF_bd_sub_S : flatBoundary o F ⊆ hitSupport rw.ν := by
      intro q hq
      obtain ⟨u, Cq, hCq⟩ := (mem_flatBoundary_iff_dir hact.1 o hF_flat q).mp hq
      by_cases hu1 : 0 ≤ u.1 1
      · refine hIy_sub_S ⟨Cq + max C_y 0, fun t => ?_⟩
        let w : HalfPlane := ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ) * u.1 0, (t : ℝ) * u.1 1],
          mul_nonneg t.coe_nonneg hu1⟩
        have hFw : dist (F ((t : ℝ) • u.1)) (H_y w) ≤ C_y := by
          have hsq : dist (F ((t : ℝ) • u.1)) (H_y w) ^ 2 =
              dist (ℓ_Y ((t : ℝ) * u.1 1)) (y ⟨(t : ℝ) * u.1 1, mul_nonneg t.coe_nonneg hu1⟩) ^ 2 := by
            dsimp only [F, H_y]
            rw [hP_dist]
            have h0 : ((t : ℝ) • u.1) 0 = (t : ℝ) * u.1 0 := rfl
            have h1 : ((t : ℝ) • u.1) 1 = (t : ℝ) * u.1 1 := rfl
            have hw0 : w.1 0 = (t : ℝ) * u.1 0 := rfl
            have hw1 : (⟨w.1 1, w.2⟩ : NNReal) = ⟨(t : ℝ) * u.1 1, mul_nonneg t.coe_nonneg hu1⟩ := rfl
            rw [h0, h1, hw0, hw1, sub_self, zero_pow two_ne_zero, zero_add]
            rfl
          have heq : dist (F ((t : ℝ) • u.1)) (H_y w) =
              dist (ℓ_Y ((t : ℝ) * u.1 1)) (y ⟨(t : ℝ) * u.1 1, mul_nonneg t.coe_nonneg hu1⟩) := by
            nlinarith [dist_nonneg (x := F ((t : ℝ) • u.1)) (y := H_y w),
              dist_nonneg (x := ℓ_Y ((t : ℝ) * u.1 1)) (y := y ⟨(t : ℝ) * u.1 1, mul_nonneg t.coe_nonneg hu1⟩)]
          rw [heq]
          exact hC_y ⟨(t : ℝ) * u.1 1, mul_nonneg t.coe_nonneg hu1⟩
        calc Metric.infDist (q t) (Set.range H_y)
            ≤ dist (q t) (H_y w) := Metric.infDist_le_dist_of_mem ⟨w, rfl⟩
          _ ≤ dist (q t) (F ((t : ℝ) • u.1)) + dist (F ((t : ℝ) • u.1)) (H_y w) := dist_triangle _ _ _
          _ ≤ Cq + max C_y 0 := by
              rw [dist_comm (q t)]; linarith [hCq t, hFw, le_max_left C_y 0]
      · push Not at hu1
        refine hIz_sub_S ⟨Cq + max C_z 0, fun t => ?_⟩
        have hneg_nn : 0 ≤ -((t : ℝ) * u.1 1) := by nlinarith [t.coe_nonneg, hu1]
        let w : HalfPlane := ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ) * u.1 0, -((t : ℝ) * u.1 1)],
          hneg_nn⟩
        have hFw : dist (F ((t : ℝ) • u.1)) (H_z w) ≤ C_z := by
          have hsq : dist (F ((t : ℝ) • u.1)) (H_z w) ^ 2 =
              dist (ℓ_Y (-(-((t : ℝ) * u.1 1)))) (z ⟨-((t : ℝ) * u.1 1), hneg_nn⟩) ^ 2 := by
            dsimp only [F, H_z]
            rw [hP_dist]
            have h0 : ((t : ℝ) • u.1) 0 = (t : ℝ) * u.1 0 := rfl
            have h1 : ((t : ℝ) • u.1) 1 = (t : ℝ) * u.1 1 := rfl
            have hw0 : w.1 0 = (t : ℝ) * u.1 0 := rfl
            have hw1 : (⟨w.1 1, w.2⟩ : NNReal) = ⟨-((t : ℝ) * u.1 1), hneg_nn⟩ := rfl
            rw [h0, h1, hw0, hw1, sub_self, zero_pow two_ne_zero, zero_add, neg_neg]
            rfl
          have heq : dist (F ((t : ℝ) • u.1)) (H_z w) =
              dist (ℓ_Y (-(-((t : ℝ) * u.1 1)))) (z ⟨-((t : ℝ) * u.1 1), hneg_nn⟩) := by
            nlinarith [dist_nonneg (x := F ((t : ℝ) • u.1)) (y := H_z w),
              dist_nonneg (x := ℓ_Y (-(-((t : ℝ) * u.1 1))))
                (y := z ⟨-((t : ℝ) * u.1 1), hneg_nn⟩)]
          rw [heq]
          exact hC_z ⟨-((t : ℝ) * u.1 1), hneg_nn⟩
        calc Metric.infDist (q t) (Set.range H_z)
            ≤ dist (q t) (H_z w) := Metric.infDist_le_dist_of_mem ⟨w, rfl⟩
          _ ≤ dist (q t) (F ((t : ℝ) • u.1)) + dist (F ((t : ℝ) • u.1)) (H_z w) := dist_triangle _ _ _
          _ ≤ Cq + max C_z 0 := by
              rw [dist_comm (q t)]; linarith [hCq t, hFw, le_max_left C_z 0]
    have hgpos_F : g_pos ∈ flatBoundary o F := by
      obtain ⟨C₁, hC₁⟩ := hends.1
      refine ⟨C₁ + a, fun t => ?_⟩
      obtain ⟨u, hu⟩ := hc_near (t : ℝ)
      calc Metric.infDist (g_pos t) (Set.range F)
          ≤ dist (g_pos t) (F u) := Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
        _ ≤ dist (g_pos t) (c (t : ℝ)) + dist (c (t : ℝ)) (F u) := dist_triangle _ _ _
        _ ≤ C₁ + a := by rw [dist_comm (g_pos t)]; linarith [hC₁ t]
    have hgneg_F : g_neg ∈ flatBoundary o F := by
      obtain ⟨C₂, hC₂⟩ := hends.2
      refine ⟨C₂ + a, fun t => ?_⟩
      obtain ⟨u, hu⟩ := hc_near (-(t : ℝ))
      calc Metric.infDist (g_neg t) (Set.range F)
          ≤ dist (g_neg t) (F u) := Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
        _ ≤ dist (g_neg t) (c (-(t : ℝ))) + dist (c (-(t : ℝ))) (F u) := dist_triangle _ _ _
        _ ≤ C₂ + a := by rw [dist_comm (g_neg t)]; linarith [hC₂ t]
    exact ⟨a, F, ha_pos, hF_flat, by rintro _ ⟨u, rfl⟩; exact ⟨(u 0, ℓ_Y (u 1)), rfl⟩,
      hc_near, hF_bd_sub_S, hgpos_F, hgneg_F⟩

/-! ### Section 3: `lem:rt_local_geod` — Accumulating Embedded Local Geodesics Off `∂F` -/

/-- **Lemma `lem:rt_local_geod`:** Given a 2-flat `F` whose ideal boundary circle `σ = ∂F` lies
in `S = supp ν` and any antipodal pair `ξ^+, ξ^- ∈ σ`, there exists a sequence of Tits local
geodesics `α_l : [0, L_l] → ∂X` with `L_l → π`, `α_l(0) = ξ^+`, `α_l(L_l) ∈ σ`,
`titsAngle (α_l (L_l)) ξ^- → 0`, and `α_l((0, L_l)) ∩ σ = ∅`. -/
theorem lemma_rt_local_geod {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs) (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) [Countable H] (hfg : Group.FG H) (o : X)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o) (ℓ : ℝ) (hℓ : 0 < ℓ) (hlin : HasLinearDrift μ o ℓ)
    (rw : RandomWalkHittingData hact.1 (fun h : H => hact.2.1 h.1) o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H)
    (F : EuclideanSpace ℝ (Fin 2) → X) (hF : IsFlat 2 F)
    (hσ_S : flatBoundary o F ⊆ hitSupport rw.ν)
    (ξ_pos ξ_neg : GeodesicRay o)
    (hξp : ξ_pos ∈ flatBoundary o F) (hξn : ξ_neg ∈ flatBoundary o F)
    (hanti : titsAngle ξ_pos ξ_neg = Real.pi) :
    ∃ (α : ℕ → ℝ → GeodesicRay o) (L : ℕ → ℝ),
      (∀ l, 0 < L l) ∧
      Tendsto L atTop (nhds Real.pi) ∧
      (∀ l, IsTitsLocalGeodesic (L l) (α l)) ∧
      (∀ l, α l 0 = ξ_pos ∧ α l (L l) ∈ flatBoundary o F) ∧
      (∀ l, ∀ t ∈ Set.Ioo (0 : ℝ) (L l), α l t ∉ flatBoundary o F) ∧
      Tendsto (fun l => titsAngle (α l (L l)) ξ_neg) atTop (nhds 0) := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X :=
    ⟨Γ, inferInstance, inferInstance, ⟨hact.2.1, hact.2.2.2⟩⟩
  have hcat1 := hinputs.bh99_cat1_tits o hact.1
  obtain ⟨_, hS_ae_pi⟩ :=
    proposition_rt_minimal hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw hnoF
  have hS_cl : IsClosed (hitSupport rw.ν) := isClosed_hitSupport rw.ν
  have hS_ne : (hitSupport rw.ν).Nonempty := hitSupport_nonempty hact.1 rw.ν
  have hS_arcs : ∀ p ∈ hitSupport rw.ν, ∀ ζ ∈ hitSupport rw.ν, titsAngle p ζ = Real.pi →
      ∃ γ : ℝ → GeodesicRay o, IsTitsGeodesic p ζ Real.pi γ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, γ t ∈ hitSupport rw.ν := by
    have hprop := proposition_rt_arcs hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw hnoF
      (hitSupport rw.ν) Set.Subset.rfl hS_ne hS_cl rw.hitSupport_invariant Real.pi
      (by linarith [Real.pi_pos]) le_rfl hS_ae_pi (fun _ _ _ _ => titsAngle_le_pi _ _)
    intro p hp ζ hζ hpi
    obtain ⟨γ, hγ, hγS, _⟩ := hprop.2 p hp ζ hζ hpi
    exact ⟨γ, hγ, hγS⟩
  -- Step 1: Pick a countable Tits-dense subset `D` of `flatBoundary o F` (rational angles `q ∈ ℚ`)
  -- and find `ζ ∈ S` at Tits angle `π` from EVERY point of `flatBoundary o F`.
  let dir_rat : ℚ → SphereVec 2 := fun q =>
    ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (q : ℝ), Real.sin (q : ℝ)], by
      have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (q : ℝ), Real.sin (q : ℝ)]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (q : ℝ), Real.sin (q : ℝ)])]⟩
  let pt_rat : ℚ → GeodesicRay o := fun q =>
    Classical.choose (ray_of_flat_dir hact.1 o hF (dir_rat q))
  have hpt_rat_spec : ∀ q : ℚ, ∃ C : ℝ, ∀ t : NNReal,
      dist (F ((t : ℝ) • (dir_rat q).1)) (pt_rat q t) ≤ C :=
    fun q => Classical.choose_spec (ray_of_flat_dir hact.1 o hF (dir_rat q))
  have hpt_rat_S : ∀ q : ℚ, pt_rat q ∈ hitSupport rw.ν := fun q =>
    hσ_S ((mem_flatBoundary_iff_dir hact.1 o hF (pt_rat q)).mpr ⟨dir_rat q, hpt_rat_spec q⟩)
  have hS_ae : ∀ᵐ ζ ∂rw.ν, ζ ∈ hitSupport rw.ν := by
    rw [ae_iff]; exact measure_hitSupport_compl_eq_zero hact.1 rw.ν
  have hall_rat : ∀ᵐ ζ ∂rw.ν, ∀ q : ℚ, titsAngle (pt_rat q) ζ = Real.pi :=
    ae_all_iff.mpr fun q => hS_ae_pi (pt_rat q) (hpt_rat_S q)
  obtain ⟨ζ, hζ_S, hζ_rat⟩ := (hS_ae.and hall_rat).exists
  have hζ_σ : ∀ p ∈ flatBoundary o F, titsAngle ζ p = Real.pi := by
    intro p hp
    obtain ⟨u, hu⟩ := (mem_flatBoundary_iff_dir hact.1 o hF p).mp hp
    -- Find angle `θ` with `(cos θ, sin θ) = (u 0, u 1)`, approximate by `q : ℚ`.
    let θ : ℝ := Complex.arg (⟨u.1 0, u.1 1⟩ : ℂ)
    have hnorm_c : ‖(⟨u.1 0, u.1 1⟩ : ℂ)‖ = 1 := by
      have h1 : ‖u.1‖ ^ 2 = 1 := by rw [u.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h1
      have h2 : ‖(⟨u.1 0, u.1 1⟩ : ℂ)‖ ^ 2 = (u.1 0) ^ 2 + (u.1 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (⟨u.1 0, u.1 1⟩ : ℂ)]
    have hcos_θ : Real.cos θ = u.1 0 := by
      have := Complex.cos_arg (show (⟨u.1 0, u.1 1⟩ : ℂ) ≠ 0 by
        intro h; rw [h, norm_zero] at hnorm_c; norm_num at hnorm_c)
      simpa [θ, hnorm_c] using this
    have hsin_θ : Real.sin θ = u.1 1 := by
      have := Complex.sin_arg (⟨u.1 0, u.1 1⟩ : ℂ)
      simpa [θ, hnorm_c] using this
    apply le_antisymm (titsAngle_le_pi _ _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show θ - ε / 2 < θ + ε / 2 by linarith)
    have hinner : inner ℝ (dir_rat q).1 u.1 = Real.cos ((q : ℝ) - θ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      have h0 : (dir_rat q).1 0 = Real.cos (q : ℝ) := rfl
      have h1 : (dir_rat q).1 1 = Real.sin (q : ℝ) := rfl
      simp only [star_trivial]
      rw [h0, h1, ← hcos_θ, ← hsin_θ, Real.cos_sub]; ring
    have hdiff_le : |(q : ℝ) - θ| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hsph_le : sphereDist (dir_rat q) u ≤ |(q : ℝ) - θ| := by
      dsimp only [sphereDist]; rw [hinner, ← Real.cos_abs]
      by_cases hlt_pi : |(q : ℝ) - θ| ≤ Real.pi
      · rw [Real.arccos_cos (abs_nonneg _) hlt_pi]
      · exact (Real.arccos_le_pi _).trans (le_of_not_ge hlt_pi)
    have hpq_le : titsAngle (pt_rat q) p ≤ ε / 2 := by
      rw [flat_ray_titsAngle_eq_sphereDist hact.1 hF (hpt_rat_spec q) hu]
      exact hsph_le.trans hdiff_le.le
    have htri := titsAngle_triangle hinputs hact.1 (pt_rat q) p ζ
    rw [hζ_rat q, titsAngle_symm p ζ] at htri
    linarith
  -- Step 2: Join `ξ_pos` to `ζ` by a geodesic `γ : [0, π] → S`; then `γ((0, π]) ∩ σ = ∅`.
  obtain ⟨γ, hγ_geod, hγ_S⟩ := hS_arcs ξ_pos (hσ_S hξp) ζ hζ_S (by rw [titsAngle_symm]; exact hζ_σ ξ_pos hξp)
  have hγ_off : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi, γ t ∉ flatBoundary o F := by
    intro t ⟨ht0, htpi⟩ htσ
    have h1 := hγ_geod.2.2.2 t ⟨ht0.le, htpi⟩ Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    rw [hγ_geod.2.2.1, abs_sub_comm, abs_of_nonneg (by linarith)] at h1
    have hle := titsAngle_le_of_titsDist_le hinputs hact.1 (by linarith) h1.le
    rw [titsAngle_symm, hζ_σ (γ t) htσ] at hle
    linarith
  -- Step 3: For each `l : ℕ`, set `δ_l = π / (4 * (l + 2))` and construct `α_l` of length `L_l`!
  have hbuild : ∀ l : ℕ, ∃ (α_l : ℝ → GeodesicRay o) (L_l : ℝ),
      0 < L_l ∧ Real.pi ≤ L_l ∧ L_l ≤ Real.pi + Real.pi / (4 * ((l : ℝ) + 2)) ∧
      IsTitsLocalGeodesic L_l α_l ∧
      α_l 0 = ξ_pos ∧ α_l L_l ∈ flatBoundary o F ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) L_l, α_l t ∉ flatBoundary o F) ∧
      titsAngle (α_l L_l) ξ_neg ≤ Real.pi / (4 * ((l : ℝ) + 2)) := by
    intro l
    let δ : ℝ := Real.pi / (4 * ((l : ℝ) + 2))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt : δ < Real.pi / 4 := by
      dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    let x := γ δ
    have hx_S : x ∈ hitSupport rw.ν := hγ_S δ ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩
    have hx_off : x ∉ flatBoundary o F := hγ_off δ ⟨hδ_pos, by linarith [Real.pi_pos]⟩
    -- Geodesic `η : [0, L_η] → ∂X` from `x` to `ξ_neg` of length `L_η ≤ π`.
    have hη_ex : ∃ (L_η : ℝ) (η : ℝ → GeodesicRay o),
        0 ≤ L_η ∧ L_η ≤ Real.pi ∧ IsTitsGeodesic x ξ_neg L_η η := by
      by_cases hlt : titsAngle x ξ_neg < Real.pi
      · obtain ⟨η, hη, _⟩ := hcat1.2.2.2.2.2.2.2.1 x ξ_neg hlt
        exact ⟨titsAngle x ξ_neg, η, titsAngle_nonneg _ _, hlt.le, hη⟩
      · have hpi : titsAngle x ξ_neg = Real.pi := le_antisymm (titsAngle_le_pi _ _) (le_of_not_gt hlt)
        obtain ⟨η, hη, _⟩ := hS_arcs x hx_S ξ_neg (hσ_S hξn) hpi
        exact ⟨Real.pi, η, Real.pi_pos.le, le_rfl, hη⟩
    obtain ⟨L_η, η, hLη_nn, hLη_le, hη_geod⟩ := hη_ex
    -- `t₁ = inf {t ∈ [0, L_η] | η t ∈ flatBoundary o F} > 0`, attained at `y_l = η t₁ ∈ σ`.
    let T_set : Set ℝ := {t ∈ Set.Icc (0 : ℝ) L_η | η t ∈ flatBoundary o F}
    have hT_ne : T_set.Nonempty := ⟨L_η, ⟨hLη_nn, le_rfl⟩, hη_geod.2.2.1 ▸ hξn⟩
    have hT_bdd : BddBelow T_set := ⟨0, fun t ht => ht.1.1⟩
    let t₁ := sInf T_set
    have ht₁_icc : t₁ ∈ Set.Icc (0 : ℝ) L_η :=
      ⟨le_csInf hT_ne (fun t ht => ht.1.1), csInf_le hT_bdd ⟨⟨hLη_nn, le_rfl⟩, hη_geod.2.2.1 ▸ hξn⟩⟩
    have ht₁_mem : η t₁ ∈ flatBoundary o F := by
      have hex_seq : ∀ n : ℕ, ∃ t ∈ T_set, t < t₁ + 1 / ((n : ℝ) + 1) := fun n =>
        exists_lt_of_csInf_lt hT_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose ts hts_mem hts_lt using hex_seq
      have hts_lim : Tendsto (fun n => titsAngle (η (ts n)) (η t₁)) atTop (nhds 0) := by
        refine squeeze_zero (g := fun n => |ts n - t₁|) (fun _ => titsAngle_nonneg _ _) (fun n => ?_) ?_
        · have hle : titsDist (η (ts n)) (η t₁) = ENNReal.ofReal |ts n - t₁| :=
            hη_geod.2.2.2 (ts n) (hts_mem n).1 t₁ ht₁_icc
          exact titsAngle_le_of_titsDist_le hinputs hact.1 (abs_nonneg _) hle.le
        · have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) h1
          have hge : t₁ ≤ ts n := csInf_le hT_bdd (hts_mem n)
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          linarith [hts_lt n]
      exact isClosed_flatBoundary_tits hact.1 o hF (fun n => η (ts n)) (η t₁)
        (fun n => (hts_mem n).2) hts_lim
    have ht₁_pos : 0 < t₁ := by
      by_contra hle; push Not at hle
      have : t₁ = 0 := le_antisymm hle ht₁_icc.1
      rw [this, hη_geod.2.1] at ht₁_mem
      exact hx_off ht₁_mem
    have hη_off : ∀ t ∈ Set.Ico (0 : ℝ) t₁, η t ∉ flatBoundary o F := by
      intro t ⟨ht0, ht1⟩ htσ
      have hle : t₁ ≤ t := csInf_le hT_bdd ⟨⟨ht0, ht1.le.trans ht₁_icc.2⟩, htσ⟩
      linarith
    -- `ξ_pos ∉ η([0, t₁])`.
    have hξp_not_η : ∀ t ∈ Set.Icc (0 : ℝ) t₁, η t ≠ ξ_pos := by
      intro t ht heq
      have h1 := hη_geod.2.2.2 0 ⟨le_rfl, hLη_nn⟩ t ⟨ht.1, ht.2.trans ht₁_icc.2⟩
      have h2 := hη_geod.2.2.2 t ⟨ht.1, ht.2.trans ht₁_icc.2⟩ L_η ⟨hLη_nn, le_rfl⟩
      rw [hη_geod.2.1, heq, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
      rw [hη_geod.2.2.1, heq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2, ht₁_icc.2])] at h2
      have hdx : titsAngle x ξ_pos = δ := by
        have h3 := hγ_geod.2.2.2 0 ⟨le_rfl, Real.pi_pos.le⟩ δ ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩
        rw [hγ_geod.2.1, zero_sub, abs_neg, abs_of_pos hδ_pos] at h3
        rw [titsAngle_symm]
        exact titsAngle_eq_of_titsDist_eq hinputs hact.1 hδ_pos.le (by linarith [Real.pi_pos]) h3
      have ht_ge_δ : δ ≤ t := by
        have := titsAngle_le_of_titsDist_le hinputs hact.1 ht.1 h1.le
        linarith
      have hLmt_ge_pi : Real.pi ≤ L_η - t := by
        have := titsAngle_le_of_titsDist_le hinputs hact.1 (by linarith [ht.2, ht₁_icc.2]) h2.le
        linarith [hanti]
      linarith
    -- `s₀ = inf {s ∈ [0, δ] | ∃ t ∈ [0, t₁], γ s = η t}` is attained at `γ s₀ = η t₀` with `0 < s₀ ≤ δ`, `0 ≤ t₀ < t₁`.
    let S_set : Set ℝ := {s ∈ Set.Icc (0 : ℝ) δ | ∃ t ∈ Set.Icc (0 : ℝ) t₁, γ s = η t}
    have hS_set_ne : S_set.Nonempty := ⟨δ, ⟨hδ_pos.le, le_rfl⟩, 0, ⟨le_rfl, ht₁_pos.le⟩, hη_geod.2.1.symm⟩
    have hS_set_bdd : BddBelow S_set := ⟨0, fun s hs => hs.1.1⟩
    let s₀ := sInf S_set
    have hs₀_icc : s₀ ∈ Set.Icc (0 : ℝ) δ :=
      ⟨le_csInf hS_set_ne (fun s hs => hs.1.1),
       csInf_le hS_set_bdd ⟨⟨hδ_pos.le, le_rfl⟩, 0, ⟨le_rfl, ht₁_pos.le⟩, hη_geod.2.1.symm⟩⟩
    have hs₀_mem : ∃ t₀ ∈ Set.Icc (0 : ℝ) t₁, γ s₀ = η t₀ := by
      have hex_seq : ∀ n : ℕ, ∃ s ∈ S_set, s < s₀ + 1 / ((n : ℝ) + 1) := fun n =>
        exists_lt_of_csInf_lt hS_set_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose ss hss_mem hss_lt using hex_seq
      choose ts hts_icc hts_eq using fun n => (hss_mem n).2
      obtain ⟨t₀, ht₀_icc, φ, hφ, ht₀_lim⟩ := isCompact_Icc.tendsto_subseq hts_icc
      refine ⟨t₀, ht₀_icc, ?_⟩
      have hss_lim : Tendsto (fun k => titsAngle (γ (ss (φ k))) (γ s₀)) atTop (nhds 0) := by
        refine squeeze_zero (g := fun k => |ss (φ k) - s₀|) (fun _ => titsAngle_nonneg _ _) (fun k => ?_) ?_
        · have h1 := hγ_geod.2.2.2 (ss (φ k)) ⟨(hss_mem (φ k)).1.1, by linarith [(hss_mem (φ k)).1.2, hδ_lt, Real.pi_pos]⟩
            s₀ ⟨hs₀_icc.1, by linarith [hs₀_icc.2, hδ_lt, Real.pi_pos]⟩
          exact titsAngle_le_of_titsDist_le hinputs hact.1 (abs_nonneg _) h1.le
        · refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
          have hge : s₀ ≤ ss (φ k) := csInf_le hS_set_bdd (hss_mem (φ k))
          dsimp only [Function.comp_apply]
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          linarith [hss_lt (φ k)]
      have hts_lim : Tendsto (fun k => titsAngle (η (ts (φ k))) (η t₀)) atTop (nhds 0) := by
        refine squeeze_zero (g := fun k => |ts (φ k) - t₀|) (fun _ => titsAngle_nonneg _ _) (fun k => ?_) ?_
        · have h1 := hη_geod.2.2.2 (ts (φ k)) ⟨(hts_icc (φ k)).1, (hts_icc (φ k)).2.trans ht₁_icc.2⟩
            t₀ ⟨ht₀_icc.1, ht₀_icc.2.trans ht₁_icc.2⟩
          exact titsAngle_le_of_titsDist_le hinputs hact.1 (abs_nonneg _) h1.le
        · have habs : Tendsto (fun k => |ts (φ k) - t₀|) atTop (nhds 0) := by
            simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp ht₀_lim
          exact habs
      have hcone1 := tendsto_cone_of_tendsto_titsAngle hss_lim
      have hcone2 := tendsto_cone_of_tendsto_titsAngle hts_lim
      have heq_fn : (fun k => γ (ss (φ k))) = (fun k => η (ts (φ k))) := funext fun k => hts_eq (φ k)
      rw [heq_fn] at hcone1
      have _ : T2Space (GeodesicRay o) := ray_t2Space o
      exact tendsto_nhds_unique hcone1 hcone2
    obtain ⟨t₀, ht₀_icc, hz_eq⟩ := hs₀_mem
    have hs₀_pos : 0 < s₀ := by
      by_contra hle; push Not at hle
      have hs0 : s₀ = 0 := le_antisymm hle hs₀_icc.1
      rw [hs0, hγ_geod.2.1] at hz_eq
      exact hξp_not_η t₀ ht₀_icc hz_eq.symm
    have ht₀_lt : t₀ < t₁ := by
      by_contra hge; push Not at hge
      have ht01 : t₀ = t₁ := le_antisymm ht₀_icc.2 hge
      rw [ht01] at hz_eq
      exact hγ_off s₀ ⟨hs₀_pos, by linarith [hs₀_icc.2, hδ_lt, Real.pi_pos]⟩ (hz_eq ▸ ht₁_mem)
    let L_l : ℝ := s₀ + (t₁ - t₀)
    have hLl_pos : 0 < L_l := by dsimp [L_l]; linarith
    let α_l : ℝ → GeodesicRay o := fun u =>
      if u ≤ s₀ then γ u else η (t₀ + (u - s₀))
    have hα_0 : α_l 0 = ξ_pos := by dsimp [α_l]; simp only [hs₀_pos.le, ↓reduceIte, hγ_geod.2.1]
    have hα_end : α_l L_l = η t₁ := by
      dsimp [α_l, L_l]; simp only [show ¬ (s₀ + (t₁ - t₀) ≤ s₀) by linarith, ↓reduceIte]; congr 1; ring
    have hα_off : ∀ u ∈ Set.Ioo (0 : ℝ) L_l, α_l u ∉ flatBoundary o F := by
      intro u ⟨hu0, huL⟩
      dsimp only [α_l]; split_ifs with hle
      · exact hγ_off u ⟨hu0, by linarith [hs₀_icc.2, hδ_lt, Real.pi_pos]⟩
      · exact hη_off (t₀ + (u - s₀)) ⟨by linarith [ht₀_icc.1], by dsimp [L_l] at huL; linarith⟩
    have hα_loc : IsTitsLocalGeodesic L_l α_l := by
      refine ⟨hLl_pos.le, fun u hu => ?_⟩
      by_cases hu_lt : u < s₀
      · refine ⟨s₀ - u, by linarith, fun u₁ hu₁ u₂ hu₂ h1 h2 => ?_⟩
        have h1' : u₁ ≤ s₀ := by linarith [(abs_lt.mp h1).2]
        have h2' : u₂ ≤ s₀ := by linarith [(abs_lt.mp h2).2]
        dsimp only [α_l]; simp only [h1', h2', ↓reduceIte]
        exact hγ_geod.2.2.2 u₁ ⟨hu₁.1, by linarith [hs₀_icc.2, hδ_lt, Real.pi_pos]⟩
          u₂ ⟨hu₂.1, by linarith [hs₀_icc.2, hδ_lt, Real.pi_pos]⟩
      · by_cases hu_gt : s₀ < u
        · refine ⟨u - s₀, by linarith, fun u₁ hu₁ u₂ hu₂ h1 h2 => ?_⟩
          have h1' : ¬ u₁ ≤ s₀ := not_le.mpr (by linarith [(abs_lt.mp h1).1])
          have h2' : ¬ u₂ ≤ s₀ := not_le.mpr (by linarith [(abs_lt.mp h2).1])
          dsimp only [α_l]; simp only [h1', h2', ↓reduceIte]
          have hsub := hη_geod.2.2.2 (t₀ + (u₁ - s₀))
            ⟨by linarith [ht₀_icc.1], by dsimp [L_l] at hu₁; linarith [hu₁.2, ht₁_icc.2]⟩
            (t₀ + (u₂ - s₀))
            ⟨by linarith [ht₀_icc.1], by dsimp [L_l] at hu₂; linarith [hu₂.2, ht₁_icc.2]⟩
          have halg : (t₀ + (u₁ - s₀)) - (t₀ + (u₂ - s₀)) = u₁ - u₂ := by ring
          rwa [halg] at hsub
        · have hu_eq : u = s₀ := le_antisymm (not_lt.mp hu_gt) (not_lt.mp hu_lt)
          subst hu_eq
          let ε := min (min s₀ (t₁ - t₀)) (Real.pi / 4)
          have hε_pos : 0 < ε := lt_min (lt_min hs₀_pos (by linarith)) (by linarith [Real.pi_pos])
          have hε_s0 : ε ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
          have hε_t : ε ≤ t₁ - t₀ := (min_le_left _ _).trans (min_le_right _ _)
          have hε_pi : ε ≤ Real.pi / 4 := min_le_right _ _
          let g1 : ℝ → GeodesicRay o := fun r => γ (s₀ - r)
          let g2 : ℝ → GeodesicRay o := fun r => η (t₀ + r)
          have hg1 : IsTitsGeodesic (γ s₀) (γ (s₀ - ε)) ε g1 := by
            refine ⟨hε_pos.le, by simp [g1], rfl, fun r₁ hr₁ r₂ hr₂ => ?_⟩
            dsimp only [g1]
            have h := hγ_geod.2.2.2 (s₀ - r₁) ⟨by linarith [hr₁.2], by linarith [hr₁.1, hs₀_icc.2, hδ_lt, Real.pi_pos]⟩
              (s₀ - r₂) ⟨by linarith [hr₂.2], by linarith [hr₂.1, hs₀_icc.2, hδ_lt, Real.pi_pos]⟩
            have halg : |(s₀ - r₁) - (s₀ - r₂)| = |r₁ - r₂| := by
              rw [show (s₀ - r₁) - (s₀ - r₂) = -(r₁ - r₂) by ring, abs_neg]
            rwa [halg] at h
          have hg2 : IsTitsGeodesic (γ s₀) (η (t₀ + ε)) ε g2 := by
            refine ⟨hε_pos.le, by simp [g2, hz_eq], rfl, fun r₁ hr₁ r₂ hr₂ => ?_⟩
            dsimp only [g2]
            have h := hη_geod.2.2.2 (t₀ + r₁) ⟨by linarith [ht₀_icc.1, hr₁.1], by linarith [hr₁.2, ht₁_icc.2]⟩
              (t₀ + r₂) ⟨by linarith [ht₀_icc.1, hr₂.1], by linarith [hr₂.2, ht₁_icc.2]⟩
            simpa [add_sub_add_left_eq_sub] using h
          have hdisj : ∀ r₁ ∈ Set.Ioc (0 : ℝ) ε, ∀ r₂ ∈ Set.Ioc (0 : ℝ) ε, g1 r₁ ≠ g2 r₂ := by
            intro r₁ hr₁ r₂ hr₂ heq
            have hs_in : s₀ - r₁ ∈ S_set :=
              ⟨⟨by linarith [hr₁.2], by linarith [hr₁.1, hs₀_icc.2]⟩,
               t₀ + r₂, ⟨by linarith [ht₀_icc.1, hr₂.1], by linarith [hr₂.2]⟩, heq⟩
            have hle := csInf_le hS_set_bdd hs_in
            linarith [hr₁.1]
          have hconcat := (lemma_rt_tripod_concat hinputs hact.1 hcoc hrank hg1 hg2
            (by linarith [Real.pi_pos]) hdisj).2
          refine ⟨ε, hε_pos, fun u₁ hu₁ u₂ hu₂ h1 h2 => ?_⟩
          have hα_eq_c : ∀ v ∈ Set.Icc (0 : ℝ) L_l, |v - s₀| < ε →
              α_l v = (if v - (s₀ - ε) ≤ ε then g1 (ε - (v - (s₀ - ε)))
                       else g2 (v - (s₀ - ε) - ε)) := by
            intro v _ hv
            dsimp only [α_l, g1, g2]
            by_cases hvs : v ≤ s₀
            · simp only [hvs, show v - (s₀ - ε) ≤ ε by linarith, ↓reduceIte]
              congr 1; ring
            · simp only [hvs, show ¬ (v - (s₀ - ε) ≤ ε) by linarith, ↓reduceIte]
              congr 1; ring
          rw [hα_eq_c u₁ hu₁ h1, hα_eq_c u₂ hu₂ h2]
          have h1' : u₁ - (s₀ - ε) ∈ Set.Icc (0 : ℝ) (ε + ε) :=
            ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
          have h2' : u₂ - (s₀ - ε) ∈ Set.Icc (0 : ℝ) (ε + ε) :=
            ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
          have hd := hconcat.2.2.2 _ h1' _ h2'
          have halg : (u₁ - (s₀ - ε)) - (u₂ - (s₀ - ε)) = u₁ - u₂ := by ring
          rwa [halg] at hd
    -- Prove `π ≤ L_l` (else `α_l` would be the unique `< π` geodesic from `ξ_pos` to `η t₁`, hence inside `σ`!).
    have hLl_ge_pi : Real.pi ≤ L_l := by
      by_contra hlt_pi; push Not at hlt_pi
      have hα_geod := hcat1.2.2.2.2.2.2.2.2.2 L_l α_l hlt_pi hα_loc
      have hang_ends : titsAngle (α_l 0) (α_l L_l) = L_l := by
        have h1 := hα_geod.2.2.2 0 ⟨le_rfl, hLl_pos.le⟩ L_l ⟨hLl_pos.le, le_rfl⟩
        rw [zero_sub, abs_neg, abs_of_pos hLl_pos] at h1
        exact titsAngle_eq_of_titsDist_eq hinputs hact.1 hLl_pos.le hlt_pi.le h1
      have hα_in_σ := flatBoundary_geodesic_mem hinputs hact.1 o hF
        (hα_0 ▸ hξp) (hα_end ▸ ht₁_mem) (by linarith) (by rwa [hang_ends])
      exact hα_off (L_l / 2) ⟨by linarith, by linarith⟩
        (hα_in_σ (L_l / 2) ⟨by linarith, by linarith⟩)
    -- Prove `titsAngle (η t₁) ξ_neg ≤ δ` and `L_l ≤ π + δ`!
    have hdy_le : titsAngle (η t₁) ξ_neg ≤ L_η - t₁ := by
      have h1 := hη_geod.2.2.2 t₁ ht₁_icc L_η ⟨hLη_nn, le_rfl⟩
      rw [hη_geod.2.2.1, abs_sub_comm, abs_of_nonneg (by linarith [ht₁_icc.2])] at h1
      exact titsAngle_le_of_titsDist_le hinputs hact.1 (by linarith [ht₁_icc.2]) h1.le
    have hLl_le : L_l ≤ δ + Real.pi - titsAngle (η t₁) ξ_neg := by
      dsimp only [L_l]; linarith [hs₀_icc.2, ht₀_icc.1, hLη_le, hdy_le]
    have hy_close : titsAngle (α_l L_l) ξ_neg ≤ δ := by
      rw [hα_end]; linarith [hLl_ge_pi, hLl_le]
    have hLl_hi : L_l ≤ Real.pi + δ := by
      linarith [hLl_le, titsAngle_nonneg (η t₁) ξ_neg]
    exact ⟨α_l, L_l, hLl_pos, hLl_ge_pi, hLl_hi, hα_loc, hα_0, hα_end ▸ ht₁_mem, hα_off, hy_close⟩
  choose α L hL_pos hL_ge hL_le hα_loc hα_0 hα_end hα_off hy_close using hbuild
  have hδ_zero : Tendsto (fun l : ℕ => Real.pi / (4 * ((l : ℝ) + 2))) atTop (nhds 0) := by
    have hshift : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun l : ℕ => (1 : ℝ) / (((l + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun l => ?_
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    have h1 : Tendsto (fun l : ℕ => (Real.pi / 4) * (1 / ((l : ℝ) + 2))) atTop (nhds ((Real.pi / 4) * 0)) :=
      tendsto_const_nhds.mul hshift
    rw [mul_zero] at h1
    refine h1.congr fun l => ?_
    field_simp
  refine ⟨α, L, hL_pos, ?_, hα_loc, fun l => ⟨hα_0 l, hα_end l⟩, hα_off, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hL_ge hL_le
    simpa using tendsto_const_nhds.add hδ_zero
  · exact squeeze_zero (fun _ => titsAngle_nonneg _ _) hy_close hδ_zero

/-! ### Section 4: Proof of Theorem 1.1 / Theorem 2.1 (`thm:intro_rank_two` / `thm:rank_two`) -/

/-- **Theorem 1.1 / Theorem 2.1 (`thm:intro_rank_two` / `thm:rank_two`):**
Every subgroup `H ≤ Γ` of a group acting properly discontinuously and cocompactly by isometries
on a nonempty proper CAT(0) space `X` of flat rank at most `2` is virtually abelian or contains
a nonabelian free subgroup `F₂`.

Uses ONLY published classical inputs (`RankTwoPublishedInputs`: zero unrefereed preprints,
zero own arguments of the paper). -/
theorem theorem_2_1 : Paper.Theorem_2_1_Stmt := by
  intro hinputs Γ X _ _ _ _ _ hact hrank H
  by_cases ham : IsAmenableGroup H
  · exact Or.inl (hinputs.hAB Γ X hact H ham)
  · right
    obtain ⟨H', hH'_fg, hH'_notam⟩ := exists_fg_not_amenable ham
    let K : Subgroup Γ := H'.map H.subtype
    have hK_equiv : H' ≃* K := Subgroup.equivMapOfInjective H' H.subtype Subtype.val_injective
    have hK_fg : Group.FG K := fg_of_mulEquiv hK_equiv hH'_fg
    have hK_notam : ¬ IsAmenableGroup K := fun h =>
      hH'_notam (isAmenableGroup_of_mulEquiv hK_equiv.symm h)
    have _ : Countable K := countable_of_fg hK_fg
    obtain ⟨μ, hsym, hgen, hfin, h1supp, hunif, hmom_all⟩ := exists_uniform_finset_prob hK_fg
    obtain ⟨o⟩ := ‹Nonempty X›
    obtain ⟨ℓ, hℓ, hlin⟩ := hinputs.kesten_pos_drift Γ X hact K o μ hK_fg hK_notam
      hsym hgen hfin h1supp hunif
    let rw := randomWalkHittingData hinputs.rw_inputs hact.1 (fun k : K => hact.2.1 k.1)
      o μ ℓ hsym hgen (hmom_all o) hℓ hlin
    -- Show `ContainsFreeSubgroup2 K` by contradiction!
    have hF2_K : ContainsFreeSubgroup2 K := by
      by_contra hnoF
      obtain ⟨g, c, τ, Y_g, o_Y, P_emb, g_bar,
        hc, hτ, hg_axis, hY_conv, hP0, hPc, hP_dist, hg_bar_isom, hg_bar_fix, hg_prod, hpar⟩ :=
        lemma_rt_exists hact hinputs K o μ ℓ rw
      obtain ⟨g_pos, g_neg, hends, hgn_pi⟩ := exists_line_endpoints hact.1 o hc
      obtain ⟨a, F, ha_pos, hF_flat, hF_P, hc_near, hF_bd_S, hgpos_F, hgneg_F⟩ :=
        proposition_rt_sphere_in_S hinputs hact hrank K hK_fg o μ hsym hgen (hmom_all o) ℓ hℓ hlin rw
          hnoF g c τ Y_g o_Y P_emb g_bar hc hτ hg_axis hY_conv hP0 hPc hP_dist
          hg_bar_isom hg_bar_fix hg_prod g_pos g_neg hends (hpar o g_pos g_neg hends)
      -- Pick a sequence of antipodal pairs `(ξ_k^+, ξ_k^-) ∈ ∂F \ {g^+, g^-}` with `∠_T(ξ_k^+, g^+) → 0`!
      obtain ⟨e₀, he₀⟩ := (mem_flatBoundary_iff_dir hact.1 o hF_flat g_pos).mp hgpos_F
      obtain ⟨e_neg, he_neg⟩ := (mem_flatBoundary_iff_dir hact.1 o hF_flat g_neg).mp hgneg_F
      -- Build an orthonormal basis `(e₀, e₁)` of `ℝ²`!
      let e₁ : SphereVec 2 :=
        ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e₀.1 1, e₀.1 0], by
          have h1 : ‖e₀.1‖ ^ 2 = 1 := by rw [e₀.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at h1
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h1
          have h2 : ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e₀.1 1, e₀.1 0]‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have ha : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e₀.1 1, e₀.1 0]) 0 = -e₀.1 1 := rfl
            have hb : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e₀.1 1, e₀.1 0]) 1 = e₀.1 0 := rfl
            rw [ha, hb, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq]; linarith
          nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-e₀.1 1, e₀.1 0])]⟩
      have he01_orth : inner ℝ e₀.1 e₁.1 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        have ha : e₁.1 0 = -e₀.1 1 := rfl
        have hb : e₁.1 1 = e₀.1 0 := rfl
        simp only [star_trivial]
        rw [ha, hb]; ring
      have he_neg_eq : e_neg.1 = -e₀.1 := by
        have hsph : sphereDist e₀ e_neg = Real.pi := by
          rw [← flat_ray_titsAngle_eq_sphereDist hact.1 hF_flat he₀ he_neg]; exact hgn_pi
        have hinner : inner ℝ e₀.1 e_neg.1 = -1 := by
          have := congrArg Real.cos hsph
          rw [sphereDist, Real.cos_arccos (by
                have h := abs_real_inner_le_norm e₀.1 e_neg.1
                rw [e₀.2, e_neg.2, mul_one] at h; exact (abs_le.mp h).1)
              (by
                have h := abs_real_inner_le_norm e₀.1 e_neg.1
                rw [e₀.2, e_neg.2, mul_one] at h; exact (abs_le.mp h).2), Real.cos_pi] at this
          exact this
        have hsq : ‖e_neg.1 + e₀.1‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, e_neg.2, e₀.2, real_inner_comm, hinner]; ring
        have h0 : e_neg.1 + e₀.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (e_neg.1 + e₀.1)])
        exact eq_neg_of_add_eq_zero_left h0
      let θ_k : ℕ → ℝ := fun k => Real.pi / (4 * ((k : ℝ) + 2))
      have hθk_pos : ∀ k, 0 < θ_k k := fun k => by dsimp [θ_k]; positivity
      have hθk_lt : ∀ k, θ_k k < Real.pi / 4 := fun k => by
        dsimp [θ_k]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
      let u_k : ℕ → SphereVec 2 := fun k =>
        ⟨Real.cos (θ_k k) • e₀.1 + Real.sin (θ_k k) • e₁.1, by
          have hsq : ‖Real.cos (θ_k k) • e₀.1 + Real.sin (θ_k k) • e₁.1‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, e₀.2, e₁.2, mul_one, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
              inner_smul_left, inner_smul_right, RCLike.conj_to_real, he01_orth,
              mul_zero, mul_zero, mul_zero, add_zero, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (Real.cos (θ_k k) • e₀.1 + Real.sin (θ_k k) • e₁.1)]⟩
      let u_k_neg : ℕ → SphereVec 2 := fun k => ⟨-(u_k k).1, by simp [(u_k k).2]⟩
      let ξ_p : ℕ → GeodesicRay o := fun k => Classical.choose (ray_of_flat_dir hact.1 o hF_flat (u_k k))
      let ξ_n : ℕ → GeodesicRay o := fun k => Classical.choose (ray_of_flat_dir hact.1 o hF_flat (u_k_neg k))
      have hξp_spec : ∀ k, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • (u_k k).1)) (ξ_p k t) ≤ C :=
        fun k => Classical.choose_spec (ray_of_flat_dir hact.1 o hF_flat (u_k k))
      have hξn_spec : ∀ k, ∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • (u_k_neg k).1)) (ξ_n k t) ≤ C :=
        fun k => Classical.choose_spec (ray_of_flat_dir hact.1 o hF_flat (u_k_neg k))
      -- `P_c := Set.range (fun p : ℝ × Y_g => P_emb p.1 p.2)` is closed and `g`-invariant!
      let P_c : Set X := Set.range (fun p : ℝ × Y_g => P_emb p.1 p.2)
      let g_iso : X ≃ᵢ X :=
        { toFun := fun x => (g : Γ) • x
          invFun := fun x => ((g⁻¹ : K) : Γ) • x
          left_inv := fun x => by change ((g⁻¹ : K) : Γ) • ((g : Γ) • x) = x; rw [← mul_smul]; simp
          right_inv := fun x => by change (g : Γ) • (((g⁻¹ : K) : Γ) • x) = x; rw [← mul_smul]; simp
          isometry_toFun := hact.2.1 g.1 }
      have hPc_closed : IsClosed P_c := by
        have _ : ProperSpace Y_g := ⟨fun x r => by
          have hcomp : IsCompact (Metric.closedBall x.1 r ∩ Y_g) :=
            (isCompact_closedBall x.1 r).inter_right hY_conv.1
          rw [Topology.IsInducing.subtypeVal.isCompact_iff]
          have hEq : (Subtype.val : Y_g → X) '' Metric.closedBall x r = Metric.closedBall x.1 r ∩ Y_g := by
            ext u; simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff]
            constructor
            · rintro ⟨⟨v, hv⟩, hdv, rfl⟩; exact ⟨hdv, hv⟩
            · rintro ⟨hdu, hu⟩; exact ⟨⟨u, hu⟩, hdu, rfl⟩
          rw [hEq]; exact hcomp⟩
        refine IsSeqClosed.isClosed fun seq x hseq hlim => ?_
        choose p hp using hseq
        have hcauchy_p : CauchySeq p := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
          refine ⟨N, fun m hm n hn => ?_⟩
          have hd := hN m hm n hn
          rw [← hp m, ← hp n] at hd
          have hsq := hP_dist (p m).1 (p n).1 (p m).2 (p n).2
          have h1 : dist (p m).1 (p n).1 < ε := by
            rw [Real.dist_eq]; nlinarith [sq_abs ((p m).1 - (p n).1), abs_nonneg ((p m).1 - (p n).1),
              sq_nonneg (dist (p m).2.1 (p n).2.1), dist_nonneg (x := P_emb (p m).1 (p m).2) (y := P_emb (p n).1 (p n).2)]
          have h2 : dist (p m).2 (p n).2 < ε := by
            change dist (p m).2.1 (p n).2.1 < ε
            nlinarith [sq_nonneg ((p m).1 - (p n).1), dist_nonneg (x := (p m).2.1) (y := (p n).2.1),
              dist_nonneg (x := P_emb (p m).1 (p m).2) (y := P_emb (p n).1 (p n).2)]
          exact max_lt h1 h2
        obtain ⟨p₀, hp₀⟩ := cauchySeq_tendsto_of_complete hcauchy_p
        have hcont_P : Continuous (fun q : ℝ × Y_g => P_emb q.1 q.2) := by
          refine continuous_iff_continuousAt.mpr fun q => ?_
          rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          refine Filter.mem_of_superset (Metric.ball_mem_nhds q (div_pos hε (by norm_num : (0 : ℝ) < 2))) fun q' hq' => ?_
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq'
          have hsq := hP_dist q'.1 q.1 q'.2 q.2
          have h1 : |q'.1 - q.1| < ε / 2 := by simpa [Real.dist_eq] using hq'.1
          have h2 : dist q'.2.1 q.2.1 < ε / 2 := hq'.2
          have h1sq : (q'.1 - q.1) ^ 2 < (ε / 2) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (q'.1 - q.1)]
          have h2sq : dist q'.2.1 q.2.1 ^ 2 < (ε / 2) ^ 2 := by
            nlinarith [dist_nonneg (x := q'.2.1) (y := q.2.1)]
          have hsum_lt : dist (P_emb q'.1 q'.2) (P_emb q.1 q.2) ^ 2 < ε ^ 2 := by nlinarith
          change dist (P_emb q'.1 q'.2) (P_emb q.1 q.2) < ε
          nlinarith [dist_nonneg (x := P_emb q'.1 q'.2) (y := P_emb q.1 q.2), hε]
        have hlim2 : Tendsto seq atTop (nhds (P_emb p₀.1 p₀.2)) := by
          have : seq = fun n => P_emb (p n).1 (p n).2 := funext fun n => (hp n).symm
          rw [this]
          exact hcont_P.continuousAt.tendsto.comp hp₀
        exact ⟨p₀, tendsto_nhds_unique hlim2 hlim⟩
      have hPc_inv : ∀ x ∈ P_c, g_iso x ∈ P_c ∧ g_iso.symm x ∈ P_c := by
        rintro _ ⟨⟨t, y⟩, rfl⟩
        refine ⟨⟨(t + τ, g_bar y), (hg_prod t y).symm⟩, ?_⟩
        -- Show `g_bar` is surjective on `Y_g`? Even simpler: `g_bar` is an elliptic isometry of a proper
        -- metric space fixing `o_Y`, hence surjective (`Isometry.surjective` on proper spaces / compact balls)!
        -- Let's prove `y ∈ Set.range g_bar` directly via `IsCompact.isClosed` + iterates `(g_bar^[n]) y`!
        have hgbar_surj : Function.Surjective g_bar := by
          intro w
          have hcomp : IsCompact (Metric.closedBall o_Y (dist o_Y w)) := by
            have _ : ProperSpace Y_g := ⟨fun x r => by
              have hc' : IsCompact (Metric.closedBall x.1 r ∩ Y_g) :=
                (isCompact_closedBall x.1 r).inter_right hY_conv.1
              rw [Topology.IsInducing.subtypeVal.isCompact_iff]
              have hEq : (Subtype.val : Y_g → X) '' Metric.closedBall x r = Metric.closedBall x.1 r ∩ Y_g := by
                ext u; simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff]
                constructor
                · rintro ⟨⟨v, hv⟩, hdv, rfl⟩; exact ⟨hdv, hv⟩
                · rintro ⟨hdu, hu⟩; exact ⟨⟨u, hu⟩, hdu, rfl⟩
              rw [hEq]; exact hc'⟩
            exact isCompact_closedBall o_Y (dist o_Y w)
          have hiter_in : ∀ n : ℕ, (g_bar^[n]) w ∈ Metric.closedBall o_Y (dist o_Y w) := by
            intro n; rw [Metric.mem_closedBall]
            induction n with
            | zero => simp [dist_comm]
            | succ n ih =>
              rw [Function.iterate_succ_apply' g_bar]
              calc dist (g_bar ((g_bar^[n]) w)) o_Y
                  = dist (g_bar ((g_bar^[n]) w)) (g_bar o_Y) := by rw [hg_bar_fix]
                _ = dist ((g_bar^[n]) w) o_Y := hg_bar_isom.dist_eq _ _
                _ ≤ dist o_Y w := ih
          obtain ⟨_, _, φ, hφ, hφ_lim⟩ := hcomp.tendsto_subseq hiter_in
          have hdiff_pos : ∀ k, 1 ≤ φ (k + 1) - φ k := fun k => Nat.sub_pos_of_lt (hφ (Nat.lt_succ_self k))
          let v_seq : ℕ → Y_g := fun k => (g_bar^[φ (k + 1) - φ k - 1]) w
          have hv_in : ∀ k, v_seq k ∈ Metric.closedBall o_Y (dist o_Y w) := fun k => hiter_in _
          obtain ⟨v, _, ψ, hψ, hv_lim⟩ := hcomp.tendsto_subseq hv_in
          refine ⟨v, ?_⟩
          have hgv_lim : Tendsto (fun k => g_bar (v_seq (ψ k))) atTop (nhds (g_bar v)) :=
            hg_bar_isom.continuous.continuousAt.tendsto.comp hv_lim
          have hgv_eq : ∀ k, dist (g_bar (v_seq (ψ k))) w =
              dist ((g_bar^[φ (ψ k + 1)]) w) ((g_bar^[φ (ψ k)]) w) := by
            intro k
            have hstep : g_bar (v_seq (ψ k)) = (g_bar^[φ (ψ k + 1) - φ (ψ k)]) w := by
              dsimp only [v_seq]
              rw [← Function.iterate_succ_apply' g_bar, Nat.succ_eq_add_one,
                Nat.sub_add_cancel (hdiff_pos (ψ k))]
            rw [hstep]
            have hiter_isom : ∀ m : ℕ, Isometry (g_bar^[m]) := fun m => by
              induction m with
              | zero => exact isometry_id
              | succ m ih => rw [Function.iterate_succ']; exact hg_bar_isom.comp ih
            have h := (hiter_isom (φ (ψ k))).dist_eq ((g_bar^[φ (ψ k + 1) - φ (ψ k)]) w) w
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt (hφ (Nat.lt_succ_self (ψ k))))] at h
            exact h.symm
          have hcauchy : Tendsto (fun k => dist ((g_bar^[φ (ψ k + 1)]) w) ((g_bar^[φ (ψ k)]) w)) atTop (nhds 0) := by
            have h1 := (hφ_lim.comp ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)).dist
              (hφ_lim.comp hψ.tendsto_atTop)
            simpa [dist_self] using h1
          have hd_lim : Tendsto (fun k => dist (g_bar (v_seq (ψ k))) w) atTop (nhds (dist (g_bar v) w)) :=
            hgv_lim.dist tendsto_const_nhds
          rw [show (fun k => dist (g_bar (v_seq (ψ k))) w) =
              fun k => dist ((g_bar^[φ (ψ k + 1)]) w) ((g_bar^[φ (ψ k)]) w) from funext hgv_eq] at hd_lim
          exact dist_eq_zero.mp (tendsto_nhds_unique hd_lim hcauchy)
        obtain ⟨y', hy'⟩ := hgbar_surj y
        refine ⟨(t - τ, y'), ?_⟩
        change P_emb (t - τ) y' = ((g⁻¹ : K) : Γ) • P_emb t y
        have h1 : (g : Γ) • P_emb (t - τ) y' = P_emb t y := by
          rw [hg_prod, sub_add_cancel, hy']
        rw [← h1, ← mul_smul]; simp
      -- For every `k : ℕ`, apply `lemma_rt_local_geod` + `proposition_rt_half_plane`!
      have hstep_k : ∀ k : ℕ,
          ∃ (F_tilde : EuclideanSpace ℝ (Fin 2) → X) (H_tilde : HalfPlane → X)
            (ξ_tilde_pos ξ_tilde_neg : GeodesicRay o),
            IsFlat 2 F_tilde ∧
            (∀ t : ℝ, Metric.infDist (c t) (Set.range F_tilde) ≤ a) ∧
            IsFlatHalfPlane H_tilde ∧
            (∀ s : ℝ, H_tilde ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, 0], le_rfl⟩ ∈ Set.range F_tilde) ∧
            halfPlaneBoundary o H_tilde ∩ flatBoundary o F_tilde ⊆ halfPlaneBoundaryEnds o H_tilde ∧
            LineHasEndpoints (fun s => H_tilde ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, 0], le_rfl⟩)
              ξ_tilde_pos ξ_tilde_neg ∧
            ξ_tilde_pos ≠ g_pos ∧ ξ_tilde_pos ≠ g_neg ∧
            min (titsAngle ξ_tilde_pos g_pos) (titsAngle ξ_tilde_pos g_neg) ≤ θ_k k := by
        intro k
        have hξp_F : ξ_p k ∈ flatBoundary o F :=
          (mem_flatBoundary_iff_dir hact.1 o hF_flat (ξ_p k)).mpr ⟨u_k k, hξp_spec k⟩
        have hξn_F : ξ_n k ∈ flatBoundary o F :=
          (mem_flatBoundary_iff_dir hact.1 o hF_flat (ξ_n k)).mpr ⟨u_k_neg k, hξn_spec k⟩
        have hanti_k : titsAngle (ξ_p k) (ξ_n k) = Real.pi := by
          rw [flat_ray_titsAngle_eq_sphereDist hact.1 hF_flat (hξp_spec k) (hξn_spec k)]
          dsimp only [sphereDist, u_k_neg]
          rw [inner_neg_right, real_inner_self_eq_norm_sq, (u_k k).2, one_pow, Real.arccos_neg_one]
        have hang_p_gp : titsAngle (ξ_p k) g_pos = θ_k k := by
          rw [flat_ray_titsAngle_eq_sphereDist hact.1 hF_flat (hξp_spec k) he₀]
          dsimp only [sphereDist, u_k]
          rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, e₀.2, one_pow, mul_one, real_inner_comm, he01_orth, mul_zero, add_zero,
            Real.arccos_cos (hθk_pos k).le (by linarith [hθk_lt k, Real.pi_pos])]
        have hang_p_gn : titsAngle (ξ_p k) g_neg = Real.pi - θ_k k := by
          rw [flat_ray_titsAngle_eq_sphereDist hact.1 hF_flat (hξp_spec k) he_neg]
          dsimp only [sphereDist, u_k]
          rw [he_neg_eq, inner_neg_right, inner_add_left, inner_smul_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, e₀.2, one_pow,
            mul_one, real_inner_comm, he01_orth, mul_zero, add_zero, ← Real.cos_pi_sub,
            Real.arccos_cos (by linarith [hθk_lt k, Real.pi_pos]) (by linarith [hθk_pos k])]
        have hang_n_gp : titsAngle (ξ_n k) g_pos = Real.pi - θ_k k := by
          rw [flat_ray_titsAngle_eq_sphereDist hact.1 hF_flat (hξn_spec k) he₀]
          dsimp only [sphereDist, u_k_neg, u_k]
          rw [inner_neg_left, inner_add_left, inner_smul_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, e₀.2, one_pow,
            mul_one, real_inner_comm, he01_orth, mul_zero, add_zero, ← Real.cos_pi_sub,
            Real.arccos_cos (by linarith [hθk_lt k, Real.pi_pos]) (by linarith [hθk_pos k])]
        have hang_n_gn : titsAngle (ξ_n k) g_neg = θ_k k := by
          rw [flat_ray_titsAngle_eq_sphereDist hact.1 hF_flat (hξn_spec k) he_neg]
          dsimp only [sphereDist, u_k_neg, u_k]
          rw [he_neg_eq, inner_neg_left, inner_neg_right, neg_neg, inner_add_left, inner_smul_left,
            inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            e₀.2, one_pow, mul_one, real_inner_comm, he01_orth, mul_zero, add_zero,
            Real.arccos_cos (hθk_pos k).le (by linarith [hθk_lt k, Real.pi_pos])]
        have hξp_ne : ξ_p k ≠ g_pos ∧ ξ_p k ≠ g_neg :=
          ⟨fun h => by rw [h, titsAngle_self] at hang_p_gp; linarith [hθk_pos k],
           fun h => by rw [h, titsAngle_self] at hang_p_gn; linarith [hθk_lt k, Real.pi_pos]⟩
        have hξn_ne : ξ_n k ≠ g_pos ∧ ξ_n k ≠ g_neg :=
          ⟨fun h => by rw [h, titsAngle_self] at hang_n_gp; linarith [hθk_lt k, Real.pi_pos],
           fun h => by rw [h, titsAngle_self] at hang_n_gn; linarith [hθk_pos k]⟩
        obtain ⟨α, L, hL_pos, hL_lim, hα_loc, hα_ends, hα_off, hαL_lim⟩ :=
          lemma_rt_local_geod hinputs hact hrank K hK_fg o μ hsym hgen (hmom_all o) ℓ hℓ hlin rw hnoF
            F hF_flat hF_bd_S (ξ_p k) (ξ_n k) hξp_F hξn_F hanti_k
        obtain ⟨F_tilde, H_tilde, u_tilde, v_tilde, ξ_tilde_pos, ξ_tilde_neg,
          hFt_flat, _, hct_near, hHt_flat, hHt_bdy, htilde_ends, hpp, hpn, _, _, hdisj_int⟩ :=
          proposition_rt_half_plane hact.1 ⟨Γ, inferInstance, inferInstance, ⟨hact.2.1, hact.2.2.2⟩⟩ hrank hinputs
            g_iso c τ hτ hc (fun t => hg_axis t) o g_pos g_neg hends P_c hPc_closed hPc_inv
            a ha_pos F hF_flat hF_P hc_near (ξ_p k) (ξ_n k) ⟨u_k k, hξp_spec k⟩ ⟨u_k_neg k, hξn_spec k⟩ hanti_k
            hξp_ne hξn_ne α L hL_pos hL_lim hα_loc
            (fun l => ⟨(mem_flatBoundary_iff_dir hact.1 o hF_flat _).mp ((hα_ends l).1 ▸ hξp_F),
                       (mem_flatBoundary_iff_dir hact.1 o hF_flat _).mp (hα_ends l).2⟩)
            (fun l t ht hdir => hα_off l t ht ((mem_flatBoundary_iff_dir hact.1 o hF_flat _).mpr hdir))
            (by simp [fun l => (hα_ends l).1, titsAngle_self])
            hαL_lim
        have hsingle_eq : ∀ s : ℝ,
            (⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, 0], le_rfl⟩ : HalfPlane) =
              ⟨EuclideanSpace.single 0 s, by simp [EuclideanSpace.single]⟩ := fun s => by
          apply Subtype.ext; ext i; fin_cases i <;> simp [EuclideanSpace.single]
        have hinter : halfPlaneBoundary o H_tilde ∩ flatBoundary o F_tilde ⊆
            halfPlaneBoundaryEnds o H_tilde := by
          rintro q ⟨hqH, hqF⟩
          obtain ⟨φ, hφ0, hφpi, rfl⟩ := (mem_halfPlaneBoundary_iff hact.1 o H_tilde hHt_flat q).mp hqH
          obtain ⟨w, Cw, hCw⟩ := (mem_flatBoundary_iff_dir hact.1 o hFt_flat _).mp hqF
          by_cases hφ_eq0 : φ = 0
          · subst hφ_eq0
            left
            refine ⟨dist o (H_tilde ⟨0, le_rfl⟩), fun t => ?_⟩
            have h1 : dist (halfPlaneRay hact.1 o H_tilde hHt_flat 0 le_rfl Real.pi_pos.le t)
                (halfPlaneOriginRay H_tilde hHt_flat 0 le_rfl Real.pi_pos.le t) ≤
                dist o (H_tilde ⟨0, le_rfl⟩) :=
              dist_rayChangeBase_le hact.1 (H_tilde ⟨0, le_rfl⟩) o
                (halfPlaneOriginRay H_tilde hHt_flat 0 le_rfl Real.pi_pos.le) t
            have h2 : halfPlaneOriginRay H_tilde hHt_flat 0 le_rfl Real.pi_pos.le t =
                H_tilde ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(t : ℝ), 0], le_rfl⟩ := by
              change H_tilde (halfPlanePolar 0 le_rfl Real.pi_pos.le t) = _
              congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [halfPlanePolar]
            rwa [h2] at h1
          · by_cases hφ_eqpi : φ = Real.pi
            · subst hφ_eqpi
              right
              refine ⟨dist o (H_tilde ⟨0, le_rfl⟩), fun t => ?_⟩
              have h1 : dist (halfPlaneRay hact.1 o H_tilde hHt_flat Real.pi Real.pi_pos.le le_rfl t)
                  (halfPlaneOriginRay H_tilde hHt_flat Real.pi Real.pi_pos.le le_rfl t) ≤
                  dist o (H_tilde ⟨0, le_rfl⟩) :=
                dist_rayChangeBase_le hact.1 (H_tilde ⟨0, le_rfl⟩) o
                  (halfPlaneOriginRay H_tilde hHt_flat Real.pi Real.pi_pos.le le_rfl) t
              have h2 : halfPlaneOriginRay H_tilde hHt_flat Real.pi Real.pi_pos.le le_rfl t =
                  H_tilde ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(t : ℝ), 0], le_rfl⟩ := by
                change H_tilde (halfPlanePolar Real.pi Real.pi_pos.le le_rfl t) = _
                congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [halfPlanePolar]
              rwa [h2] at h1
            · exfalso
              refine hdisj_int φ (lt_of_le_of_ne hφ0 (Ne.symm hφ_eq0))
                (lt_of_le_of_ne hφpi hφ_eqpi) ⟨w, dist o (H_tilde ⟨0, le_rfl⟩) + Cw, fun r => ?_⟩
              have h1 : dist (halfPlaneRay hact.1 o H_tilde hHt_flat φ hφ0 hφpi r)
                  (halfPlaneOriginRay H_tilde hHt_flat φ hφ0 hφpi r) ≤
                  dist o (H_tilde ⟨0, le_rfl⟩) :=
                dist_rayChangeBase_le hact.1 (H_tilde ⟨0, le_rfl⟩) o
                  (halfPlaneOriginRay H_tilde hHt_flat φ hφ0 hφpi) r
              have h2 : dist (halfPlaneRay hact.1 o H_tilde hHt_flat φ hφ0 hφpi r)
                  (F_tilde ((r : ℝ) • w.1)) ≤ Cw := by
                rw [dist_comm]; exact hCw r
              have htri := dist_triangle (halfPlaneOriginRay H_tilde hHt_flat φ hφ0 hφpi r)
                (halfPlaneRay hact.1 o H_tilde hHt_flat φ hφ0 hφpi r) (F_tilde ((r : ℝ) • w.1))
              rw [dist_comm (halfPlaneOriginRay H_tilde hHt_flat φ hφ0 hφpi r)
                (halfPlaneRay hact.1 o H_tilde hHt_flat φ hφ0 hφpi r)] at htri
              change dist (halfPlaneOriginRay H_tilde hHt_flat φ hφ0 hφpi r) (F_tilde ((r : ℝ) • w.1)) ≤ _
              linarith
        have hline_eq : (fun s : ℝ => H_tilde ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, 0], le_rfl⟩) =
            fun s : ℝ => F_tilde (v_tilde + s • u_tilde.1) :=
          funext fun s => by rw [hsingle_eq s, hHt_bdy s]
        refine ⟨F_tilde, H_tilde, ξ_tilde_pos, ξ_tilde_neg, hFt_flat,
          fun t => by obtain ⟨u, hu⟩ := hct_near t; exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self u)).trans hu,
          hHt_flat, fun s => by rw [hsingle_eq s, hHt_bdy s]; exact Set.mem_range_self _, hinter,
          by rw [hline_eq]; exact htilde_ends,
          fun h => by rw [h, titsAngle_self] at hpp; linarith [hang_p_gp, hθk_pos k],
          fun h => by rw [h, titsAngle_self] at hpn; linarith [hang_p_gn, hθk_lt k, Real.pi_pos],
          by rw [hpp, hang_p_gp]; exact min_le_left _ _⟩
      choose F_k H_k ξ_pos_k ξ_neg_k hFk hck_near hHk hh_in hinter_k hξ_end_k hξ_ne1 hξ_ne2 hmin_le using hstep_k
      have hmin_tend : Tendsto (fun k => min (titsAngle (ξ_pos_k k) g_pos) (titsAngle (ξ_pos_k k) g_neg))
          atTop (nhds 0) := by
        have hθ_zero : Tendsto θ_k atTop (nhds 0) := by
          have hshift : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
            have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            refine h0.congr fun k => ?_
            simp only [Nat.cast_add, Nat.cast_one]
            ring
          have h1 : Tendsto (fun k : ℕ => (Real.pi / 4) * (1 / ((k : ℝ) + 2))) atTop (nhds ((Real.pi / 4) * 0)) :=
            tendsto_const_nhds.mul hshift
          rw [mul_zero] at h1
          refine h1.congr fun k => ?_; dsimp [θ_k]; field_simp
        exact squeeze_zero (fun k => le_min (titsAngle_nonneg _ _) (titsAngle_nonneg _ _)) hmin_le hθ_zero
      exact lemma_rt_no_accum hact.1 ⟨hact.2.1, hact.2.2.2⟩ hrank hinputs o g_iso c τ g_pos g_neg hc hτ
        (fun t => hg_axis t) hends a ha_pos F_k hFk hck_near H_k hHk hh_in hinter_k
        ξ_pos_k ξ_neg_k hξ_end_k (fun k => ⟨hξ_ne1 k, hξ_ne2 k⟩) hmin_tend
    have hF2_H' : ContainsFreeSubgroup2 H' :=
      containsFreeSubgroup2_of_injective hK_equiv.symm.toMonoidHom hK_equiv.symm.injective hF2_K
    exact containsFreeSubgroup2_of_subgroup hF2_H'

end SubgroupsCAT0Tits
