-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Visual Boundary, Cone Topology, Tits Angle, and Lemma 3.2 (Contraction)

From `IsCAT0 X` and `[ProperSpace X]` alone (zero external citations!), we prove:
- Geodesic segment uniqueness and convexity of the distance function
- Pointwise convergence characterization, Hausdorffness, compactness, and first-countability
  of `GeodesicRay o` with the cone topology (`ContinuousMap.compactOpen`)
- Sequential compactness of `X ∪ ∂X` for sequences in `X` escaping to infinity (`exists_tendstoRay_subseq`)
- Monotonicity, bounds, lower semicontinuity, and isometry invariance of `titsAngle`
- Existence, uniqueness, continuity, and group-action axioms for the induced isometric action
  `boundaryAct` on `GeodesicRay o`
- **Lemma 3.2 (`lemma_3_2_contraction`)**: $\pi$-convergence / contraction for arbitrary sequences
  of isometries (without proper discontinuity or discreteness), proved directly from `IsCAT0`
-/

@[expose] public section

namespace SubgroupsCAT0Tits.Boundary

open Filter Topology

section CAT0Segments

variable {X : Type*} [MetricSpace X]

lemma ray_dist_zero {o : X} (ξ : GeodesicRay o) (t : NNReal) :
    dist o (ξ t) = (t : ℝ) := by
  have h := ξ.dist_eq 0 t
  rw [ξ.map_zero', NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg] at h
  exact h

lemma ray_dist_zero_comm {o : X} (ξ : GeodesicRay o) (t : NNReal) :
    dist (ξ t) o = (t : ℝ) := by
  rw [dist_comm, ray_dist_zero]

lemma seg_dist_left {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (γ t) = t * dist x y := by
  have h := hγ.2.2 0 ⟨le_rfl, zero_le_one⟩ t ht
  rw [hγ.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
  exact h

lemma seg_dist_right {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ t) y = (1 - t) * dist x y := by
  have h := hγ.2.2 t ht 1 ⟨zero_le_one, le_rfl⟩
  rw [hγ.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  exact h

lemma seg_reverse {x y : X} {γ : ℝ → X} (hγ : IsGeodesicSegment x y γ) :
    IsGeodesicSegment y x (fun t => γ (1 - t)) := by
  refine ⟨by simp [hγ.2.1], by simp [hγ.1], fun s hs t ht => ?_⟩
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hγ.2.2 (1 - s) hs' (1 - t) ht', dist_comm]
  have : |(1 - s) - (1 - t)| = |s - t| := by
    rw [show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]
  rw [this]

lemma seg_comp_isometry {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Isometry f)
    {x y : X} {γ : ℝ → X} (hγ : IsGeodesicSegment x y γ) :
    IsGeodesicSegment (f x) (f y) (fun t => f (γ t)) := by
  refine ⟨by dsimp; rw [hγ.1], by dsimp; rw [hγ.2.1], fun s hs t ht => ?_⟩
  dsimp
  rw [hf.dist_eq, hf.dist_eq, hγ.2.2 s hs t ht]

lemma seg_of_ray {o : X} (ξ : GeodesicRay o) (R : NNReal) :
    IsGeodesicSegment o (ξ R) (fun t => ξ (Real.toNNReal (t * (R : ℝ)))) := by
  refine ⟨?_, ?_, fun s hs t ht => ?_⟩
  · dsimp; rw [zero_mul, Real.toNNReal_zero, ξ.map_zero']
  · dsimp; rw [one_mul, Real.toNNReal_coe]
  · dsimp
    rw [ξ.dist_eq, ray_dist_zero,
      Real.coe_toNNReal _ (mul_nonneg hs.1 R.coe_nonneg),
      Real.coe_toNNReal _ (mul_nonneg ht.1 R.coe_nonneg),
      ← sub_mul, abs_mul, abs_of_nonneg R.coe_nonneg]

lemma seg_subsegment {x y : X} {γ : ℝ → X} (hγ : IsGeodesicSegment x y γ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsGeodesicSegment x (γ a) (fun t => γ (t * a)) := by
  refine ⟨by simp [hγ.1], by simp, fun s hs t ht => ?_⟩
  have hsa : s * a ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 ha0, by nlinarith [hs.1, hs.2]⟩
  have hta : t * a ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 ha0, by nlinarith [ht.1, ht.2]⟩
  dsimp
  rw [hγ.2.2 (s * a) hsa (t * a) hta, seg_dist_left hγ ⟨ha0, ha1⟩, ← sub_mul, abs_mul,
    abs_of_nonneg ha0, mul_assoc]

lemma cat0_dist_le_mul (hcat : IsCAT0 X) {x y z : X} {γ η : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) (hη : IsGeodesicSegment x z η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ t) (η t) ≤ t * dist y z := by
  have hsq := hcat.2 x y z γ η hγ hη t ht t ht
  have hrhs : (t ^ 2 - t * t) * dist x y ^ 2 + (t ^ 2 - t * t) * dist x z ^ 2 +
      t * t * dist y z ^ 2 = (t * dist y z) ^ 2 := by ring
  rw [hrhs] at hsq
  have hnn : 0 ≤ t * dist y z := mul_nonneg ht.1 dist_nonneg
  nlinarith [sq_nonneg (dist (γ t) (η t) - t * dist y z), dist_nonneg (x := γ t) (y := η t)]

lemma seg_unique (hcat : IsCAT0 X) {x y : X} {γ₁ γ₂ : ℝ → X}
    (h₁ : IsGeodesicSegment x y γ₁) (h₂ : IsGeodesicSegment x y γ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    γ₁ t = γ₂ t := by
  have h := cat0_dist_le_mul hcat h₁ h₂ ht
  rw [dist_self, mul_zero] at h
  exact dist_le_zero.mp h

lemma cat0_dist_convex (hcat : IsCAT0 X) {x₁ y₁ x₂ y₂ : X} {γ η : ℝ → X}
    (hγ : IsGeodesicSegment x₁ y₁ γ) (hη : IsGeodesicSegment x₂ y₂ η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ t) (η t) ≤ (1 - t) * dist x₁ x₂ + t * dist y₁ y₂ := by
  obtain ⟨ζ, hζ⟩ := hcat.1 x₁ y₂
  have h1 : dist (γ t) (ζ t) ≤ t * dist y₁ y₂ := cat0_dist_le_mul hcat hγ hζ ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 : dist (ζ t) (η t) ≤ (1 - t) * dist x₁ x₂ := by
    have := cat0_dist_le_mul hcat (seg_reverse hζ) (seg_reverse hη) ht'
    simpa [sub_sub_cancel] using this
  linarith [dist_triangle (γ t) (ζ t) (η t)]

lemma ray_dist_le_mul (hcat : IsCAT0 X) {o : X} (ξ η : GeodesicRay o)
    {s t : NNReal} (hst : s ≤ t) (ht : 0 < (t : ℝ)) :
    dist (ξ s) (η s) ≤ ((s : ℝ) / t) * dist (ξ t) (η t) := by
  have h := cat0_dist_le_mul hcat (seg_of_ray ξ t) (seg_of_ray η t)
    ⟨div_nonneg s.coe_nonneg ht.le, (div_le_one ht).mpr hst⟩
  have hsub : Real.toNNReal ((s : ℝ) / (t : ℝ) * (t : ℝ)) = s := by
    rw [div_mul_cancel₀ _ ht.ne', Real.toNNReal_coe]
  simpa [hsub] using h

lemma ray_dist_mono (hcat : IsCAT0 X) {o : X} (ξ η : GeodesicRay o)
    {s t : NNReal} (hst : s ≤ t) :
    dist (ξ s) (η s) ≤ dist (ξ t) (η t) := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from t.coe_nonneg) with ht0 | htpos
  · have ht' : t = 0 := by ext; exact ht0.symm
    have hs' : s = 0 := le_antisymm (hst.trans ht'.le) (NNReal.coe_nonneg s)
    simp [hs', ht', ξ.map_zero', η.map_zero']
  · calc dist (ξ s) (η s) ≤ ((s : ℝ) / t) * dist (ξ t) (η t) :=
          ray_dist_le_mul hcat ξ η hst htpos
      _ ≤ 1 * dist (ξ t) (η t) :=
          mul_le_mul_of_nonneg_right ((div_le_one htpos).mpr hst) dist_nonneg
      _ = dist (ξ t) (η t) := one_mul _

noncomputable def geoSeg (hcat : IsCAT0 X) (x y : X) : ℝ → X :=
  Classical.choose (hcat.1 x y)

lemma geoSeg_spec (hcat : IsCAT0 X) (x y : X) : IsGeodesicSegment x y (geoSeg hcat x y) :=
  Classical.choose_spec (hcat.1 x y)

noncomputable def rayProj (hcat : IsCAT0 X) (o x : X) (r : NNReal) : X :=
  geoSeg hcat o x (min 1 ((r : ℝ) / dist o x))

lemma dist_rayProj_self (hcat : IsCAT0 X) (o x : X) (r : NNReal) :
    dist o (rayProj hcat o x r) ≤ r := by
  by_cases hx : dist o x = 0
  · have hox : o = x := dist_eq_zero.mp hx
    subst hox
    have h01 : min 1 ((r : ℝ) / dist o o) ∈ Set.Icc (0 : ℝ) 1 := by simp [dist_self]
    rw [rayProj, seg_dist_left (geoSeg_spec hcat o o) h01, dist_self, mul_zero]
    exact r.coe_nonneg
  · have hpos : 0 < dist o x := lt_of_le_of_ne dist_nonneg (Ne.symm hx)
    have h01 : min 1 ((r : ℝ) / dist o x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (div_nonneg r.coe_nonneg hpos.le), min_le_left _ _⟩
    rw [rayProj, seg_dist_left (geoSeg_spec hcat o x) h01]
    calc min 1 ((r : ℝ) / dist o x) * dist o x
        ≤ ((r : ℝ) / dist o x) * dist o x :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = r := div_mul_cancel₀ _ hx

lemma dist_rayProj_of_le (hcat : IsCAT0 X) (o x : X) {r s : NNReal}
    (hr : (r : ℝ) ≤ dist o x) (hs : (s : ℝ) ≤ dist o x) :
    dist (rayProj hcat o x r) (rayProj hcat o x s) = |(r : ℝ) - (s : ℝ)| := by
  by_cases hx : dist o x = 0
  · have hr0 : (r : ℝ) = 0 := le_antisymm (hr.trans hx.le) r.coe_nonneg
    have hs0 : (s : ℝ) = 0 := le_antisymm (hs.trans hx.le) s.coe_nonneg
    have hox : o = x := dist_eq_zero.mp hx
    subst hox
    simp [rayProj, hr0, hs0, dist_self]
  · have hpos : 0 < dist o x := lt_of_le_of_ne dist_nonneg (Ne.symm hx)
    have hr1 : (r : ℝ) / dist o x ≤ 1 := (div_le_one hpos).mpr hr
    have hs1 : (s : ℝ) / dist o x ≤ 1 := (div_le_one hpos).mpr hs
    have hminr : min 1 ((r : ℝ) / dist o x) = (r : ℝ) / dist o x := min_eq_right hr1
    have hmins : min 1 ((s : ℝ) / dist o x) = (s : ℝ) / dist o x := min_eq_right hs1
    rw [rayProj, rayProj, hminr, hmins,
      (geoSeg_spec hcat o x).2.2 _ ⟨div_nonneg r.coe_nonneg hpos.le, hr1⟩
        _ ⟨div_nonneg s.coe_nonneg hpos.le, hs1⟩,
      ← sub_div, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hx]

lemma rayProj_zero (hcat : IsCAT0 X) (o x : X) : rayProj hcat o x 0 = o := by
  simp [rayProj, (geoSeg_spec hcat o x).1]

lemma rayProj_rayProj_dist_le (hcat : IsCAT0 X) (o x y : X) {r R : NNReal}
    (hrR : (r : ℝ) ≤ R) (hR_x : (R : ℝ) ≤ dist o x) (hR_y : (R : ℝ) ≤ dist o y)
    (hR_pos : 0 < (R : ℝ)) :
    dist (rayProj hcat o x r) (rayProj hcat o y r) ≤
      ((r : ℝ) / R) * dist (rayProj hcat o x R) (rayProj hcat o y R) := by
  have hx_pos : 0 < dist o x := lt_of_lt_of_le hR_pos hR_x
  have hy_pos : 0 < dist o y := lt_of_lt_of_le hR_pos hR_y
  have hsegx := seg_subsegment (geoSeg_spec hcat o x) (div_nonneg hR_pos.le hx_pos.le)
    ((div_le_one hx_pos).mpr hR_x)
  have hsegy := seg_subsegment (geoSeg_spec hcat o y) (div_nonneg hR_pos.le hy_pos.le)
    ((div_le_one hy_pos).mpr hR_y)
  have ht : (r : ℝ) / R ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg r.coe_nonneg hR_pos.le, (div_le_one hR_pos).mpr hrR⟩
  have hle := cat0_dist_le_mul hcat hsegx hsegy ht
  have hminRx : min 1 ((R : ℝ) / dist o x) = (R : ℝ) / dist o x :=
    min_eq_right ((div_le_one hx_pos).mpr hR_x)
  have hminRy : min 1 ((R : ℝ) / dist o y) = (R : ℝ) / dist o y :=
    min_eq_right ((div_le_one hy_pos).mpr hR_y)
  have hminrx : min 1 ((r : ℝ) / dist o x) = (r : ℝ) / dist o x :=
    min_eq_right ((div_le_one hx_pos).mpr (hrR.trans hR_x))
  have hminry : min 1 ((r : ℝ) / dist o y) = (r : ℝ) / dist o y :=
    min_eq_right ((div_le_one hy_pos).mpr (hrR.trans hR_y))
  have hmulx : ((r : ℝ) / R) * ((R : ℝ) / dist o x) = (r : ℝ) / dist o x := by
    field_simp [hR_pos.ne']
  have hmuly : ((r : ℝ) / R) * ((R : ℝ) / dist o y) = (r : ℝ) / dist o y := by
    field_simp [hR_pos.ne']
  simpa [rayProj, hminRx, hminRy, hminrx, hminry, hmulx, hmuly] using hle

lemma tendstoRay_iff_rayProj (hcat : IsCAT0 X) {o : X} {x : ℕ → X} {ξ : GeodesicRay o} :
    TendstoRay o x ξ ↔
      Tendsto (fun n => dist o (x n)) atTop atTop ∧
      ∀ r : NNReal, Tendsto (fun n => rayProj hcat o (x n) r) atTop (nhds (ξ r)) := by
  constructor
  · intro ⟨hd, hγ⟩
    exact ⟨hd, fun r => hγ r (fun n => geoSeg hcat o (x n)) (fun n => geoSeg_spec hcat o (x n))⟩
  · intro ⟨hd, hr⟩
    refine ⟨hd, fun r γ hγ => ?_⟩
    have heq : (fun n => γ n (min 1 ((r : ℝ) / dist o (x n)))) =
        (fun n => rayProj hcat o (x n) r) := by
      ext n
      have h01 : min 1 ((r : ℝ) / dist o (x n)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (div_nonneg r.coe_nonneg dist_nonneg), min_le_left _ _⟩
      exact seg_unique hcat (hγ n) (geoSeg_spec hcat o (x n)) h01
    rw [heq]
    exact hr r

end CAT0Segments

section ConeTopology

variable {X : Type*} [MetricSpace X]

lemma ray_continuous_eval (o : X) (t : NNReal) :
    Continuous (fun ξ : GeodesicRay o => ξ t) :=
  (continuous_eval_const t).comp (continuous_induced_dom (f := GeodesicRay.toContinuousMap))

/-- On `GeodesicRay o`, the cone topology (`ContinuousMap.compactOpen`) coincides with the
product topology (pointwise convergence on `NNReal`). -/
lemma ray_inducing_toFun (o : X) :
    Topology.IsInducing (fun ξ : GeodesicRay o => (ξ : NNReal → X)) := by
  rw [Topology.isInducing_iff_nhds]
  intro ξ
  apply le_antisymm
  · exact (tendsto_pi_nhds.mpr fun t => (ray_continuous_eval o t).continuousAt).le_comap
  · rw [nhds_induced, ← Filter.tendsto_iff_comap]
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcov : K ⊆ ⋃ t : NNReal, Metric.ball t (ε / 3) :=
      fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (by linarith)⟩
    obtain ⟨S, hScov⟩ := hK.elim_finite_subcover (fun t : NNReal => Metric.ball t (ε / 3))
      (fun _ => Metric.isOpen_ball) hcov
    let U : Set (NNReal → X) := ⋂ t ∈ S, {f | dist (f t) (ξ t) < ε / 3}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun t _ => isOpen_lt
        ((continuous_apply t).dist continuous_const) continuous_const
    have hU_mem : U ∈ nhds (ξ : NNReal → X) :=
      hU_open.mem_nhds (Set.mem_iInter₂.mpr fun t _ => by simp [dist_self]; linarith)
    refine Filter.mem_of_superset (Filter.preimage_mem_comap hU_mem) fun η hη t ht => ?_
    rcases Set.mem_iUnion₂.mp (hScov ht) with ⟨s, hsS, hts⟩
    have hηs : dist (η s) (ξ s) < ε / 3 := Set.mem_iInter₂.mp hη s hsS
    have hts' : |(t : ℝ) - (s : ℝ)| < ε / 3 := by
      simpa [Metric.mem_ball, NNReal.dist_eq] using hts
    have h1 : dist (ξ t) (ξ s) < ε / 3 := by rw [ξ.dist_eq]; exact hts'
    have h2 : dist (η s) (η t) < ε / 3 := by rw [η.dist_eq, abs_sub_comm]; exact hts'
    change dist (ξ t) (η t) < ε
    calc dist (ξ t) (η t)
        ≤ dist (ξ t) (ξ s) + dist (ξ s) (η s) + dist (η s) (η t) := dist_triangle4 _ _ _ _
      _ = dist (ξ t) (ξ s) + dist (η s) (ξ s) + dist (η s) (η t) := by rw [dist_comm (ξ s)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

lemma ray_tendsto_iff_pointwise {o : X} {ι : Type*} {l : Filter ι}
    {u : ι → GeodesicRay o} {ξ : GeodesicRay o} :
    Tendsto u l (nhds ξ) ↔ ∀ t : NNReal, Tendsto (fun i => u i t) l (nhds (ξ t)) := by
  rw [(ray_inducing_toFun o).tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

lemma ray_t2Space (o : X) : T2Space (GeodesicRay o) :=
  Topology.IsEmbedding.t2Space ⟨ray_inducing_toFun o, fun _ _ h => GeodesicRay.ext h⟩

/-- Under `[ProperSpace X]`, the visual boundary `GeodesicRay o` is compact in the cone topology. -/
lemma ray_compactSpace [ProperSpace X] (o : X) : CompactSpace (GeodesicRay o) := by
  let B : NNReal → Type _ := fun t => Metric.closedBall o (t : ℝ)
  have : ∀ t : NNReal, CompactSpace (B t) := fun t =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall o (t : ℝ))
  let e : GeodesicRay o → ∀ t : NNReal, B t := fun ξ t =>
    ⟨ξ t, by
      rw [Metric.mem_closedBall, ray_dist_zero_comm]⟩
  have he_ind : Topology.IsInducing e := by
    have hcomp : (fun f : ∀ t : NNReal, B t => fun t => (f t).1) ∘ e =
        (fun ξ : GeodesicRay o => (ξ : NNReal → X)) := rfl
    have hpi : Topology.IsInducing (fun f : ∀ t : NNReal, B t => fun t => (f t).1) :=
      Topology.IsInducing.piMap (fun _ => Topology.IsInducing.subtypeVal)
    exact Topology.IsInducing.of_comp (by
      rw [hpi.continuous_iff]; exact (ray_inducing_toFun o).continuous)
      hpi.continuous (hcomp ▸ ray_inducing_toFun o)
  have he_range : IsClosed (Set.range e) := by
    have hEq : Set.range e =
        {f : ∀ t : NNReal, B t | (f 0).1 = o} ∩
        ⋂ (s : NNReal) (t : NNReal),
          {f : ∀ t : NNReal, B t | dist (f s).1 (f t).1 = |(s : ℝ) - (t : ℝ)|} := by
      ext f
      simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro ⟨ξ, rfl⟩
        exact ⟨ξ.map_zero', fun s t => ξ.dist_eq s t⟩
      · rintro ⟨h0, hd⟩
        exact ⟨⟨fun t => (f t).1, h0, hd⟩, by ext t; rfl⟩
    rw [hEq]
    refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun t => ?_)
    · exact isClosed_eq (continuous_subtype_val.comp (continuous_apply 0)) continuous_const
    · exact isClosed_eq
        ((continuous_subtype_val.comp (continuous_apply s)).dist
          (continuous_subtype_val.comp (continuous_apply t))) continuous_const
  rw [← isCompact_univ_iff, he_ind.isCompact_iff, Set.image_univ]
  exact he_range.isCompact

/-- Under `IsCAT0 X`, the cone topology on `GeodesicRay o` is first countable. -/
lemma ray_firstCountable (hcat : IsCAT0 X) (o : X) : FirstCountableTopology (GeodesicRay o) := by
  refine ⟨fun ξ => ?_⟩
  let V : ℕ → Set (GeodesicRay o) := fun n => {η | dist (η n) (ξ n) < 1 / ((n : ℝ) + 1)}
  have hbas : (nhds ξ).HasBasis (fun _ : ℕ => True) V := by
    rw [Filter.hasBasis_iff]
    intro U
    constructor
    · intro hU
      rw [(ray_inducing_toFun o).nhds_eq_comap, Filter.mem_comap] at hU
      rcases hU with ⟨W, hW, hWU⟩
      rw [nhds_pi, Filter.mem_pi'] at hW
      rcases hW with ⟨I, tW, htW, hsub⟩
      have hε : ∀ s ∈ I, ∃ ε > 0, Metric.ball (ξ s) ε ⊆ tW s :=
        fun s _ => Metric.mem_nhds_iff.mp (htW s)
      choose ε hεpos hεsub using hε
      let N₁ : ℕ := I.sup (fun s : NNReal => Nat.ceil (s : ℝ))
      have hmin_pos : ∃ δ > 0, ∀ s (hs : s ∈ I), δ ≤ ε s hs := by
        by_cases hI : I.Nonempty
        · let Sε : Finset ℝ := I.attach.image (fun x => ε x.1 x.2)
          have hSε : Sε.Nonempty := by
            rcases hI with ⟨s, hs⟩
            exact ⟨ε s hs, Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩⟩
          obtain ⟨δ, hδmem, hδle⟩ := Sε.exists_min_image id hSε
          rcases Finset.mem_image.mp hδmem with ⟨⟨s₀, hs₀⟩, _, rfl⟩
          exact ⟨ε s₀ hs₀, hεpos s₀ hs₀, fun s hs =>
            hδle (ε s hs) (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)⟩
        · exact ⟨1, zero_lt_one, fun s hs => absurd ⟨s, hs⟩ hI⟩
      rcases hmin_pos with ⟨δ, hδpos, hδle⟩
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hδpos
      let N : ℕ := max N₁ N₂
      refine ⟨N, trivial, fun η hη => hWU (hsub fun s hs => hεsub s hs ?_)⟩
      rw [Metric.mem_ball]
      have hsN : s ≤ (N : NNReal) := by
        change (s : ℝ) ≤ (N : ℝ)
        have h1 : (s : ℝ) ≤ (Nat.ceil (s : ℝ) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil (s : ℝ) ≤ N₁ := Finset.le_sup (f := fun r : NNReal => Nat.ceil (r : ℝ)) hs
        have h3 : N₁ ≤ N := le_max_left _ _
        exact h1.trans (Nat.cast_le.mpr (h2.trans h3))
      have hmono := ray_dist_mono hcat η ξ hsN
      have hlt : 1 / ((N : ℝ) + 1) < δ := by
        have hle : (N₂ : ℝ) + 1 ≤ (N : ℝ) + 1 := by
          have : N₂ ≤ N := le_max_right _ _
          exact_mod_cast Nat.add_le_add_right this 1
        exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN₂
      exact hmono.trans_lt (hη.trans (hlt.trans_le (hδle s hs)))
    · rintro ⟨n, -, hsub⟩
      have hopen : IsOpen (V n) :=
        isOpen_lt ((ray_continuous_eval o n).dist continuous_const) continuous_const
      exact Filter.mem_of_superset (hopen.mem_nhds (by simp [V, dist_self]; positivity)) hsub
  exact hbas.isCountablyGenerated

/-- Under `IsCAT0 X` and `[ProperSpace X]`, every sequence `x : ℕ → X` escaping to infinity
(`d(o, x_n) → ∞`) has a subsequence converging in `X ∪ ∂X` to some ray `ξ : GeodesicRay o`. -/
lemma exists_tendstoRay_subseq (hcat : IsCAT0 X) [ProperSpace X] {o : X} {x : ℕ → X}
    (hinf : Tendsto (fun n => dist o (x n)) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (ξ : GeodesicRay o), StrictMono φ ∧ TendstoRay o (x ∘ φ) ξ := by
  let B : ℕ → Type _ := fun k => Metric.closedBall o (k : ℝ)
  have : ∀ k : ℕ, CompactSpace (B k) := fun k =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall o (k : ℝ))
  let seq : ℕ → ∀ k : ℕ, B k := fun n k =>
    ⟨rayProj hcat o (x n) k, by
      rw [Metric.mem_closedBall, dist_comm]
      exact dist_rayProj_self hcat o (x n) k⟩
  obtain ⟨f, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := seq) (fun _ => Set.mem_univ _)
  have hlim_nat : ∀ k : ℕ, Tendsto (fun n => rayProj hcat o (x (φ n)) k) atTop (nhds (f k).1) :=
    fun k => continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim) k)
  have hinf_sub : Tendsto (fun n => dist o (x (φ n))) atTop atTop :=
    hinf.comp hφ.tendsto_atTop
  have hconv : ∀ r : NNReal, ∃ y : X, Tendsto (fun n => rayProj hcat o (x (φ n)) r) atTop (nhds y) := by
    intro r
    let K : ℕ := max 1 (Nat.ceil (r : ℝ))
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.ceil (r : ℝ)))
    have hrK : (r : ℝ) ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hcauchy_K : CauchySeq (fun n => rayProj hcat o (x (φ n)) K) :=
      (hlim_nat K).cauchySeq
    have hcauchy_r : CauchySeq (fun n => rayProj hcat o (x (φ n)) r) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hinf_sub (K : ℝ)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hcauchy_K ε hε
      refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
      have hmK : (K : ℝ) ≤ dist o (x (φ m)) := hN₁ m (le_trans (le_max_left _ _) hm)
      have hnK : (K : ℝ) ≤ dist o (x (φ n)) := hN₁ n (le_trans (le_max_left _ _) hn)
      have hle := rayProj_rayProj_dist_le hcat o (x (φ m)) (x (φ n)) (r := r) (R := (K : NNReal))
        hrK hmK hnK hKpos
      have hfrac : (r : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr hrK
      calc dist (rayProj hcat o (x (φ m)) r) (rayProj hcat o (x (φ n)) r)
          ≤ ((r : ℝ) / K) * dist (rayProj hcat o (x (φ m)) K) (rayProj hcat o (x (φ n)) K) := hle
        _ ≤ 1 * dist (rayProj hcat o (x (φ m)) K) (rayProj hcat o (x (φ n)) K) :=
            mul_le_mul_of_nonneg_right hfrac dist_nonneg
        _ = dist (rayProj hcat o (x (φ m)) K) (rayProj hcat o (x (φ n)) K) := one_mul _
        _ < ε := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    exact cauchySeq_tendsto_of_complete hcauchy_r
  choose ξ_fun hξ_lim using hconv
  have hξ0 : ξ_fun 0 = o := by
    have h0 : Tendsto (fun n => rayProj hcat o (x (φ n)) 0) atTop (nhds o) := by
      simp [rayProj_zero]
    exact tendsto_nhds_unique (hξ_lim 0) h0
  have hξdist : ∀ s t : NNReal, dist (ξ_fun s) (ξ_fun t) = |(s : ℝ) - (t : ℝ)| := by
    intro s t
    have h1 : Tendsto (fun n => dist (rayProj hcat o (x (φ n)) s) (rayProj hcat o (x (φ n)) t))
        atTop (nhds (dist (ξ_fun s) (ξ_fun t))) := (hξ_lim s).dist (hξ_lim t)
    have h2 : Tendsto (fun n => dist (rayProj hcat o (x (φ n)) s) (rayProj hcat o (x (φ n)) t))
        atTop (nhds |(s : ℝ) - (t : ℝ)|) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop.mp hinf_sub) (max (s : ℝ) (t : ℝ))] with n hn
      exact (dist_rayProj_of_le hcat o (x (φ n)) (le_trans (le_max_left _ _) hn)
        (le_trans (le_max_right _ _) hn)).symm
    exact tendsto_nhds_unique h1 h2
  let ξ : GeodesicRay o := ⟨ξ_fun, hξ0, hξdist⟩
  exact ⟨φ, ξ, hφ, (tendstoRay_iff_rayProj hcat).mpr ⟨hinf_sub, hξ_lim⟩⟩

end ConeTopology

section TitsAngleProps

variable {X : Type*} [MetricSpace X]

lemma titsAngle_ratio_nonneg {o : X} (ξ η : GeodesicRay o) (t : Set.Ioi (0 : ℝ)) :
    0 ≤ dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) := by
  have htpos : 0 < t.1 := t.2
  exact div_nonneg dist_nonneg (by linarith)

lemma titsAngle_ratio_le_one {o : X} (ξ η : GeodesicRay o) (t : Set.Ioi (0 : ℝ)) :
    dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) ≤ 1 := by
  have htpos : 0 < t.1 := t.2
  have ht : 0 < 2 * t.1 := by linarith
  rw [div_le_one ht]
  have h1 : dist (ξ ⟨t.1, htpos.le⟩) o = t.1 := ray_dist_zero_comm ξ ⟨t.1, htpos.le⟩
  have h2 : dist o (η ⟨t.1, htpos.le⟩) = t.1 := ray_dist_zero η ⟨t.1, htpos.le⟩
  linarith [dist_triangle (ξ ⟨t.1, htpos.le⟩) o (η ⟨t.1, htpos.le⟩)]

lemma titsAngle_ratio_bddAbove {o : X} (ξ η : GeodesicRay o) :
    BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact titsAngle_ratio_le_one ξ η t⟩

lemma titsAngle_ratio_mono (hcat : IsCAT0 X) {o : X} (ξ η : GeodesicRay o)
    {s t : Set.Ioi (0 : ℝ)} (hst : s.1 ≤ t.1) :
    dist (ξ ⟨s.1, s.2.le⟩) (η ⟨s.1, s.2.le⟩) / (2 * s.1) ≤
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) := by
  have hspos : 0 < s.1 := s.2
  have htpos : 0 < t.1 := t.2
  have hle := ray_dist_le_mul hcat ξ η (s := ⟨s.1, hspos.le⟩) (t := ⟨t.1, htpos.le⟩) hst htpos
  have hs : 0 < 2 * s.1 := by linarith
  have ht : 0 < 2 * t.1 := by linarith
  rw [div_le_div_iff₀ hs ht]
  have h2 : dist (ξ ⟨s.1, hspos.le⟩) (η ⟨s.1, hspos.le⟩) * (2 * t.1) ≤
      (s.1 / t.1 * dist (ξ ⟨t.1, htpos.le⟩) (η ⟨t.1, htpos.le⟩)) * (2 * t.1) :=
    mul_le_mul_of_nonneg_right hle ht.le
  have h3 : (s.1 / t.1 * dist (ξ ⟨t.1, htpos.le⟩) (η ⟨t.1, htpos.le⟩)) * (2 * t.1) =
      dist (ξ ⟨t.1, htpos.le⟩) (η ⟨t.1, htpos.le⟩) * (2 * s.1) := by
    field_simp [htpos.ne']
  linarith

lemma titsAngle_sup_nonneg {o : X} (ξ η : GeodesicRay o) :
    0 ≤ ⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) :=
  le_ciSup_of_le (titsAngle_ratio_bddAbove ξ η) ⟨1, zero_lt_one⟩
    (titsAngle_ratio_nonneg ξ η ⟨1, zero_lt_one⟩)

lemma titsAngle_sup_le_one {o : X} (ξ η : GeodesicRay o) :
    (⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ 1 :=
  ciSup_le (titsAngle_ratio_le_one ξ η)

lemma titsAngle_nonneg {o : X} (ξ η : GeodesicRay o) : 0 ≤ titsAngle ξ η := by
  unfold titsAngle
  have h := Real.arcsin_nonneg.mpr (titsAngle_sup_nonneg ξ η)
  linarith

lemma titsAngle_le_pi {o : X} (ξ η : GeodesicRay o) : titsAngle ξ η ≤ Real.pi := by
  unfold titsAngle
  have h := Real.arcsin_le_pi_div_two
    (⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1))
  linarith

lemma titsAngle_symm {o : X} (ξ η : GeodesicRay o) : titsAngle ξ η = titsAngle η ξ := by
  unfold titsAngle
  congr 2
  exact iSup_congr fun t => by rw [dist_comm]

lemma titsAngle_self {o : X} (ξ : GeodesicRay o) : titsAngle ξ ξ = 0 := by
  unfold titsAngle
  simp [dist_self]

lemma sin_half_titsAngle {o : X} (ξ η : GeodesicRay o) :
    Real.sin (titsAngle ξ η / 2) =
      ⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) := by
  unfold titsAngle
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  exact Real.sin_arcsin (by linarith [titsAngle_sup_nonneg ξ η]) (titsAngle_sup_le_one ξ η)

lemma titsAngle_eq_pi_iff {o : X} (ξ η : GeodesicRay o) :
    titsAngle ξ η = Real.pi ↔
      (⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) = 1 := by
  constructor
  · intro h
    have h1 := sin_half_titsAngle ξ η
    rw [h, Real.sin_pi_div_two] at h1
    exact h1.symm
  · intro h
    unfold titsAngle
    rw [h, Real.arcsin_one]
    ring

/-- Lower semicontinuity of `titsAngle` in the cone topology (proved directly from `titsAngle`'s
supremum formula, zero external citations!). -/
lemma titsAngle_le_of_tendsto {o : X} {ξ_seq η_seq : ℕ → GeodesicRay o} {ξ η : GeodesicRay o}
    {L : ℝ} (hξ : Tendsto ξ_seq atTop (nhds ξ)) (hη : Tendsto η_seq atTop (nhds η))
    (hle : ∀ n, titsAngle (ξ_seq n) (η_seq n) ≤ L) :
    titsAngle ξ η ≤ L := by
  have h1 : ∀ t : Set.Ioi (0 : ℝ),
      2 * Real.arcsin (dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ L := by
    intro t
    have hlim : Tendsto (fun n => 2 * Real.arcsin
        (dist (ξ_seq n ⟨t.1, t.2.le⟩) (η_seq n ⟨t.1, t.2.le⟩) / (2 * t.1))) atTop
        (nhds (2 * Real.arcsin (dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)))) := by
      have hd := ((ray_tendsto_iff_pointwise.mp hξ) ⟨t.1, t.2.le⟩).dist
        ((ray_tendsto_iff_pointwise.mp hη) ⟨t.1, t.2.le⟩)
      exact (Real.continuous_arcsin.continuousAt.tendsto.comp (hd.div_const (2 * t.1))).const_mul 2
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    calc 2 * Real.arcsin (dist (ξ_seq n ⟨t.1, t.2.le⟩) (η_seq n ⟨t.1, t.2.le⟩) / (2 * t.1))
        ≤ titsAngle (ξ_seq n) (η_seq n) := by
          unfold titsAngle
          have hle_sup := le_ciSup (titsAngle_ratio_bddAbove (ξ_seq n) (η_seq n)) t
          exact mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin hle_sup) (by norm_num)
      _ ≤ L := hle n
  have hL0 : 0 ≤ L := (titsAngle_nonneg (ξ_seq 0) (η_seq 0)).trans (hle 0)
  by_cases hLpi : Real.pi ≤ L
  · exact (titsAngle_le_pi ξ η).trans hLpi
  · push Not at hLpi
    have hsup : (⨆ t : Set.Ioi (0 : ℝ),
        dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.sin (L / 2) := by
      refine ciSup_le fun t => ?_
      have h2 := h1 t
      have h3 : Real.arcsin (dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ L / 2 := by
        linarith
      have h4 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.arcsin_nonneg.mpr (titsAngle_ratio_nonneg ξ η t), Real.pi_pos])
        (by linarith) h3
      rwa [Real.sin_arcsin (by linarith [titsAngle_ratio_nonneg ξ η t])
        (titsAngle_ratio_le_one ξ η t)] at h4
    unfold titsAngle
    have h5 := Real.arcsin_le_arcsin hsup
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at h5
    linarith

lemma titsAngle_le_of_tendsto_lim {o : X} {ξ_seq η_seq : ℕ → GeodesicRay o}
    {ξ η : GeodesicRay o} {L : ℝ}
    (hξ : Tendsto ξ_seq atTop (nhds ξ)) (hη : Tendsto η_seq atTop (nhds η))
    (hlim : Tendsto (fun n => titsAngle (ξ_seq n) (η_seq n)) atTop (nhds L)) :
    titsAngle ξ η ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ n in atTop, titsAngle (ξ_seq n) (η_seq n) ≤ L + ε :=
    hlim.eventually (ge_mem_nhds (by linarith : L < L + ε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact titsAngle_le_of_tendsto
    (hξ.comp (tendsto_add_atTop_nat N))
    (hη.comp (tendsto_add_atTop_nat N))
    (fun n => hN (n + N) (Nat.le_add_left N n))

end TitsAngleProps

section BoundaryAction

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

lemma ray_eq_of_bdd_dist (hcat : IsCAT0 X) {o : X} {ξ η : GeodesicRay o}
    (hbdd : ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) (η t) ≤ C) : ξ = η := by
  rcases hbdd with ⟨C, hC⟩
  ext s
  apply dist_le_zero.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt (max (s : ℝ) ((s : ℝ) * max C 0 / ε))
  have hs_lt : (s : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left (s : ℝ) _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt s.coe_nonneg hs_lt
  have hsN : s ≤ (N : NNReal) := le_of_lt hs_lt
  have hle := ray_dist_le_mul hcat ξ η hsN hNpos
  have hC' : dist (ξ N) (η N) ≤ max C 0 := (hC N).trans (le_max_left _ _)
  have h2 : (s : ℝ) * max C 0 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right (s : ℝ) _) hN
  have h3 : (s : ℝ) * max C 0 < ε * (N : ℝ) := by
    have := (div_lt_iff₀ hε).mp h2; linarith
  calc dist (ξ s) (η s) ≤ ((s : ℝ) / N) * dist (ξ N) (η N) := hle
    _ ≤ ((s : ℝ) / N) * max C 0 :=
        mul_le_mul_of_nonneg_left hC' (div_nonneg s.coe_nonneg hNpos.le)
    _ = ((s : ℝ) * max C 0) / N := by ring
    _ ≤ ε := (div_le_iff₀ hNpos).mpr h3.le

lemma exists_asymptotic_ray (hcat : IsCAT0 X) [ProperSpace X] {o : X}
    {f : X → X} (hf : Isometry f) (ξ : GeodesicRay o) :
    ∃ η : GeodesicRay o, ∀ t : NNReal, dist (η t) (f (ξ t)) ≤ dist o (f o) := by
  have hinf : Tendsto (fun n : ℕ => dist o (f (ξ n))) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + dist o (f o))
    refine ⟨N, fun n hn => ?_⟩
    have hfn : dist (f o) (f (ξ n)) = (n : ℝ) := by
      rw [hf.dist_eq, ray_dist_zero]; simp
    have htri := dist_triangle (f o) o (f (ξ n))
    rw [dist_comm (f o) o] at htri
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  obtain ⟨φ, η, hφ, hlim⟩ := exists_tendstoRay_subseq hcat hinf
  refine ⟨η, fun t => ?_⟩
  have hlim_t := ((tendstoRay_iff_rayProj hcat).mp hlim).2 t
  have hdist_lim : Tendsto (fun n => dist (rayProj hcat o (f (ξ (φ n))) t) (f (ξ t)))
      atTop (nhds (dist (η t) (f (ξ t)))) := hlim_t.dist tendsto_const_nhds
  have h_rhs_lim : Tendsto (fun n : ℕ => dist o (f o) + ((t : ℝ) / (φ n : ℝ)) * dist o (f o))
      atTop (nhds (dist o (f o))) := by
    have hdiv : Tendsto (fun n : ℕ => ((t : ℝ) / (φ n : ℝ)) * dist o (f o)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (t : ℝ) / (φ n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      simpa using h1.mul tendsto_const_nhds
    simpa using tendsto_const_nhds.add hdiv
  refine le_of_tendsto_of_tendsto hdist_lim h_rhs_lim ?_
  filter_upwards [(tendsto_atTop.mp hφ.tendsto_atTop) (Nat.ceil (t : ℝ) + 1),
    (tendsto_atTop.mp ((tendstoRay_iff_rayProj hcat).mp hlim).1) ((t : ℝ) + 1)] with n hn_φ hn_d
  have ht_le : (t : ℝ) ≤ (φ n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn_φ)
  have hφ_pos : (0 : ℝ) < (φ n : ℝ) := by
    have : 1 ≤ φ n := le_trans (Nat.le_add_left 1 _) hn_φ
    exact_mod_cast this
  let m : NNReal := (φ n : NNReal)
  let d_n : ℝ := dist o (f (ξ m))
  have hn_d' : (t : ℝ) + 1 ≤ d_n := hn_d
  have hdn_pos : 0 < d_n := lt_of_lt_of_le (by linarith [t.coe_nonneg]) hn_d'
  have ht_dn : (t : ℝ) ≤ d_n := by linarith
  have hseg1 := geoSeg_spec hcat o (f (ξ m))
  have hseg2 := seg_comp_isometry hf (seg_of_ray ξ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := hφ_pos
  have hu : (t : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.coe_nonneg hm_pos.le, (div_le_one hm_pos).mpr ht_le⟩
  have hconv := cat0_dist_convex hcat hseg1 hseg2 hu
  have hζu : Real.toNNReal ((t : ℝ) / (m : ℝ) * (m : ℝ)) = t := by
    rw [div_mul_cancel₀ _ hm_pos.ne', Real.toNNReal_coe]
  rw [dist_self, mul_zero, add_zero, hζu] at hconv
  have hconv' : dist (geoSeg hcat o (f (ξ m)) ((t : ℝ) / m)) (f (ξ t)) ≤ dist o (f o) :=
    hconv.trans (by nlinarith [hu.1, dist_nonneg (x := o) (y := f o)])
  have hmin : min 1 ((t : ℝ) / d_n) = (t : ℝ) / d_n := min_eq_right ((div_le_one hdn_pos).mpr ht_dn)
  have hseg_diff : dist (rayProj hcat o (f (ξ m)) t) (geoSeg hcat o (f (ξ m)) ((t : ℝ) / m)) ≤
      ((t : ℝ) / m) * dist o (f o) := by
    rw [rayProj, hmin, hseg1.2.2 _ ⟨div_nonneg t.coe_nonneg hdn_pos.le, (div_le_one hdn_pos).mpr ht_dn⟩
      _ hu]
    have hdm : |d_n - (m : ℝ)| ≤ dist o (f o) := by
      have hfm : dist (f o) (f (ξ m)) = (m : ℝ) := by
        rw [hf.dist_eq, ray_dist_zero]
      have h1 : d_n ≤ dist o (f o) + (m : ℝ) := by
        simpa [d_n, hfm] using dist_triangle o (f o) (f (ξ m))
      have h2 : (m : ℝ) ≤ dist o (f o) + d_n := by
        have := dist_triangle (f o) o (f (ξ m))
        rw [dist_comm (f o) o, hfm] at this
        exact this
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have halg : |(t : ℝ) / d_n - (t : ℝ) / (m : ℝ)| * d_n = ((t : ℝ) / (m : ℝ)) * |d_n - (m : ℝ)| := by
      have heq : (t : ℝ) / d_n - (t : ℝ) / (m : ℝ) = -(((t : ℝ) / (m : ℝ)) * (d_n - (m : ℝ)) / d_n) := by
        field_simp [hdn_pos.ne', hm_pos.ne']; ring
      rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg (div_nonneg t.coe_nonneg hm_pos.le),
        abs_of_pos hdn_pos, div_mul_cancel₀ _ hdn_pos.ne']
    rw [halg]
    exact mul_le_mul_of_nonneg_left hdm (div_nonneg t.coe_nonneg hm_pos.le)
  calc dist (rayProj hcat o (f (ξ (φ n))) t) (f (ξ t))
      ≤ dist (rayProj hcat o (f (ξ m)) t) (geoSeg hcat o (f (ξ m)) ((t : ℝ) / m)) +
          dist (geoSeg hcat o (f (ξ m)) ((t : ℝ) / m)) (f (ξ t)) := dist_triangle _ _ _
    _ ≤ ((t : ℝ) / m) * dist o (f o) + dist o (f o) := add_le_add hseg_diff hconv'
    _ = dist o (f o) + ((t : ℝ) / (φ n : ℝ)) * dist o (f o) := by
        simp [m]; ring

noncomputable def boundaryAct (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X)
    (g : G) (ξ : GeodesicRay o) : GeodesicRay o :=
  Classical.choose (exists_asymptotic_ray hcat (hiso g) ξ)

lemma dist_boundaryAct_le (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X)
    (g : G) (ξ : GeodesicRay o) (t : NNReal) :
    dist (boundaryAct hcat hiso o g ξ t) (g • ξ t) ≤ dist o (g • o) :=
  Classical.choose_spec (exists_asymptotic_ray hcat (hiso g) ξ) t

lemma boundaryAct_unique (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X)
    (g : G) (ξ η : GeodesicRay o)
    (hbdd : ∃ C : ℝ, ∀ t : NNReal, dist (η t) (g • ξ t) ≤ C) :
    η = boundaryAct hcat hiso o g ξ := by
  rcases hbdd with ⟨C, hC⟩
  refine ray_eq_of_bdd_dist hcat ⟨C + dist o (g • o), fun t => ?_⟩
  calc dist (η t) (boundaryAct hcat hiso o g ξ t)
      ≤ dist (η t) (g • ξ t) + dist (g • ξ t) (boundaryAct hcat hiso o g ξ t) := dist_triangle _ _ _
    _ = dist (η t) (g • ξ t) + dist (boundaryAct hcat hiso o g ξ t) (g • ξ t) := by rw [dist_comm (g • ξ t)]
    _ ≤ C + dist o (g • o) := add_le_add (hC t) (dist_boundaryAct_le hcat hiso o g ξ t)

lemma boundaryAct_one (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X) (ξ : GeodesicRay o) :
    boundaryAct hcat hiso o (1 : G) ξ = ξ :=
  (boundaryAct_unique hcat hiso o 1 ξ ξ ⟨0, fun t => by simp [dist_self]⟩).symm

lemma boundaryAct_mul (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X) (g h : G) (ξ : GeodesicRay o) :
    boundaryAct hcat hiso o (g * h) ξ =
      boundaryAct hcat hiso o g (boundaryAct hcat hiso o h ξ) := by
  refine (boundaryAct_unique hcat hiso o (g * h) ξ
    (boundaryAct hcat hiso o g (boundaryAct hcat hiso o h ξ))
    ⟨dist o (g • o) + dist o (h • o), fun t => ?_⟩).symm
  have h1 := dist_boundaryAct_le hcat hiso o g (boundaryAct hcat hiso o h ξ) t
  have h2 := dist_boundaryAct_le hcat hiso o h ξ t
  have h3 : dist (g • boundaryAct hcat hiso o h ξ t) ((g * h) • ξ t) ≤ dist o (h • o) := by
    rw [mul_smul, (hiso g).dist_eq]; exact h2
  exact (dist_triangle _ _ _).trans (add_le_add h1 h3)

noncomputable def boundaryEquiv (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X) (g : G) :
    GeodesicRay o ≃ GeodesicRay o where
  toFun := boundaryAct hcat hiso o g
  invFun := boundaryAct hcat hiso o g⁻¹
  left_inv ξ := by rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one]
  right_inv ξ := by rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one]

lemma titsAngle_boundaryAct (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X)
    (g : G) (ξ η : GeodesicRay o) :
    titsAngle (boundaryAct hcat hiso o g ξ) (boundaryAct hcat hiso o g η) = titsAngle ξ η := by
  have hle : ∀ (g : G) (ξ η : GeodesicRay o),
      (⨆ t : Set.Ioi (0 : ℝ),
        dist (boundaryAct hcat hiso o g ξ ⟨t.1, t.2.le⟩)
             (boundaryAct hcat hiso o g η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤
      (⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    intro g ξ η
    let S := ⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)
    refine ciSup_le fun t => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let C := dist o (g • o)
    obtain ⟨M, hM⟩ := exists_nat_gt (max t.1 (C / ε))
    have htpos : 0 < t.1 := t.2
    have hMpos : (0 : ℝ) < (M : ℝ) :=
      lt_of_lt_of_le htpos (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM))
    have htM : t.1 ≤ (M : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM)
    have hmono := titsAngle_ratio_mono hcat (boundaryAct hcat hiso o g ξ)
      (boundaryAct hcat hiso o g η) (s := t) (t := ⟨(M : ℝ), hMpos⟩) htM
    let M' : NNReal := ⟨(M : ℝ), hMpos.le⟩
    have htri : dist (boundaryAct hcat hiso o g ξ M') (boundaryAct hcat hiso o g η M') ≤
        dist (ξ M') (η M') + 2 * C := by
      have h1 := dist_boundaryAct_le hcat hiso o g ξ M'
      have h2 := dist_boundaryAct_le hcat hiso o g η M'
      have h3 : dist (g • ξ M') (g • η M') = dist (ξ M') (η M') := (hiso g).dist_eq _ _
      have h4 := dist_triangle4 (boundaryAct hcat hiso o g ξ M') (g • ξ M') (g • η M')
        (boundaryAct hcat hiso o g η M')
      rw [dist_comm (g • η M')] at h4
      linarith
    have hdiv : (dist (ξ M') (η M') + 2 * C) / (2 * (M : ℝ)) ≤ S + ε := by
      have hleS : dist (ξ M') (η M') / (2 * (M : ℝ)) ≤ S :=
        le_ciSup (titsAngle_ratio_bddAbove ξ η) ⟨(M : ℝ), hMpos⟩
      have hCε : C / (M : ℝ) ≤ ε := by
        have h1 : C / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
        rw [div_le_iff₀ hMpos]
        exact ((div_lt_iff₀ hε).mp h1).le.trans (by rw [mul_comm])
      have hsplit : (dist (ξ M') (η M') + 2 * C) / (2 * (M : ℝ)) =
          dist (ξ M') (η M') / (2 * (M : ℝ)) + C / (M : ℝ) := by
        field_simp [hMpos.ne']
      linarith
    exact hmono.trans ((div_le_div_of_nonneg_right htri (by linarith)).trans hdiv)
  have heq : (⨆ t : Set.Ioi (0 : ℝ),
        dist (boundaryAct hcat hiso o g ξ ⟨t.1, t.2.le⟩)
             (boundaryAct hcat hiso o g η ⟨t.1, t.2.le⟩) / (2 * t.1)) =
      (⨆ t : Set.Ioi (0 : ℝ), dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    apply le_antisymm (hle g ξ η)
    have hback := hle g⁻¹ (boundaryAct hcat hiso o g ξ) (boundaryAct hcat hiso o g η)
    rwa [← boundaryAct_mul, ← boundaryAct_mul, inv_mul_cancel, boundaryAct_one,
      boundaryAct_one] at hback
  unfold titsAngle
  rw [heq]

lemma continuous_boundaryAct (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X) (g : G) :
    Continuous (boundaryAct hcat hiso o g) := by
  have : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  have : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have : T2Space (GeodesicRay o) := ray_t2Space o
  rw [continuous_iff_seqContinuous]
  intro u ξ hu
  -- Show `boundaryAct g (u n) → boundaryAct g ξ` by compactness: any subsequence avoiding a
  -- neighborhood has a further convergent subsequence, whose limit must equal `boundaryAct g ξ`.
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hU_open, hU_mem, hfreq⟩
  have hfreq' : ∃ᶠ n in atTop, boundaryAct hcat hiso o g (u n) ∉ U := by
    simpa [Filter.Frequently, Filter.Eventually] using hfreq
  obtain ⟨φ, hφ_mono, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨η, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => boundaryAct hcat hiso o g (u (φ n))) (fun _ => Set.mem_univ _)
  have hη_eq : η = boundaryAct hcat hiso o g ξ := by
    refine boundaryAct_unique hcat hiso o g ξ η ⟨dist o (g • o), fun t => ?_⟩
    have h1 := (ray_tendsto_iff_pointwise.mp hψ_lim) t
    have h2 := ((hiso g).continuous.continuousAt.tendsto).comp
      ((ray_tendsto_iff_pointwise.mp (hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop)) t)
    exact le_of_tendsto (h1.dist h2)
      (Eventually.of_forall fun n => dist_boundaryAct_le hcat hiso o g (u (φ (ψ n))) t)
  rw [hη_eq] at hψ_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ_lim.eventually (hU_open.mem_nhds hU_mem))
  exact hφ_not (ψ N) (hN N le_rfl)

lemma fixesBoundaryPoint_iff (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X) :
    FixesBoundaryPoint G o ↔ ∃ ξ : GeodesicRay o, ∀ g : G, boundaryAct hcat hiso o g ξ = ξ := by
  constructor
  · rintro ⟨ξ, hξ⟩
    exact ⟨ξ, fun g => (boundaryAct_unique hcat hiso o g ξ ξ (hξ g)).symm⟩
  · rintro ⟨ξ, hξ⟩
    exact ⟨ξ, fun g => ⟨dist o (g • o), fun t => by
      simpa [hξ g] using dist_boundaryAct_le hcat hiso o g ξ t⟩⟩

lemma tendstoRay_smul_right (hcat : IsCAT0 X)
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) {o : X}
    {g : ℕ → G} {ξ : GeodesicRay o}
    (hg : TendstoRay o (fun n => g n • o) ξ) (k : G) :
    TendstoRay o (fun n => (g n * k) • o) ξ := by
  rw [tendstoRay_iff_rayProj hcat] at hg ⊢
  let C := dist o (k • o)
  have hdiff : ∀ n, dist (g n • o) ((g n * k) • o) = C := fun n => by
    rw [mul_smul, (hiso (g n)).dist_eq]
  have hinf : Tendsto (fun n => dist o ((g n * k) • o)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hg.1 (B + C)
    refine ⟨N, fun n hn => ?_⟩
    have htri := dist_triangle o ((g n * k) • o) (g n • o)
    rw [dist_comm ((g n * k) • o), hdiff n] at htri
    linarith [hN n hn]
  refine ⟨hinf, fun r => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_r := Metric.tendsto_nhds.mp (hg.2 r) (ε / 2) (by linarith)
  have hbig := (tendsto_atTop.mp hg.1) (max ((r : ℝ) + 1) (4 * (r : ℝ) * C / ε + 1))
  have hbig2 := (tendsto_atTop.mp hinf) ((r : ℝ) + 1)
  filter_upwards [hlim_r, hbig, hbig2] with n hn_r hn_d1 hn_d2
  let d₁ := dist o (g n • o)
  let d₂ := dist o ((g n * k) • o)
  have hd1_pos : 0 < d₁ := lt_of_lt_of_le (by linarith [r.coe_nonneg]) (le_trans (le_max_left _ _) hn_d1)
  have hd2_pos : 0 < d₂ := lt_of_lt_of_le (by linarith [r.coe_nonneg]) hn_d2
  have hr1 : (r : ℝ) ≤ d₁ := le_trans (by linarith) (le_trans (le_max_left _ _) hn_d1)
  have hr2 : (r : ℝ) ≤ d₂ := by linarith
  have hmin1 : min 1 ((r : ℝ) / d₁) = (r : ℝ) / d₁ := min_eq_right ((div_le_one hd1_pos).mpr hr1)
  have hmin2 : min 1 ((r : ℝ) / d₂) = (r : ℝ) / d₂ := min_eq_right ((div_le_one hd2_pos).mpr hr2)
  have h1 : dist (geoSeg hcat o (g n • o) ((r : ℝ) / d₁))
      (geoSeg hcat o ((g n * k) • o) ((r : ℝ) / d₁)) ≤ ((r : ℝ) / d₁) * C := by
    have hle := cat0_dist_le_mul hcat (geoSeg_spec hcat o (g n • o))
      (geoSeg_spec hcat o ((g n * k) • o))
      ⟨div_nonneg r.coe_nonneg hd1_pos.le, (div_le_one hd1_pos).mpr hr1⟩
    rwa [hdiff n] at hle
  have h2 : dist (geoSeg hcat o ((g n * k) • o) ((r : ℝ) / d₁))
      (geoSeg hcat o ((g n * k) • o) ((r : ℝ) / d₂)) ≤ ((r : ℝ) / d₁) * C := by
    rw [(geoSeg_spec hcat o ((g n * k) • o)).2.2 _
      ⟨div_nonneg r.coe_nonneg hd1_pos.le, (div_le_one hd1_pos).mpr hr1⟩ _
      ⟨div_nonneg r.coe_nonneg hd2_pos.le, (div_le_one hd2_pos).mpr hr2⟩]
    have hd12 : |d₂ - d₁| ≤ C := by
      have ha : d₂ - d₁ ≤ C := by
        have := dist_triangle o (g n • o) ((g n * k) • o)
        rw [hdiff n] at this; linarith
      have hb : d₁ - d₂ ≤ C := by
        have := dist_triangle o ((g n * k) • o) (g n • o)
        rw [dist_comm ((g n * k) • o), hdiff n] at this; linarith
      exact abs_sub_le_iff.mpr ⟨ha, hb⟩
    have halg : |(r : ℝ) / d₁ - (r : ℝ) / d₂| * d₂ = ((r : ℝ) / d₁) * |d₂ - d₁| := by
      have heq : (r : ℝ) / d₁ - (r : ℝ) / d₂ = ((r : ℝ) / d₁) * (d₂ - d₁) / d₂ := by
        field_simp [hd1_pos.ne', hd2_pos.ne']
      rw [heq, abs_div, abs_mul, abs_of_nonneg (div_nonneg r.coe_nonneg hd1_pos.le),
        abs_of_pos hd2_pos, div_mul_cancel₀ _ hd2_pos.ne']
    rw [halg]
    exact mul_le_mul_of_nonneg_left hd12 (div_nonneg r.coe_nonneg hd1_pos.le)
  have hbound : 2 * (((r : ℝ) / d₁) * C) < ε / 2 := by
    have hgt : 4 * (r : ℝ) * C / ε < d₁ :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hn_d1)
    have h4 : 4 * (r : ℝ) * C < ε * d₁ := by
      have := (div_lt_iff₀ hε).mp hgt; linarith
    have hmul : 2 * (((r : ℝ) / d₁) * C) * d₁ < (ε / 2) * d₁ := by
      have : 2 * (((r : ℝ) / d₁) * C) * d₁ = 2 * (r : ℝ) * C := by field_simp [hd1_pos.ne']
      rw [this]; linarith
    exact lt_of_mul_lt_mul_right hmul hd1_pos.le
  have hdist_proj : dist (rayProj hcat o ((g n * k) • o) r) (rayProj hcat o (g n • o) r) < ε / 2 := by
    rw [rayProj, rayProj, hmin1, hmin2, dist_comm]
    exact (dist_triangle _ _ _).trans_lt ((add_le_add h1 h2).trans_lt (by linarith))
  calc dist (rayProj hcat o ((g n * k) • o) r) (ξ r)
      ≤ dist (rayProj hcat o ((g n * k) • o) r) (rayProj hcat o (g n • o) r) +
          dist (rayProj hcat o (g n • o) r) (ξ r) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist_proj hn_r
    _ = ε := add_halves ε

lemma tendstoRay_smul_left (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) {o : X}
    {g : ℕ → G} {ξ : GeodesicRay o}
    (hg : TendstoRay o (fun n => g n • o) ξ) (h : G) :
    TendstoRay o (fun n => (h * g n) • o) (boundaryAct hcat hiso o h ξ) := by
  rw [tendstoRay_iff_rayProj hcat] at hg ⊢
  let C := dist o (h • o)
  have hinf : Tendsto (fun n => dist o ((h * g n) • o)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hg.1 (B + C)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (h • o) ((h * g n) • o) = dist o (g n • o) := by
      rw [mul_smul, (hiso h).dist_eq]
    have htri := dist_triangle (h • o) o ((h * g n) • o)
    rw [dist_comm (h • o) o, h1] at htri
    linarith [hN n hn]
  refine ⟨hinf, fun r => ?_⟩
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (rayProj hcat o ((h * g n) • o) r)
      (boundaryAct hcat hiso o h ξ r) := by
    simpa [not_eventually] using hfreq
  obtain ⟨φ, hφ_mono, hφ_far⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨ψ, η, hψ_mono, hη⟩ := exists_tendstoRay_subseq hcat
    (hinf.comp hφ_mono.tendsto_atTop)
  have hη_eq : η = boundaryAct hcat hiso o h ξ := by
    refine boundaryAct_unique hcat hiso o h ξ η ⟨C, fun t => ?_⟩
    let idx := fun n => φ (ψ n)
    have hidx : Tendsto idx atTop atTop := hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    have hlim1 : Tendsto (fun n => rayProj hcat o ((h * g (idx n)) • o) t) atTop (nhds (η t)) :=
      ((tendstoRay_iff_rayProj hcat).mp hη).2 t
    have hlim2 : Tendsto (fun n => h • rayProj hcat o (g (idx n) • o) t) atTop (nhds (h • ξ t)) :=
      ((hiso h).continuous.continuousAt.tendsto).comp ((hg.2 t).comp hidx)
    have hrhs : Tendsto (fun n => C + ((t : ℝ) / dist o (g (idx n) • o)) * C) atTop (nhds C) := by
      have h0 : Tendsto (fun n => ((t : ℝ) / dist o (g (idx n) • o)) * C) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.div_atTop (hg.1.comp hidx)).mul tendsto_const_nhds
      simpa using tendsto_const_nhds.add h0
    refine le_of_tendsto_of_tendsto (hlim1.dist hlim2) hrhs ?_
    filter_upwards [(hg.1.comp hidx).eventually (eventually_ge_atTop ((t : ℝ) + 1)),
      (hinf.comp hidx).eventually (eventually_ge_atTop ((t : ℝ) + 1))] with n hd1 hd2
    let d₁ := dist o (g (idx n) • o)
    let d₂ := dist o ((h * g (idx n)) • o)
    have hd1' : (t : ℝ) + 1 ≤ d₁ := hd1
    have hd2' : (t : ℝ) + 1 ≤ d₂ := hd2
    have hd1_pos : 0 < d₁ := lt_of_lt_of_le (by linarith [t.coe_nonneg]) hd1'
    have hd2_pos : 0 < d₂ := lt_of_lt_of_le (by linarith [t.coe_nonneg]) hd2'
    have ht1 : (t : ℝ) ≤ d₁ := by linarith
    have ht2 : (t : ℝ) ≤ d₂ := by linarith
    have hmin1 : min 1 ((t : ℝ) / d₁) = (t : ℝ) / d₁ := min_eq_right ((div_le_one hd1_pos).mpr ht1)
    have hmin2 : min 1 ((t : ℝ) / d₂) = (t : ℝ) / d₂ := min_eq_right ((div_le_one hd2_pos).mpr ht2)
    have hseg_h := seg_comp_isometry (hiso h) (geoSeg_spec hcat o (g (idx n) • o))
    rw [← mul_smul] at hseg_h
    have hu : (t : ℝ) / d₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.coe_nonneg hd1_pos.le, (div_le_one hd1_pos).mpr ht1⟩
    have hconv := cat0_dist_convex hcat (geoSeg_spec hcat o ((h * g (idx n)) • o)) hseg_h hu
    rw [dist_self, mul_zero, add_zero] at hconv
    have hconv' : dist (geoSeg hcat o ((h * g (idx n)) • o) ((t : ℝ) / d₁))
        (h • rayProj hcat o (g (idx n) • o) t) ≤ C := by
      rw [rayProj, hmin1]
      exact hconv.trans (by nlinarith [hu.1, dist_nonneg (x := o) (y := h • o)])
    have hdiff_d : |d₂ - d₁| ≤ C := by
      have heq : dist (h • o) ((h * g (idx n)) • o) = d₁ := by
        rw [mul_smul, (hiso h).dist_eq]
      have ha : d₂ - d₁ ≤ C := by
        have := dist_triangle o (h • o) ((h * g (idx n)) • o)
        rw [heq] at this; linarith
      have hb : d₁ - d₂ ≤ C := by
        have := dist_triangle (h • o) o ((h * g (idx n)) • o)
        rw [dist_comm (h • o) o, heq] at this; linarith
      exact abs_sub_le_iff.mpr ⟨ha, hb⟩
    have hseg_diff : dist (rayProj hcat o ((h * g (idx n)) • o) t)
        (geoSeg hcat o ((h * g (idx n)) • o) ((t : ℝ) / d₁)) ≤ ((t : ℝ) / d₁) * C := by
      rw [rayProj, hmin2, (geoSeg_spec hcat o ((h * g (idx n)) • o)).2.2 _
        ⟨div_nonneg t.coe_nonneg hd2_pos.le, (div_le_one hd2_pos).mpr ht2⟩ _ hu]
      have halg : |(t : ℝ) / d₂ - (t : ℝ) / d₁| * d₂ = ((t : ℝ) / d₁) * |d₂ - d₁| := by
        have heq : (t : ℝ) / d₂ - (t : ℝ) / d₁ = -(((t : ℝ) / d₁) * (d₂ - d₁) / d₂) := by
          field_simp [hd1_pos.ne', hd2_pos.ne']; ring
        rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg (div_nonneg t.coe_nonneg hd1_pos.le),
          abs_of_pos hd2_pos, div_mul_cancel₀ _ hd2_pos.ne']
      rw [halg]
      exact mul_le_mul_of_nonneg_left hdiff_d (div_nonneg t.coe_nonneg hd1_pos.le)
    calc dist (rayProj hcat o ((h * g (idx n)) • o) t) (h • rayProj hcat o (g (idx n) • o) t)
        ≤ dist (rayProj hcat o ((h * g (idx n)) • o) t)
            (geoSeg hcat o ((h * g (idx n)) • o) ((t : ℝ) / d₁)) +
          dist (geoSeg hcat o ((h * g (idx n)) • o) ((t : ℝ) / d₁))
            (h • rayProj hcat o (g (idx n) • o) t) := dist_triangle _ _ _
      _ ≤ ((t : ℝ) / d₁) * C + C := add_le_add hseg_diff hconv'
      _ = C + ((t : ℝ) / d₁) * C := add_comm _ _
  have h2 : Tendsto (fun n => rayProj hcat o ((h * g (φ (ψ n))) • o) r)
      atTop (nhds (boundaryAct hcat hiso o h ξ r)) := by
    rw [← hη_eq]; exact ((tendstoRay_iff_rayProj hcat).mp hη).2 r
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h2 ε hε)
  linarith [hφ_far (ψ N), hN N le_rfl]

/-- **Lemma 3.2 (Contraction / $\pi$-convergence without proper discontinuity or discreteness):**
Let `(g_n)` be isometries of a proper CAT(0) space `X` with `g_n • o → ξ` and `g_n⁻¹ • o → η`.
If `p_n → p₀` in `∂X` and `∠_T(p₀, η) = π`, then `g_n • p_n → ξ`. -/
theorem lemma_3_2_contraction (hcat : IsCAT0 X) [ProperSpace X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) {o : X}
    {g : ℕ → G} {ξ η : GeodesicRay o}
    (hg : TendstoRay o (fun n => g n • o) ξ)
    (hginv : TendstoRay o (fun n => (g n)⁻¹ • o) η)
    {p : ℕ → GeodesicRay o} {p₀ : GeodesicRay o}
    (hp : Tendsto p atTop (nhds p₀)) (hang : titsAngle p₀ η = Real.pi) :
    Tendsto (fun n => boundaryAct hcat hiso o (g n) (p n)) atTop (nhds ξ) := by
  rw [ray_tendsto_iff_pointwise]
  intro R
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ R from R.coe_nonneg) with hR0 | hRpos
  · have hR' : R = 0 := by ext; exact hR0.symm
    subst hR'
    exact Eventually.of_forall fun n => by
      simp [(boundaryAct hcat hiso o (g n) (p n)).map_zero', ξ.map_zero', dist_self, hε]
  let δ : ℝ := min (1 / 4) ((ε / 2) ^ 2 / (16 * (R : ℝ) ^ 2))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδlt : 8 * δ * (R : ℝ) ^ 2 < (ε / 2) ^ 2 := by
    have hle : δ ≤ (ε / 2) ^ 2 / (16 * (R : ℝ) ^ 2) := min_le_right _ _
    have hmul : 8 * δ * (R : ℝ) ^ 2 ≤ 8 * ((ε / 2) ^ 2 / (16 * (R : ℝ) ^ 2)) * (R : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (R : ℝ)]
    have hsimp : 8 * ((ε / 2) ^ 2 / (16 * (R : ℝ) ^ 2)) * (R : ℝ) ^ 2 = (ε / 2) ^ 2 / 2 := by
      field_simp [hRpos.ne']; ring
    linarith [sq_pos_of_pos (half_pos hε)]
  have hδhalf : δ ≤ 1 / 4 := min_le_left _ _
  have hsup1 : (⨆ s : Set.Ioi (0 : ℝ),
      dist (p₀ ⟨s.1, s.2.le⟩) (η ⟨s.1, s.2.le⟩) / (2 * s.1)) = 1 :=
    (titsAngle_eq_pi_iff p₀ η).mp hang
  have hex_s : ∃ s : Set.Ioi (0 : ℝ),
      1 - δ / 2 < dist (p₀ ⟨s.1, s.2.le⟩) (η ⟨s.1, s.2.le⟩) / (2 * s.1) := by
    by_contra hall
    push Not at hall
    have hle : (⨆ s : Set.Ioi (0 : ℝ),
        dist (p₀ ⟨s.1, s.2.le⟩) (η ⟨s.1, s.2.le⟩) / (2 * s.1)) ≤ 1 - δ / 2 := ciSup_le hall
    linarith
  obtain ⟨s, hs⟩ := hex_s
  have hspos : 0 < s.1 := s.2
  let s' : NNReal := ⟨s.1, hspos.le⟩
  have hs_dist : (2 - δ) * s.1 < dist (p₀ s') (η s') := by
    have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * s.1 by linarith)).mp hs
    linarith
  rw [tendstoRay_iff_rayProj hcat] at hg hginv
  have hdist_conv : Tendsto (fun n => dist (rayProj hcat o ((g n)⁻¹ • o) s') (p n s'))
      atTop (nhds (dist (η s') (p₀ s'))) :=
    (hginv.2 s').dist ((ray_tendsto_iff_pointwise.mp hp) s')
  have hev_dist : ∀ᶠ n in atTop, (2 - 2 * δ) * s.1 < dist (rayProj hcat o ((g n)⁻¹ • o) s') (p n s') :=
    hdist_conv.eventually (lt_mem_nhds (by rw [dist_comm]; nlinarith))
  have hev_a : ∀ᶠ n in atTop, max (s.1 + 1) ((R : ℝ) + 1) ≤ dist o ((g n)⁻¹ • o) :=
    hginv.1.eventually (eventually_ge_atTop _)
  have hev_ξ : ∀ᶠ n in atTop, dist (rayProj hcat o (g n • o) R) (ξ R) < ε / 2 :=
    Metric.tendsto_nhds.mp (hg.2 R) (ε / 2) (half_pos hε)
  filter_upwards [hev_dist, hev_a, hev_ξ] with n hn_dist hn_a hn_ξ
  let x := (g n)⁻¹ • o
  let a := dist o x
  have ha_eq : dist o (g n • o) = a := by
    have h1 := (hiso (g n)).dist_eq ((g n)⁻¹ • o) o
    rw [smul_inv_smul, dist_comm ((g n)⁻¹ • o) o] at h1
    exact h1
  have ha_s : s.1 ≤ a := by linarith [le_max_left (s.1 + 1) ((R : ℝ) + 1)]
  have ha_R : (R : ℝ) ≤ a := by linarith [le_max_right (s.1 + 1) ((R : ℝ) + 1)]
  have ha_pos : 0 < a := lt_of_lt_of_le hRpos ha_R
  have hsq_bound : dist (rayProj hcat o (g n • o) R) (boundaryAct hcat hiso o (g n) (p n) R) ^ 2 ≤
      8 * δ * (R : ℝ) ^ 2 := by
    let b : ℕ → ℝ := fun r => dist x (p n r)
    have hbr_bounds : ∀ r : ℕ, (r : ℝ) - a ≤ b r ∧ b r ≤ (r : ℝ) + a := fun r => by
      have hpr : dist o (p n r) = (r : ℝ) := by simpa using ray_dist_zero (p n) r
      have h1 : b r ≤ (r : ℝ) + a := by
        have := dist_triangle x o (p n r)
        rw [dist_comm x o, hpr] at this; linarith
      have h2 : (r : ℝ) - a ≤ b r := by
        have := dist_triangle o x (p n r)
        rw [hpr] at this; linarith
      exact ⟨h2, h1⟩
    have hdiv_one : Tendsto (fun r : ℕ => (r : ℝ) / b r) atTop (nhds 1) := by
      have hinv : Tendsto (fun r : ℕ => b r / (r : ℝ)) atTop (nhds 1) := by
        have hlo : Tendsto (fun r : ℕ => (1 : ℝ) - a / (r : ℝ)) atTop (nhds 1) := by
          have := (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := a)).div_atTop tendsto_natCast_atTop_atTop)
          simpa using this
        have hhi : Tendsto (fun r : ℕ => (1 : ℝ) + a / (r : ℝ)) atTop (nhds 1) := by
          have := (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := a)).div_atTop tendsto_natCast_atTop_atTop)
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with r hr
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          have h1 : (1 : ℝ) - a / (r : ℝ) = ((r : ℝ) - a) / (r : ℝ) := by field_simp [hrpos.ne']
          rw [h1]
          exact div_le_div_of_nonneg_right (hbr_bounds r).1 hrpos.le
        · filter_upwards [eventually_ge_atTop 1] with r hr
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          have h1 : (1 : ℝ) + a / (r : ℝ) = ((r : ℝ) + a) / (r : ℝ) := by field_simp [hrpos.ne']
          rw [h1]
          exact div_le_div_of_nonneg_right (hbr_bounds r).2 hrpos.le
      have hrec := hinv.inv₀ one_ne_zero
      simpa [inv_div] using hrec
    have hproj_lim : Tendsto (fun r : ℕ => rayProj hcat o (g n • p n r) R)
        atTop (nhds (boundaryAct hcat hiso o (g n) (p n) R)) := by
      rw [Metric.tendsto_nhds]
      intro τ hτ
      obtain ⟨M, hM⟩ := exists_nat_gt (max ((R : ℝ) + 2 * a + 1) (2 * (R : ℝ) * a / τ + 1))
      filter_upwards [eventually_ge_atTop M] with r hr
      have hrM : (M : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have hrpos : (0 : ℝ) < (r : ℝ) :=
        lt_of_lt_of_le (by linarith [hRpos, ha_pos]) ((le_trans (le_max_left _ _) hM.le).trans hrM)
      have hbr_eq : dist o (g n • p n r) = b r := by
        have h1 := (hiso (g n)).dist_eq x (p n r)
        rw [smul_inv_smul] at h1
        exact h1
      have hbr_ge : (R : ℝ) + a ≤ b r := by
        have := (hbr_bounds r).1
        linarith [le_trans (le_max_left _ _) hM.le]
      have hbr_pos : 0 < b r := by linarith [hRpos, ha_pos]
      have hR_le_r : (R : ℝ) ≤ (r : ℝ) := by linarith [le_trans (le_max_left _ _) hM.le, ha_pos]
      have hR_le_br : (R : ℝ) ≤ b r := by linarith [ha_pos]
      have hmin_br : min 1 ((R : ℝ) / dist o (g n • p n r)) = (R : ℝ) / b r := by
        rw [hbr_eq]; exact min_eq_right ((div_le_one hbr_pos).mpr hR_le_br)
      have h1 : dist (geoSeg hcat o (g n • p n r) ((R : ℝ) / r))
          (boundaryAct hcat hiso o (g n) (p n) R) ≤ ((R : ℝ) / r) * a := by
        have hle := cat0_dist_le_mul hcat (geoSeg_spec hcat o (g n • p n r))
          (seg_of_ray (boundaryAct hcat hiso o (g n) (p n)) (r : NNReal))
          ⟨div_nonneg hRpos.le hrpos.le, (div_le_one hrpos).mpr hR_le_r⟩
        have hsub : Real.toNNReal ((R : ℝ) / (r : ℝ) * ((r : NNReal) : ℝ)) = R := by
          simp [div_mul_cancel₀ _ hrpos.ne']
        rw [hsub, dist_comm (g n • p n r)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left
          ((dist_boundaryAct_le hcat hiso o (g n) (p n) r).trans_eq ha_eq)
          (div_nonneg hRpos.le hrpos.le))
      have h2 : dist (rayProj hcat o (g n • p n r) R)
          (geoSeg hcat o (g n • p n r) ((R : ℝ) / r)) ≤ ((R : ℝ) / r) * a := by
        rw [rayProj, hmin_br, (geoSeg_spec hcat o (g n • p n r)).2.2 _
          ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hR_le_br⟩ _
          ⟨div_nonneg hRpos.le hrpos.le, (div_le_one hrpos).mpr hR_le_r⟩, hbr_eq]
        have hdiff_br : |(r : ℝ) - b r| ≤ a :=
          abs_sub_le_iff.mpr ⟨by linarith [(hbr_bounds r).1], by linarith [(hbr_bounds r).2]⟩
        have halg : |(R : ℝ) / b r - (R : ℝ) / r| * b r = ((R : ℝ) / r) * |(r : ℝ) - b r| := by
          have heq : (R : ℝ) / b r - (R : ℝ) / r = ((R : ℝ) / r) * ((r : ℝ) - b r) / b r := by
            field_simp [hbr_pos.ne', hrpos.ne']
          rw [heq, abs_div, abs_mul, abs_of_nonneg (div_nonneg hRpos.le hrpos.le),
            abs_of_pos hbr_pos, div_mul_cancel₀ _ hbr_pos.ne']
        rw [halg]
        exact mul_le_mul_of_nonneg_left hdiff_br (div_nonneg hRpos.le hrpos.le)
      have hlt : 2 * (((R : ℝ) / r) * a) < τ := by
        have hgt : 2 * (R : ℝ) * a / τ < (r : ℝ) :=
          lt_of_lt_of_le (by linarith [le_max_right ((R : ℝ) + 2 * a + 1) (2 * (R : ℝ) * a / τ + 1)])
            (hM.le.trans hrM)
        have hmul := (div_lt_iff₀ hτ).mp hgt
        have hEq : 2 * (((R : ℝ) / r) * a) * (r : ℝ) = 2 * (R : ℝ) * a := by field_simp [hrpos.ne']
        exact lt_of_mul_lt_mul_right (by rw [hEq]; linarith) hrpos.le
      exact (dist_triangle _ _ _).trans_lt ((add_le_add h2 h1).trans_lt (by linarith))
    have hlhs_lim : Tendsto (fun r : ℕ =>
        dist (rayProj hcat o (g n • o) R) (rayProj hcat o (g n • p n r) R) ^ 2)
        atTop (nhds (dist (rayProj hcat o (g n • o) R) (boundaryAct hcat hiso o (g n) (p n) R) ^ 2)) :=
      ((tendsto_const_nhds.dist hproj_lim).pow 2)
    have hrhs_lim : Tendsto (fun r : ℕ => 8 * δ * (R : ℝ) ^ 2 * ((r : ℝ) / b r))
        atTop (nhds (8 * δ * (R : ℝ) ^ 2)) := by
      simpa using tendsto_const_nhds.mul hdiv_one
    refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max (s.1 + 1) (2 * a + (R : ℝ) + 1))
    filter_upwards [eventually_ge_atTop M] with r hr
    have hrM : (M : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    have hr_s : s.1 ≤ (r : ℝ) := by linarith [le_max_left (s.1 + 1) (2 * a + (R : ℝ) + 1)]
    have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hspos hr_s
    have hbr_ge : (R : ℝ) ≤ b r := by
      have := (hbr_bounds r).1
      linarith [le_max_right (s.1 + 1) (2 * a + (R : ℝ) + 1), ha_pos]
    have hbr_pos : 0 < b r := lt_of_lt_of_le hRpos hbr_ge
    -- 1st CAT(0) comparison at `o` for triangle `(o, x, p n r)`.
    have hcat1 := hcat.2 o x (p n r) (geoSeg hcat o x)
      (fun t => (p n) (Real.toNNReal (t * ((r : NNReal) : ℝ))))
      (geoSeg_spec hcat o x) (seg_of_ray (p n) (r : NNReal))
      (s.1 / a) ⟨div_nonneg hspos.le ha_pos.le, (div_le_one ha_pos).mpr ha_s⟩
      (s.1 / r) ⟨div_nonneg hspos.le hr_pos.le, (div_le_one hr_pos).mpr hr_s⟩
    have hmin_s : min 1 (s.1 / a) = s.1 / a := min_eq_right ((div_le_one ha_pos).mpr ha_s)
    have hsub_s : Real.toNNReal ((s.1 / (r : ℝ)) * ((r : NNReal) : ℝ)) = s' := by
      ext; simp [s', div_mul_cancel₀ _ hr_pos.ne', hspos.le]
      rfl
    have hpr_eq : dist o (p n r) = (r : ℝ) := by simpa using ray_dist_zero (p n) r
    rw [hsub_s, hpr_eq] at hcat1
    have hlhs1 : ((2 - 2 * δ) * s.1) ^ 2 ≤ dist (geoSeg hcat o x (s.1 / a)) (p n s') ^ 2 := by
      have h1 : (2 - 2 * δ) * s.1 ≤ dist (geoSeg hcat o x (s.1 / a)) (p n s') := by
        have h' := hn_dist.le
        change (2 - 2 * δ) * s.1 ≤ dist (geoSeg hcat o x (min 1 (s.1 / a))) (p n s') at h'
        rwa [hmin_s] at h'
      have hnn : 0 ≤ (2 - 2 * δ) * s.1 := by nlinarith [hspos, hδhalf]
      exact pow_le_pow_left₀ hnn h1 2
    have hcat1_alg : ((s.1 / a) ^ 2 - (s.1 / a) * (s.1 / r)) * a ^ 2 +
        ((s.1 / r) ^ 2 - (s.1 / a) * (s.1 / r)) * (r : ℝ) ^ 2 +
        (s.1 / a) * (s.1 / r) * (b r) ^ 2 =
        (s.1 ^ 2 / (a * r)) * ((b r) ^ 2 - (a - r) ^ 2) := by
      field_simp [ha_pos.ne', hr_pos.ne']; ring
    have hb_sq_gap : (a + (r : ℝ)) ^ 2 - (b r) ^ 2 ≤ 8 * δ * a * (r : ℝ) := by
      have h1 : ((2 - 2 * δ) * s.1) ^ 2 ≤ (s.1 ^ 2 / (a * r)) * ((b r) ^ 2 - (a - r) ^ 2) :=
        hlhs1.trans (hcat1.trans_eq hcat1_alg)
      have hmul : s.1 ^ 2 * ((2 - 2 * δ) ^ 2 * (a * (r : ℝ))) ≤
          s.1 ^ 2 * ((b r) ^ 2 - (a - (r : ℝ)) ^ 2) := by
        have hstep := mul_le_mul_of_nonneg_right h1 (mul_nonneg ha_pos.le hr_pos.le)
        have hl : ((2 - 2 * δ) * s.1) ^ 2 * (a * (r : ℝ)) =
            s.1 ^ 2 * ((2 - 2 * δ) ^ 2 * (a * (r : ℝ))) := by ring
        have hr_eq : (s.1 ^ 2 / (a * (r : ℝ))) * ((b r) ^ 2 - (a - (r : ℝ)) ^ 2) * (a * (r : ℝ)) =
            s.1 ^ 2 * ((b r) ^ 2 - (a - (r : ℝ)) ^ 2) := by field_simp [ha_pos.ne', hr_pos.ne']
        linarith
      have h2 : (2 - 2 * δ) ^ 2 * (a * (r : ℝ)) ≤ (b r) ^ 2 - (a - (r : ℝ)) ^ 2 :=
        le_of_mul_le_mul_left hmul (sq_pos_of_pos hspos)
      have h3 : 0 ≤ 4 * δ ^ 2 * (a * (r : ℝ)) := by positivity
      have hid : (a + (r : ℝ)) ^ 2 - (b r) ^ 2 - 8 * δ * a * (r : ℝ) =
          ((2 - 2 * δ) ^ 2 * (a * (r : ℝ)) - ((b r) ^ 2 - (a - (r : ℝ)) ^ 2)) -
          4 * δ ^ 2 * (a * (r : ℝ)) := by ring
      linarith
    -- 2nd CAT(0) comparison at `x` for triangle `(x, o, p n r)`.
    let α := fun t => geoSeg hcat o x (1 - t)
    have hα : IsGeodesicSegment x o α := seg_reverse (geoSeg_spec hcat o x)
    have hβ := geoSeg_spec hcat x (p n r)
    have hcat2 := hcat.2 x o (p n r) α (geoSeg hcat x (p n r)) hα hβ
      ((R : ℝ) / a) ⟨div_nonneg hRpos.le ha_pos.le, (div_le_one ha_pos).mpr ha_R⟩
      ((R : ℝ) / b r) ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hbr_ge⟩
    rw [dist_comm x o, hpr_eq] at hcat2
    have hcat2_alg : (((R : ℝ) / a) ^ 2 - ((R : ℝ) / a) * ((R : ℝ) / b r)) * a ^ 2 +
        (((R : ℝ) / b r) ^ 2 - ((R : ℝ) / a) * ((R : ℝ) / b r)) * (b r) ^ 2 +
        ((R : ℝ) / a) * ((R : ℝ) / b r) * (r : ℝ) ^ 2 =
        ((R : ℝ) ^ 2 / (a * b r)) * ((a + (r : ℝ)) ^ 2 - (b r) ^ 2 + 2 * a * (b r - a - (r : ℝ))) := by
      field_simp [ha_pos.ne', hbr_pos.ne']; ring
    have htri_neg : 2 * a * (b r - a - (r : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by linarith [(hbr_bounds r).2]))
    have hbound2 : dist (α ((R : ℝ) / a)) (geoSeg hcat x (p n r) ((R : ℝ) / b r)) ^ 2 ≤
        8 * δ * (R : ℝ) ^ 2 * ((r : ℝ) / b r) := by
      have hsum_le : (a + (r : ℝ)) ^ 2 - (b r) ^ 2 + 2 * a * (b r - a - (r : ℝ)) ≤
          8 * δ * a * (r : ℝ) := by linarith only [hb_sq_gap, htri_neg]
      have h1 : ((R : ℝ) ^ 2 / (a * b r)) *
          ((a + (r : ℝ)) ^ 2 - (b r) ^ 2 + 2 * a * (b r - a - (r : ℝ))) ≤
          ((R : ℝ) ^ 2 / (a * b r)) * (8 * δ * a * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have h2 : ((R : ℝ) ^ 2 / (a * b r)) * (8 * δ * a * (r : ℝ)) =
          8 * δ * (R : ℝ) ^ 2 * ((r : ℝ) / b r) := by
        field_simp [ha_pos.ne', hbr_pos.ne']
      exact (hcat2.trans_eq hcat2_alg).trans (h1.trans_eq h2)
    have hα_gn : g n • α ((R : ℝ) / a) = rayProj hcat o (g n • o) R := by
      have hseg_g : IsGeodesicSegment o (g n • o) (fun t => g n • α t) := by
        simpa [x, smul_inv_smul] using seg_comp_isometry (hiso (g n)) hα
      have hmin : min 1 ((R : ℝ) / dist o (g n • o)) = (R : ℝ) / a := by
        rw [ha_eq]; exact min_eq_right ((div_le_one ha_pos).mpr ha_R)
      rw [rayProj, hmin]
      exact seg_unique hcat hseg_g (geoSeg_spec hcat o (g n • o))
        ⟨div_nonneg hRpos.le ha_pos.le, (div_le_one ha_pos).mpr ha_R⟩
    have hβ_gn : g n • geoSeg hcat x (p n r) ((R : ℝ) / b r) = rayProj hcat o (g n • p n r) R := by
      have hseg_g : IsGeodesicSegment o (g n • p n r) (fun t => g n • geoSeg hcat x (p n r) t) := by
        simpa [x, smul_inv_smul] using seg_comp_isometry (hiso (g n)) hβ
      have hbr_eq : dist o (g n • p n r) = b r := by
        have h1 := (hiso (g n)).dist_eq x (p n r)
        rw [smul_inv_smul] at h1
        exact h1
      have hmin : min 1 ((R : ℝ) / dist o (g n • p n r)) = (R : ℝ) / b r := by
        rw [hbr_eq]; exact min_eq_right ((div_le_one hbr_pos).mpr hbr_ge)
      rw [rayProj, hmin]
      exact seg_unique hcat hseg_g (geoSeg_spec hcat o (g n • p n r))
        ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hbr_ge⟩
    rw [← hα_gn, ← hβ_gn, (hiso (g n)).dist_eq]
    exact hbound2
  have hdist_lt : dist (rayProj hcat o (g n • o) R) (boundaryAct hcat hiso o (g n) (p n) R) < ε / 2 := by
    have hsq : dist (rayProj hcat o (g n • o) R) (boundaryAct hcat hiso o (g n) (p n) R) ^ 2 <
        (ε / 2) ^ 2 := hsq_bound.trans_lt hδlt
    nlinarith [dist_nonneg (x := rayProj hcat o (g n • o) R) (y := boundaryAct hcat hiso o (g n) (p n) R),
      half_pos hε]
  calc dist (boundaryAct hcat hiso o (g n) (p n) R) (ξ R)
      ≤ dist (boundaryAct hcat hiso o (g n) (p n) R) (rayProj hcat o (g n • o) R) +
          dist (rayProj hcat o (g n • o) R) (ξ R) := dist_triangle _ _ _
    _ = dist (rayProj hcat o (g n • o) R) (boundaryAct hcat hiso o (g n) (p n) R) +
          dist (rayProj hcat o (g n • o) R) (ξ R) := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add hdist_lt hn_ξ
    _ = ε := add_halves ε

end BoundaryAction

end SubgroupsCAT0Tits.Boundary
