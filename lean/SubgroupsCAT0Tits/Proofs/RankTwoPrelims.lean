-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Proofs.CAT0Basics
public import SubgroupsCAT0Tits.Proofs.VisualBoundary
public import SubgroupsCAT0Tits.Proofs.Busemann
public import SubgroupsCAT0Tits.Proofs.MissingDist
public import SubgroupsCAT0Tits.Proofs.StabilizeReturn
public import SubgroupsCAT0Tits.Proofs.HigherRankHelpers

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Section 2.1 & 2.3: Preliminaries, Geodesics in the Limit Set, and Minimality for Flat Rank ≤ 2

Formalizes all results of Sections 2.1 and 2.3 of "Subgroups of CAT(0) groups and the Tits
alternative" (v1) using ONLY published classical inputs (`RankTwoPublishedInputs`):
1. `lemma_rt_full` (`lem:rt_full`) and `containsFreeSubgroup2_of_discrete_tits`;
2. `titsAngle_eq_pi_of_parallel_factor` and `lemma_rt_fixed` (`lem:rt_fixed`);
3. `lemma_rt_tripod` (`lem:rt_tripod`), `lemma_rt_tripod_concat`, and `tripod_midpoint_dist_tits`;
4. `lemma_rt_half_pi` (`lem:rt_half_pi`);
5. `lemma_rt_star` (`lem:rt_star`) and `lemma_rt_star_M`;
6. `proposition_rt_arcs` (`prop:rt_arcs`);
7. `titsDist_edge_min_formula` and `lemma_rt_two` (`lem:rt_two`);
8. `lemma_rt_constant` (`lem:rt_constant`);
9. `proposition_rt_minimal` (`prop:rt_minimal`).
-/

@[expose] public section

namespace SubgroupsCAT0Tits

open Filter Topology MeasureTheory ProbabilityTheory
open SubgroupsCAT0Tits.Boundary SubgroupsCAT0Tits.Building SubgroupsCAT0Tits.WalkBasics

/-! ### Section 0: CAT(1) Tits Boundary Utilities & Metric Space Wrapper -/

section TitsUtilities

/-- Basic metric & geodesic properties of `(∂X, d_T, ∠_T)` unpacked from `bh99_cat1_tits`. -/
lemma titsDist_eq_ofReal_titsAngle_of_lt_pi {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    {p q : GeodesicRay o} (hlt : titsAngle p q < Real.pi) :
    titsDist p q = ENNReal.ofReal (titsAngle p q) := by
  have hrel := (hinputs.bh99_cat1_tits o hcat).2.2.2.2.1 p q
  by_cases h : titsDist p q < ENNReal.ofReal Real.pi
  · exact hrel.1 h
  · push Not at h
    exact absurd (hrel.2 h) hlt.ne

lemma titsAngle_eq_zero_iff {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    (p q : GeodesicRay o) :
    titsAngle p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hlt : titsAngle p q < Real.pi := by rw [h0]; exact Real.pi_pos
    have hd : titsDist p q = 0 := by
      rw [titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hcat hlt, h0, ENNReal.ofReal_zero]
    exact ((hinputs.bh99_cat1_tits o hcat).2.2.2.1 p q).mp hd
  · rintro rfl
    exact titsAngle_self p

lemma titsAngle_triangle {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    (p q r : GeodesicRay o) :
    titsAngle p r ≤ titsAngle p q + titsAngle q r :=
  (hinputs.bh99_cat1_tits o hcat).2.2.2.2.2.1 p q r

lemma titsAngle_le_of_titsDist_le {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    {p q : GeodesicRay o} {r : ℝ} (hr : 0 ≤ r) (hd : titsDist p q ≤ ENNReal.ofReal r) :
    titsAngle p q ≤ r := by
  by_cases hlt : titsAngle p q < Real.pi
  · rw [titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hcat hlt] at hd
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp hd
  · push Not at hlt
    have hpi : titsAngle p q = Real.pi := le_antisymm (titsAngle_le_pi p q) hlt
    have hd_ge : ENNReal.ofReal Real.pi ≤ titsDist p q := by
      by_contra hlt_d
      push Not at hlt_d
      have heq := ((hinputs.bh99_cat1_tits o hcat).2.2.2.2.1 p q).1 hlt_d
      rw [heq, hpi] at hlt_d
      exact lt_irrefl _ hlt_d
    rw [hpi]
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp (hd_ge.trans hd)

lemma titsAngle_eq_of_titsDist_eq {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    {p q : GeodesicRay o} {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (hd : titsDist p q = ENNReal.ofReal r) :
    titsAngle p q = r := by
  by_cases hlt : r < Real.pi
  · have hdlt : titsDist p q < ENNReal.ofReal Real.pi := by
      rw [hd]; exact ENNReal.ofReal_lt_ofReal_iff Real.pi_pos |>.mpr hlt
    have h1 := ((hinputs.bh99_cat1_tits o hcat).2.2.2.2.1 p q).1 hdlt
    rw [hd] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff hr0 (titsAngle_nonneg p q)).mp h1).symm
  · have hr_eq : r = Real.pi := le_antisymm hrpi (not_lt.mp hlt)
    rw [hr_eq] at hd ⊢
    exact ((hinputs.bh99_cat1_tits o hcat).2.2.2.2.1 p q).2 hd.ge

lemma titsAngle_eq_of_isTitsGeodesic {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    {p q : GeodesicRay o} {L : ℝ} {γ : ℝ → GeodesicRay o}
    (hγ : IsTitsGeodesic p q L γ) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) L) (ht : t ∈ Set.Icc (0 : ℝ) L) (hle : |s - t| ≤ Real.pi) :
    titsAngle (γ s) (γ t) = |s - t| :=
  titsAngle_eq_of_titsDist_eq hinputs hcat (abs_nonneg _) hle (hγ.2.2.2 s hs t ht)

lemma titsAngle_le_of_isTitsGeodesic {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    {p q : GeodesicRay o} {L : ℝ} {γ : ℝ → GeodesicRay o}
    (hγ : IsTitsGeodesic p q L γ) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) L) (ht : t ∈ Set.Icc (0 : ℝ) L) :
    titsAngle (γ s) (γ t) ≤ |s - t| :=
  titsAngle_le_of_titsDist_le hinputs hcat (abs_nonneg _) (hγ.2.2.2 s hs t ht).le

/-- Convergence in `titsAngle` implies convergence in the cone topology on `GeodesicRay o`. -/
lemma tendsto_cone_of_tendsto_titsAngle {X : Type*} [MetricSpace X] {o : X}
    {u : ℕ → GeodesicRay o} {u₀ : GeodesicRay o}
    (h : Filter.Tendsto (fun n => titsAngle (u n) u₀) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds u₀) := by
  refine tendsto_geodesicRay_of_pointwise fun t => ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_rays_le_two_mul_sin_half_titsAngle (u n) u₀ t) ?_
  have hsin : Filter.Tendsto (fun n => Real.sin (titsAngle (u n) u₀ / 2)) Filter.atTop (nhds 0) := by
    have h1 := Real.continuous_sin.continuousAt.tendsto.comp (h.div_const 2)
    simpa [Function.comp_def] using h1
  simpa using hsin.const_mul (2 * (t : ℝ))

/-- Concatenation of two Tits geodesics `γ₁` (from `x` to `m`, length `L₁`) and `γ₂`
(from `m` to `z`, length `L₂`) when `titsDist x z = ENNReal.ofReal (L₁ + L₂)` (or
`titsAngle x z = L₁ + L₂` with `L₁ + L₂ ≤ π`) is a Tits geodesic from `x` to `z`. -/
lemma isTitsGeodesic_concat {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    {x m z : GeodesicRay o} {L₁ L₂ : ℝ} {γ₁ γ₂ : ℝ → GeodesicRay o}
    (hγ₁ : IsTitsGeodesic x m L₁ γ₁) (hγ₂ : IsTitsGeodesic m z L₂ γ₂)
    (hadd : ENNReal.ofReal (L₁ + L₂) ≤ titsDist x z) :
    IsTitsGeodesic x z (L₁ + L₂) (fun t => if t ≤ L₁ then γ₁ t else γ₂ (t - L₁)) := by
  have hcat1 := hinputs.bh99_cat1_tits o hcat
  have hsym := hcat1.2.1
  have htri := hcat1.2.2.1
  let δ : ℝ → GeodesicRay o := fun t => if t ≤ L₁ then γ₁ t else γ₂ (t - L₁)
  refine ⟨by linarith [hγ₁.1, hγ₂.1], by simp [hγ₁.1, hγ₁.2.1], ?_, fun s hs t ht => ?_⟩
  · dsimp only [δ]
    by_cases h0 : L₁ + L₂ ≤ L₁
    · have hL₂0 : L₂ = 0 := by linarith [hγ₂.1]
      have hmz : m = z := by rw [← hγ₂.2.1, ← hγ₂.2.2.1, hL₂0]
      simp [hL₂0, hγ₁.2.2.1, hmz]
    · simp [h0, hγ₂.2.2.1]
  · have hstep : ∀ u ∈ Set.Icc (0 : ℝ) (L₁ + L₂), ∀ v ∈ Set.Icc (0 : ℝ) (L₁ + L₂),
        u ≤ v → titsDist (δ u) (δ v) = ENNReal.ofReal (v - u) := by
      intro u hu v hv huv
      by_cases hu' : u ≤ L₁
      · by_cases hv' : v ≤ L₁
        · simp only [δ, hu', hv', ↓reduceIte]
          rw [hγ₁.2.2.2 u ⟨hu.1, hu'⟩ v ⟨hv.1, hv'⟩, abs_of_nonpos (by linarith)]
          congr 1; ring
        · simp only [δ, hu', hv', ↓reduceIte]
          have hv2 : v - L₁ ∈ Set.Icc (0 : ℝ) L₂ := ⟨by linarith, by linarith [hv.2]⟩
          have hdu_x : titsDist x (γ₁ u) = ENNReal.ofReal u := by
            rw [← hγ₁.2.1, hγ₁.2.2.2 0 ⟨le_rfl, hγ₁.1⟩ u ⟨hu.1, hu'⟩, zero_sub, abs_neg,
              abs_of_nonneg hu.1]
          have hdu_m : titsDist (γ₁ u) m = ENNReal.ofReal (L₁ - u) := by
            rw [← hγ₁.2.2.1, hγ₁.2.2.2 u ⟨hu.1, hu'⟩ L₁ ⟨hγ₁.1, le_rfl⟩, abs_of_nonpos (by linarith)]
            congr 1; ring
          have hdv_m : titsDist m (γ₂ (v - L₁)) = ENNReal.ofReal (v - L₁) := by
            rw [← hγ₂.2.1, hγ₂.2.2.2 0 ⟨le_rfl, hγ₂.1⟩ (v - L₁) hv2, zero_sub, abs_neg,
              abs_of_nonneg hv2.1]
          have hdv_z : titsDist (γ₂ (v - L₁)) z = ENNReal.ofReal (L₁ + L₂ - v) := by
            rw [← hγ₂.2.2.1, hγ₂.2.2.2 (v - L₁) hv2 L₂ ⟨hγ₂.1, le_rfl⟩,
              abs_of_nonpos (by linarith [hv.2])]
            congr 1; ring
          have hup : titsDist (γ₁ u) (γ₂ (v - L₁)) ≤ ENNReal.ofReal (v - u) := by
            calc titsDist (γ₁ u) (γ₂ (v - L₁))
                ≤ titsDist (γ₁ u) m + titsDist m (γ₂ (v - L₁)) := htri _ _ _
              _ = ENNReal.ofReal (L₁ - u) + ENNReal.ofReal (v - L₁) := by rw [hdu_m, hdv_m]
              _ = ENNReal.ofReal (v - u) := by
                  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
          have hlo : ENNReal.ofReal (v - u) ≤ titsDist (γ₁ u) (γ₂ (v - L₁)) := by
            have h1 : ENNReal.ofReal (L₁ + L₂) ≤
                titsDist x (γ₁ u) + titsDist (γ₁ u) (γ₂ (v - L₁)) + titsDist (γ₂ (v - L₁)) z := by
              calc ENNReal.ofReal (L₁ + L₂) ≤ titsDist x z := hadd
                _ ≤ titsDist x (γ₁ u) + titsDist (γ₁ u) z := htri _ _ _
                _ ≤ titsDist x (γ₁ u) + (titsDist (γ₁ u) (γ₂ (v - L₁)) + titsDist (γ₂ (v - L₁)) z) :=
                    add_le_add_right (htri _ _ _) _
                _ = _ := (add_assoc _ _ _).symm
            rw [hdu_x, hdv_z] at h1
            have hsum_eq : ENNReal.ofReal (L₁ + L₂) =
                ENNReal.ofReal u + ENNReal.ofReal (v - u) + ENNReal.ofReal (L₁ + L₂ - v) := by
              rw [← ENNReal.ofReal_add hu.1 (by linarith),
                ← ENNReal.ofReal_add (by linarith [hu.1, huv]) (by linarith [hv.2])]
              congr 1; ring
            rw [hsum_eq] at h1
            have h2 : ENNReal.ofReal (v - u) + (ENNReal.ofReal u + ENNReal.ofReal (L₁ + L₂ - v)) ≤
                titsDist (γ₁ u) (γ₂ (v - L₁)) + (ENNReal.ofReal u + ENNReal.ofReal (L₁ + L₂ - v)) := by
              calc ENNReal.ofReal (v - u) + (ENNReal.ofReal u + ENNReal.ofReal (L₁ + L₂ - v))
                  = ENNReal.ofReal u + ENNReal.ofReal (v - u) + ENNReal.ofReal (L₁ + L₂ - v) := by ac_rfl
                _ ≤ ENNReal.ofReal u + titsDist (γ₁ u) (γ₂ (v - L₁)) + ENNReal.ofReal (L₁ + L₂ - v) := h1
                _ = titsDist (γ₁ u) (γ₂ (v - L₁)) + (ENNReal.ofReal u + ENNReal.ofReal (L₁ + L₂ - v)) := by ac_rfl
            exact (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr
              ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mp h2
          exact le_antisymm hup hlo
      · have hv' : ¬ v ≤ L₁ := by linarith
        simp only [δ, hu', hv', ↓reduceIte]
        rw [hγ₂.2.2.2 (u - L₁) ⟨by linarith, by linarith [hu.2]⟩
            (v - L₁) ⟨by linarith, by linarith [hv.2]⟩]
        congr 1
        rw [show (u - L₁) - (v - L₁) = -(v - u) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rcases le_total s t with hst | hts
    · rw [hstep s hs t ht hst, abs_of_nonpos (by linarith)]; congr 1; ring
    · rw [hsym, hstep t ht s hs hts, abs_of_nonneg (by linarith)]

/-- If `IsTitsGeodesic x z (titsAngle x z) γ` with `titsAngle x z < π` and
`titsAngle x z = titsAngle x m + titsAngle m z`, then `γ (titsAngle x m) = m`. -/
lemma isTitsGeodesic_passes_through {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    {x m z : GeodesicRay o} {γ : ℝ → GeodesicRay o}
    (hγ : IsTitsGeodesic x z (titsAngle x z) γ) (hlt : titsAngle x z < Real.pi)
    (hadd : titsAngle x z = titsAngle x m + titsAngle m z) :
    γ (titsAngle x m) = m := by
  have hgeod := (hinputs.bh99_cat1_tits o hcat).2.2.2.2.2.2.2.1
  have hxm_lt : titsAngle x m < Real.pi := by linarith [titsAngle_nonneg m z]
  have hmz_lt : titsAngle m z < Real.pi := by linarith [titsAngle_nonneg x m]
  obtain ⟨α, hα, _⟩ := hgeod x m hxm_lt
  obtain ⟨β, hβ, _⟩ := hgeod m z hmz_lt
  have hdist_xz : ENNReal.ofReal (titsAngle x m + titsAngle m z) ≤ titsDist x z := by
    rw [← hadd, titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hcat hlt]
  have hδ := isTitsGeodesic_concat hinputs hcat hα hβ hdist_xz
  rw [← hadd] at hδ
  obtain ⟨γ₀, _, huniq⟩ := hgeod x z hlt
  have h1 := huniq γ hγ (titsAngle x m) ⟨titsAngle_nonneg x m, by linarith [titsAngle_nonneg m z]⟩
  have h2 := huniq _ hδ (titsAngle x m) ⟨titsAngle_nonneg x m, by linarith [titsAngle_nonneg m z]⟩
  rw [h1, ← h2]
  simp [hα.2.2.1]

/-- Private wrapper type carrying the `titsAngle` metric (whose topology equals `titsTopology o`)
without colliding with the global cone-topology `TopologicalSpace (GeodesicRay o)` instance. -/
private structure TitsPt {X : Type} [MetricSpace X] (o : X) where
  val : GeodesicRay o

@[instance_reducible]
private noncomputable def titsPtMetricSpace {X : Type} [MetricSpace X] [ProperSpace X] (o : X)
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X) : MetricSpace (TitsPt o) where
  dist p q := titsAngle p.val q.val
  dist_self p := titsAngle_self p.val
  dist_comm p q := titsAngle_symm p.val q.val
  dist_triangle p q r := titsAngle_triangle hinputs hcat p.val q.val r.val
  eq_of_dist_eq_zero {p q} h := by
    cases p; cases q
    congr 1
    exact (titsAngle_eq_zero_iff hinputs hcat _ _).mp h

private lemma isOpen_titsPt_iff {X : Type} [MetricSpace X] [ProperSpace X] (o : X)
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X) (U : Set (TitsPt o)) :
    letI := titsPtMetricSpace o hinputs hcat
    IsOpen U ↔ IsTitsOpen (TitsPt.val '' U) := by
  let _ := titsPtMetricSpace o hinputs hcat
  rw [Metric.isOpen_iff]
  constructor
  · intro hU p hp
    rcases hp with ⟨⟨p⟩, hpU, rfl⟩
    obtain ⟨r, hr, hball⟩ := hU ⟨p⟩ hpU
    refine ⟨r, hr, fun q hq => ⟨⟨q⟩, hball ?_, rfl⟩⟩
    rw [Metric.mem_ball]
    change titsAngle q p < r
    rwa [titsAngle_symm]
  · intro hU ⟨p⟩ hpU
    obtain ⟨r, hr, hball⟩ := hU p ⟨⟨p⟩, hpU, rfl⟩
    refine ⟨r, hr, fun ⟨q⟩ hq => ?_⟩
    rw [Metric.mem_ball] at hq
    have hq' : titsAngle p q < r := by
      rw [titsAngle_symm]; exact hq
    rcases hball q hq' with ⟨⟨q'⟩, hq'U, hqq'⟩
    cases hqq'
    exact hq'U

/-- Every compact subset of `(TitsPt o, titsAngle)` in a cocompact CAT(0) space of flat rank `≤ 2`
has covering dimension `≤ 1`. -/
private lemma hasCoveringDimLE_titsPt {X : Type} [MetricSpace X] [ProperSpace X] (o : X)
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    (hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X)
    (hrank : HasFlatRankLE X 2)
    (K : Set (TitsPt o))
    (hK : letI := titsPtMetricSpace o hinputs hcat; IsCompact K) :
    letI := titsPtMetricSpace o hinputs hcat
    HasCoveringDimLE K 1 := by
  let _ := titsPtMetricSpace o hinputs hcat
  let _ := Classical.propDecidable
  have hopen_tits : ∀ V : Set (GeodesicRay o),
      @IsOpen (GeodesicRay o) (titsTopology o) V ↔ IsTitsOpen V := by
    intro V
    constructor
    · intro hV
      induction hV with
      | basic s hs => exact hs
      | univ => intro p _; exact ⟨1, zero_lt_one, fun _ _ => trivial⟩
      | inter s t _ _ ihs iht =>
        intro p ⟨hps, hpt⟩
        obtain ⟨r₁, hr₁, hs₁⟩ := ihs p hps
        obtain ⟨r₂, hr₂, ht₂⟩ := iht p hpt
        exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq =>
          ⟨hs₁ q (lt_of_lt_of_le hq (min_le_left _ _)),
           ht₂ q (lt_of_lt_of_le hq (min_le_right _ _))⟩⟩
      | sUnion S _ ih =>
        intro p ⟨s, hsS, hps⟩
        obtain ⟨r, hr, hsr⟩ := ih s hsS p hps
        exact ⟨r, hr, fun q hq => ⟨s, hsS, hsr q hq⟩⟩
    · intro hV
      exact TopologicalSpace.isOpen_generateFrom_of_mem hV
  have himg_pre : ∀ V : Set (GeodesicRay o), TitsPt.val '' (TitsPt.val ⁻¹' V) = V := by
    intro V; ext p; constructor
    · rintro ⟨⟨q⟩, hq, rfl⟩; exact hq
    · intro hp; exact ⟨⟨p⟩, hp, rfl⟩
  have hpre_img : ∀ U : Set (TitsPt o), TitsPt.val ⁻¹' (TitsPt.val '' U) = U := by
    intro U; ext ⟨p⟩; constructor
    · rintro ⟨⟨q⟩, hq, hqp⟩; cases hqp; exact hq
    · intro hp; exact ⟨⟨p⟩, hp, rfl⟩
  -- Compactness of `K' = TitsPt.val '' K` in `titsTopology o`.
  let K' : Set (GeodesicRay o) := TitsPt.val '' K
  have hK'_comp : @IsCompact (GeodesicRay o) (titsTopology o) K' := by
    rw [@isCompact_iff_finite_subcover (GeodesicRay o) (titsTopology o)]
    intro ι U hU_open hU_cov
    have hU'_open : ∀ i, IsOpen (TitsPt.val ⁻¹' U i) := fun i => by
      rw [isOpen_titsPt_iff o hinputs hcat, himg_pre]
      exact (hopen_tits (U i)).mp (hU_open i)
    have hU'_cov : K ⊆ ⋃ i, TitsPt.val ⁻¹' U i := fun x hx => by
      rcases Set.mem_iUnion.mp (hU_cov ⟨x, hx, rfl⟩) with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ hU'_open hU'_cov
    refine ⟨t, fun y hy => ?_⟩
    rcases hy with ⟨x, hxK, rfl⟩
    rcases Set.mem_iUnion₂.mp (ht hxK) with ⟨i, hit, hxi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hit, hxi⟩
  have hdim' : @HasCoveringDimLE K'
      (@instTopologicalSpaceSubtype (GeodesicRay o) (fun x => x ∈ K') (titsTopology o)) 1 :=
    (hinputs.kleiner_rank_two_dim X o hcat hcoc hrank).1 K' hK'_comp
  -- Transport finite open covers from `K` to `K'` and back.
  intro m U hU_open hU_cov
  have hU_amb : ∀ i : Fin m, ∃ W : Set (TitsPt o), IsOpen W ∧ Subtype.val ⁻¹' W = U i :=
    fun i => isOpen_induced_iff.mp (hU_open i)
  choose W hW_open hW_eq using hU_amb
  let U' : Fin m → Set K' := fun i => Subtype.val ⁻¹' (TitsPt.val '' W i)
  have hU'_open : ∀ i, @IsOpen K' (@instTopologicalSpaceSubtype _ _ (titsTopology o)) (U' i) := fun i => by
    refine (@isOpen_induced_iff K' (GeodesicRay o) (titsTopology o) (U' i) Subtype.val).mpr ?_
    refine ⟨TitsPt.val '' W i, (hopen_tits _).mpr ?_, rfl⟩
    exact (isOpen_titsPt_iff o hinputs hcat (W i)).mp (hW_open i)
  have hU'_cov : ∀ y : K', ∃ i, y ∈ U' i := by
    rintro ⟨p, ⟨x, hxK, rfl⟩⟩
    obtain ⟨i, hi⟩ := hU_cov ⟨x, hxK⟩
    rw [← hW_eq i] at hi
    exact ⟨i, ⟨x, hi, rfl⟩⟩
  obtain ⟨n, V', hV'_open, hV'_cov, hV'_ref, hV'_ord⟩ := hdim' m U' hU'_open hU'_cov
  have hV'_amb : ∀ j : Fin n, ∃ G : Set (GeodesicRay o),
      @IsOpen (GeodesicRay o) (titsTopology o) G ∧ Subtype.val ⁻¹' G = V' j := fun j =>
    (@isOpen_induced_iff K' (GeodesicRay o) (titsTopology o) (V' j) Subtype.val).mp (hV'_open j)
  choose G hG_open hG_eq using hV'_amb
  let V : Fin n → Set K := fun j => Subtype.val ⁻¹' (TitsPt.val ⁻¹' G j)
  have hV_open : ∀ j, IsOpen (V j) := fun j =>
    isOpen_induced_iff.mpr ⟨TitsPt.val ⁻¹' G j,
      (isOpen_titsPt_iff o hinputs hcat _).mpr (by rw [himg_pre]; exact (hopen_tits _).mp (hG_open j)), rfl⟩
  have hmem_iff : ∀ (j : Fin n) (x : K),
      x ∈ V j ↔ (⟨x.1.val, ⟨x.1, x.2, rfl⟩⟩ : K') ∈ V' j := fun j x => by
    rw [← hG_eq j]; rfl
  refine ⟨n, V, hV_open, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨j, hj⟩ := hV'_cov ⟨x.1.val, ⟨x.1, x.2, rfl⟩⟩
    exact ⟨j, (hmem_iff j x).mpr hj⟩
  · intro j
    obtain ⟨i, hi⟩ := hV'_ref j
    refine ⟨i, fun x hx => ?_⟩
    have h1 : (⟨x.1.val, ⟨x.1, x.2, rfl⟩⟩ : K') ∈ U' i := hi ((hmem_iff j x).mp hx)
    have h2 : x.1 ∈ TitsPt.val ⁻¹' (TitsPt.val '' W i) := h1
    rw [hpre_img] at h2
    rw [← hW_eq i]
    exact h2
  · intro x
    have hfilt : (Finset.univ.filter fun j : Fin n => x ∈ V j) =
        (Finset.univ.filter fun j : Fin n => (⟨x.1.val, ⟨x.1, x.2, rfl⟩⟩ : K') ∈ V' j) := by
      ext j; simp [hmem_iff j x]
    rw [hfilt]
    exact hV'_ord ⟨x.1.val, ⟨x.1, x.2, rfl⟩⟩

end TitsUtilities

/-! ### Section 1: `lem:rt_full` and Discrete-Tits Free Subgroup Criterion -/

section LemmaRTFull

/-- **Lemma 2.2 (`lem:rt_full`)**: If `H` contains no nonabelian free subgroup `F₂`, then for
`ν × ν`-almost every pair `(u, u')`, `∠_T(u, u') = π` and `R_S(u, u') = [0, π]` (where
`S = hitSupport ν`). -/
theorem lemma_rt_full {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H) :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    ∀ᵐ p ∂(rw.ν.prod rw.ν), titsAngle p.1 p.2 = Real.pi ∧
      ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
        ∃ q ∈ hitSupport rw.ν, titsAngle p.1 q = r ∧ titsAngle q p.2 = Real.pi - r := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : SecondCountableTopology (GeodesicRay o) := ray_secondCountable hcat o
  have _ : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have _ : T2Space (GeodesicRay o) := ray_t2Space o
  have _ : BorelSpace (GeodesicRay o × GeodesicRay o) := Prod.borelSpace
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  let S : Set (GeodesicRay o) := hitSupport rw.ν
  have hS_cl : IsClosed S := isClosed_hitSupport rw.ν
  have hS_comp : IsCompact S := hS_cl.isCompact
  have hS_inv : ∀ h : H, ∀ ξ ∈ S, boundaryAct hcat hiso o h ξ ∈ S := rw.hitSupport_invariant
  let Rset : GeodesicRay o → GeodesicRay o → Set ℝ := fun ξ ζ =>
    {r ∈ Set.Icc (0 : ℝ) Real.pi |
      ∃ q ∈ S, titsAngle ξ q = r ∧ titsAngle q ζ = Real.pi - r}
  -- Step 1: For any antipodal pair `(ξ, ζ)`, `Rset ξ ζ` is closed in `ℝ`.
  have hRset_closed : ∀ ξ ζ : GeodesicRay o, titsAngle ξ ζ = Real.pi → IsClosed (Rset ξ ζ) := by
    intro ξ ζ hpi
    refine IsSeqClosed.isClosed fun u r hu hlim => ?_
    have hr_icc : r ∈ Set.Icc (0 : ℝ) Real.pi :=
      isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1)
    choose q hqS hq1 hq2 using fun n => (hu n).2
    obtain ⟨q₀, hq₀S, φ, hφ, hqlim⟩ := hS_comp.tendsto_subseq hqS
    have h1 : titsAngle ξ q₀ ≤ r :=
      titsAngle_le_of_tendsto_lim tendsto_const_nhds hqlim
        (by simpa [Function.comp_def, hq1] using hlim.comp hφ.tendsto_atTop)
    have h2 : titsAngle q₀ ζ ≤ Real.pi - r :=
      titsAngle_le_of_tendsto_lim hqlim tendsto_const_nhds
        (by simpa [Function.comp_def, hq2] using (tendsto_const_nhds.sub hlim).comp hφ.tendsto_atTop)
    have htri := pi_le_titsAngle_add_of_eq_pi hcat hpi (p := q₀)
    exact ⟨hr_icc, q₀, hq₀S, by linarith, by linarith⟩
  -- Step 2: Measurability and `H`-invariance of `E_I a b`.
  let A : Set (GeodesicRay o × GeodesicRay o) := {p | titsAngle p.1 p.2 = Real.pi}
  have hA_meas : MeasurableSet A :=
    (measurable_titsAngle hcat o) (measurableSet_singleton Real.pi)
  let E_I : ℝ → ℝ → Set (GeodesicRay o × GeodesicRay o) := fun a b =>
    {p | titsAngle p.1 p.2 = Real.pi ∧
      ∃ q ∈ S, titsAngle p.1 q ∈ Set.Icc a b ∧ titsAngle q p.2 = Real.pi - titsAngle p.1 q}
  have hE_meas : ∀ a b : ℝ, MeasurableSet (E_I a b) := by
    intro a b
    let F : Set (GeodesicRay o × GeodesicRay o) :=
      {p | ∃ q ∈ S, titsAngle p.1 q ≤ b ∧ titsAngle q p.2 ≤ Real.pi - a ∧
        titsAngle p.1 q + titsAngle q p.2 ≤ Real.pi}
    have hEq : E_I a b = A ∩ F := by
      ext ⟨ξ, ζ⟩
      simp only [E_I, A, F, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hpi, q, hqS, ⟨ha, hb⟩, hq2⟩
        exact ⟨hpi, q, hqS, hb, by linarith, by linarith⟩
      · rintro ⟨hpi, q, hqS, hb, ha, hsum⟩
        have htri := pi_le_titsAngle_add_of_eq_pi hcat hpi (p := q)
        exact ⟨hpi, q, hqS, ⟨by linarith, hb⟩, by linarith⟩
    have hF_cl : IsClosed F := by
      refine IsSeqClosed.isClosed fun u p hu hlim => ?_
      choose q hqS hqb hqa hqsum using hu
      obtain ⟨q₀, hq₀S, φ, hφ, hqlim⟩ := hS_comp.tendsto_subseq hqS
      have hu1 : Tendsto (fun k => (u (φ k)).1) atTop (nhds p.1) :=
        (continuous_fst.continuousAt.tendsto.comp hlim).comp hφ.tendsto_atTop
      have hu2 : Tendsto (fun k => (u (φ k)).2) atTop (nhds p.2) :=
        (continuous_snd.continuousAt.tendsto.comp hlim).comp hφ.tendsto_atTop
      have h1 : titsAngle p.1 q₀ ≤ b :=
        titsAngle_le_of_tendsto hu1 hqlim fun k => hqb (φ k)
      have h2 : titsAngle q₀ p.2 ≤ Real.pi - a :=
        titsAngle_le_of_tendsto hqlim hu2 fun k => hqa (φ k)
      have hmem1 : ∀ k, titsAngle (u (φ k)).1 (q (φ k)) ∈ Set.Icc (0 : ℝ) Real.pi := fun k =>
        ⟨titsAngle_nonneg _ _, titsAngle_le_pi _ _⟩
      obtain ⟨r₁, -, ψ, hψ, hr₁lim⟩ := isCompact_Icc.tendsto_subseq hmem1
      have hmem2 : ∀ k, titsAngle (q (φ (ψ k))) (u (φ (ψ k))).2 ∈ Set.Icc (0 : ℝ) Real.pi := fun k =>
        ⟨titsAngle_nonneg _ _, titsAngle_le_pi _ _⟩
      obtain ⟨r₂, -, χ, hχ, hr₂lim⟩ := isCompact_Icc.tendsto_subseq hmem2
      have hsum_le : r₁ + r₂ ≤ Real.pi :=
        le_of_tendsto ((hr₁lim.comp hχ.tendsto_atTop).add hr₂lim)
          (Eventually.of_forall fun k => hqsum (φ (ψ (χ k))))
      have h3a : titsAngle p.1 q₀ ≤ r₁ :=
        titsAngle_le_of_tendsto_lim (hu1.comp (hψ.comp hχ).tendsto_atTop)
          (hqlim.comp (hψ.comp hχ).tendsto_atTop) (hr₁lim.comp hχ.tendsto_atTop)
      have h3b : titsAngle q₀ p.2 ≤ r₂ :=
        titsAngle_le_of_tendsto_lim (hqlim.comp (hψ.comp hχ).tendsto_atTop)
          (hu2.comp (hψ.comp hχ).tendsto_atTop) hr₂lim
      exact ⟨q₀, hq₀S, h1, h2, by linarith⟩
    rw [hEq]
    exact hA_meas.inter hF_cl.measurableSet
  have hE_inv : ∀ a b : ℝ, ∀ h : H, ∀ ξ η : GeodesicRay o,
      (ξ, η) ∈ E_I a b ↔ (boundaryAct hcat hiso o h ξ, boundaryAct hcat hiso o h η) ∈ E_I a b := by
    intro a b h ξ η
    simp only [E_I, Set.mem_ofPred_eq, titsAngle_boundaryAct]
    constructor
    · rintro ⟨hpi, q, hqS, hqI, hq2⟩
      refine ⟨hpi, boundaryAct hcat hiso o h q, hS_inv h q hqS, ?_, ?_⟩
      · rwa [titsAngle_boundaryAct]
      · rw [titsAngle_boundaryAct, titsAngle_boundaryAct]; exact hq2
    · rintro ⟨hpi, q, hqS, hqI, hq2⟩
      refine ⟨hpi, boundaryAct hcat hiso o h⁻¹ q, hS_inv h⁻¹ q hqS, ?_, ?_⟩
      · have := titsAngle_boundaryAct hcat hiso o h⁻¹ (boundaryAct hcat hiso o h ξ) q
        rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at this
        rwa [this]
      · have h1 := titsAngle_boundaryAct hcat hiso o h⁻¹ (boundaryAct hcat hiso o h ξ) q
        have h2 := titsAngle_boundaryAct hcat hiso o h⁻¹ q (boundaryAct hcat hiso o h η)
        rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h1 h2
        rw [h1, h2]; exact hq2
  -- Step 3: Double ergodicity determines a deterministic closed symmetric set `R ⊆ [0, π]`.
  let E_rat : ℚ × ℚ → Set (GeodesicRay o × GeodesicRay o) := fun ab =>
    E_I (max (0 : ℝ) (ab.1 : ℝ)) (min Real.pi (ab.2 : ℝ))
  have hE_rat_iff : ∀ (ab : ℚ × ℚ) (p : GeodesicRay o × GeodesicRay o),
      titsAngle p.1 p.2 = Real.pi →
      (p ∈ E_rat ab ↔ (Rset p.1 p.2 ∩ Set.Icc (ab.1 : ℝ) (ab.2 : ℝ)).Nonempty) := by
    intro ab p hpi
    simp only [E_rat, E_I, Rset, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨-, q, hqS, ⟨hlo, hhi⟩, hq2⟩
      exact ⟨titsAngle p.1 q, ⟨⟨(le_max_left _ _).trans hlo, hhi.trans (min_le_left _ _)⟩,
        q, hqS, rfl, hq2⟩, (le_max_right _ _).trans hlo, hhi.trans (min_le_right _ _)⟩
    · rintro ⟨r, ⟨⟨h1, h2⟩, q, hqS, rfl, hq2⟩, h3, h4⟩
      exact ⟨hpi, q, hqS, ⟨max_le h1 h3, le_min h2 h4⟩, hq2⟩
  have h01 : ∀ ab : ℚ × ℚ, (rw.ν.prod rw.ν) (E_rat ab) = 0 ∨ (rw.ν.prod rw.ν) (E_rat ab)ᶜ = 0 :=
    fun ab => rw.double_ergodic_hitting (E_rat ab) (hE_meas _ _) (hE_inv _ _)
  let R : Set ℝ :=
    {r ∈ Set.Icc (0 : ℝ) Real.pi |
      ∀ a b : ℚ, (a : ℝ) < r → r < (b : ℝ) → (rw.ν.prod rw.ν) (E_rat (a, b))ᶜ = 0}
  have h_ae_rat : ∀ᵐ p ∂(rw.ν.prod rw.ν),
      ∀ ab : ℚ × ℚ, p ∈ E_rat ab ↔ (rw.ν.prod rw.ν) (E_rat ab)ᶜ = 0 := by
    rw [ae_all_iff]
    intro ab
    rcases h01 ab with h0 | hc0
    · have hne : (rw.ν.prod rw.ν) (E_rat ab)ᶜ ≠ 0 := by
        intro hc
        have h1 : (rw.ν.prod rw.ν) Set.univ = 0 := by
          rw [← Set.union_compl_self (E_rat ab)]
          exact le_antisymm ((measure_union_le _ _).trans (by rw [h0, hc, add_zero])) bot_le
        rw [measure_univ] at h1
        exact one_ne_zero h1
      have hae : ∀ᵐ p ∂(rw.ν.prod rw.ν), p ∉ E_rat ab := by
        rw [ae_iff]; simpa using h0
      filter_upwards [hae] with p hp
      exact ⟨fun h => absurd h hp, fun hc => absurd hc hne⟩
    · have hae : ∀ᵐ p ∂(rw.ν.prod rw.ν), p ∈ E_rat ab := by
        rw [ae_iff]; exact hc0
      filter_upwards [hae] with p hp
      exact ⟨fun _ => hc0, fun _ => hp⟩
  have h_ae_eq : ∀ᵐ p ∂(rw.ν.prod rw.ν), titsAngle p.1 p.2 = Real.pi ∧ Rset p.1 p.2 = R := by
    filter_upwards [rw.antipodal_ae, h_ae_rat] with p hpi hrat
    refine ⟨hpi, ?_⟩
    have hcl := hRset_closed p.1 p.2 hpi
    ext r
    constructor
    · intro hr
      refine ⟨hr.1, fun a b ha hb => ?_⟩
      exact (hrat (a, b)).mp ((hE_rat_iff (a, b) p hpi).mpr ⟨r, hr, ha.le, hb.le⟩)
    · rintro ⟨hr_icc, hall⟩
      have hseq : ∀ n : ℕ, ∃ r_n ∈ Rset p.1 p.2, |r_n - r| < 1 / ((n : ℝ) + 1) := by
        intro n
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show r - 1 / ((n : ℝ) + 1) < r by linarith)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show r < r + 1 / ((n : ℝ) + 1) by linarith)
        have hmem := (hE_rat_iff (a, b) p hpi).mp ((hrat (a, b)).mpr (hall a b ha2 hb1))
        rcases hmem with ⟨r_n, hr_n, hlo, hhi⟩
        exact ⟨r_n, hr_n, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
      choose u hu_mem hu_dist using hseq
      have hulim : Tendsto u atTop (nhds r) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [Real.dist_eq]
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        exact (hu_dist n).trans (hle.trans_lt hN)
      exact hcl.mem_of_tendsto hulim (Eventually.of_forall hu_mem)
  have hS_ae : ∀ᵐ x ∂rw.ν, x ∈ S := by
    rw [ae_iff]; exact measure_hitSupport_compl_eq_zero hcat rw.ν
  have h_ae_swap : ∀ᵐ p ∂(rw.ν.prod rw.ν),
      (p.1 ∈ S ∧ p.2 ∈ S) ∧
      (titsAngle p.1 p.2 = Real.pi ∧ Rset p.1 p.2 = R) ∧
      (titsAngle p.2 p.1 = Real.pi ∧ Rset p.2 p.1 = R) := by
    have hsw : ∀ᵐ p ∂(rw.ν.prod rw.ν), titsAngle p.2 p.1 = Real.pi ∧ Rset p.2 p.1 = R :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_ae_eq
    have hf : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae hS_ae
    have hs : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.2 ∈ S := Measure.quasiMeasurePreserving_snd.ae hS_ae
    filter_upwards [hf, hs, h_ae_eq, hsw] with p h1 h2 h3 h4
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨p_gen, ⟨hp1S, hp2S⟩, ⟨hp_pi, hp_R⟩, ⟨-, hp_R'⟩⟩ := h_ae_swap.exists
  have hR_sub : R ⊆ Set.Icc (0 : ℝ) Real.pi := fun _ hr => hr.1
  have hR_zero : (0 : ℝ) ∈ R := by
    rw [← hp_R]
    exact ⟨⟨le_rfl, Real.pi_pos.le⟩, p_gen.1, hp1S, titsAngle_self p_gen.1, by simp [hp_pi]⟩
  have hR_pi : Real.pi ∈ R := by
    rw [← hp_R]
    exact ⟨⟨Real.pi_pos.le, le_rfl⟩, p_gen.2, hp2S, hp_pi, by rw [titsAngle_self, sub_self]⟩
  have hR_symm : ∀ r, r ∈ R ↔ Real.pi - r ∈ R := by
    intro r
    have hL : r ∈ R ↔ r ∈ Rset p_gen.1 p_gen.2 := by rw [hp_R]
    have hR' : Real.pi - r ∈ R ↔ Real.pi - r ∈ Rset p_gen.2 p_gen.1 := by rw [hp_R']
    rw [hL, hR']
    simp only [Rset, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, q, hqS, hq1, hq2⟩
      refine ⟨⟨by linarith, by linarith⟩, q, hqS, ?_, ?_⟩
      · rw [titsAngle_symm]; exact hq2
      · rw [titsAngle_symm, sub_sub_cancel]; exact hq1
    · rintro ⟨⟨h1, h2⟩, q, hqS, hq1, hq2⟩
      refine ⟨⟨by linarith, by linarith⟩, q, hqS, ?_, ?_⟩
      · rw [titsAngle_symm]; linarith
      · rw [titsAngle_symm]; exact hq1
  -- Step 4: If `R ≠ [0, π]`, ping-pong on 4 generic points + 1 basepoint `p₀` produces `F₂`.
  have hR_eq_Icc : R = Set.Icc (0 : ℝ) Real.pi := by
    by_contra hR_ne
    apply hnoF
    have hnot_sub : ¬ Set.Icc (0 : ℝ) Real.pi ⊆ R := fun hsub =>
      hR_ne (Set.Subset.antisymm hR_sub hsub)
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨r₀, ⟨hr₀_lo, hr₀_hi⟩, hr₀_not⟩
    have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_lo (fun h => hr₀_not (h ▸ hR_zero))
    have hr₀_lt : r₀ < Real.pi := lt_of_le_of_ne hr₀_hi (fun h => hr₀_not (h ▸ hR_pi))
    let r : ℝ := min r₀ (Real.pi - r₀)
    have hr_pos : 0 < r := lt_min hr₀_pos (by linarith)
    have hr_half : r ≤ Real.pi / 2 := by
      rcases le_total r₀ (Real.pi / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have hr_not : r ∉ R := by
      rcases min_choice r₀ (Real.pi - r₀) with h | h <;> rw [show r = _ from h]
      · exact hr₀_not
      · exact fun hmem => hr₀_not ((hR_symm r₀).mpr hmem)
    -- Pick 5 independent generic points `x₀, x₁, x₂, x₃, p₀ ∈ S`.
    let Good : GeodesicRay o → GeodesicRay o → Prop := fun x y =>
      (titsAngle x y = Real.pi ∧ Rset x y = R) ∧ (titsAngle y x = Real.pi ∧ Rset y x = R)
    have hW_ae : ∀ᵐ x ∂rw.ν, x ∈ S ∧ ∀ᵐ y ∂rw.ν, Good x y := by
      have hgood_prod : ∀ᵐ p ∂(rw.ν.prod rw.ν), Good p.1 p.2 := by
        filter_upwards [h_ae_swap] with p hp; exact ⟨hp.2.1, hp.2.2⟩
      have hgood_ae : ∀ᵐ x ∂rw.ν, ∀ᵐ y ∂rw.ν, Good x y :=
        Measure.ae_ae_of_ae_prod hgood_prod
      filter_upwards [hS_ae, hgood_ae] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    obtain ⟨x₀, hx₀S, hx₀g⟩ := hW_ae.exists
    obtain ⟨x₁, ⟨hx₁S, hx₁g⟩, h01_g⟩ := (hW_ae.and hx₀g).exists
    obtain ⟨x₂, ⟨⟨hx₂S, hx₂g⟩, h02_g⟩, h12_g⟩ := ((hW_ae.and hx₀g).and hx₁g).exists
    obtain ⟨x₃, ⟨⟨⟨hx₃S, hx₃g⟩, h03_g⟩, h13_g⟩, h23_g⟩ :=
      (((hW_ae.and hx₀g).and hx₁g).and hx₂g).exists
    obtain ⟨p₀, ⟨⟨⟨⟨hp₀S, -⟩, h0p_g⟩, h1p_g⟩, h2p_g⟩, h3p_g⟩ :=
      ((((hW_ae.and hx₀g).and hx₁g).and hx₂g).and hx₃g).exists
    let pts : Fin 4 → GeodesicRay o := ![x₀, x₁, x₂, x₃]
    have hpts_S : ∀ i : Fin 4, pts i ∈ S := by intro i; fin_cases i <;> assumption
    have hpts_p0 : ∀ i : Fin 4, titsAngle p₀ (pts i) = Real.pi := by
      intro i; fin_cases i
      · exact h0p_g.2.1
      · exact h1p_g.2.1
      · exact h2p_g.2.1
      · exact h3p_g.2.1
    have hpts_good : ∀ i j : Fin 4, i ≠ j →
        titsAngle (pts i) (pts j) = Real.pi ∧ Rset (pts i) (pts j) = R := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01_g.1
      · exact h02_g.1
      · exact h03_g.1
      · exact h01_g.2
      · exact absurd rfl hij
      · exact h12_g.1
      · exact h13_g.1
      · exact h02_g.2
      · exact h12_g.2
      · exact absurd rfl hij
      · exact h23_g.1
      · exact h03_g.2
      · exact h13_g.2
      · exact h23_g.2
      · exact absurd rfl hij
    let B : Fin 4 → Set (GeodesicRay o) := fun i => {q ∈ S | titsAngle (pts i) q ≤ r}
    let O : Fin 4 → Set (GeodesicRay o) := fun i => {q | Real.pi - r < titsAngle (pts i) q}
    have hB_cl : ∀ i, IsClosed (B i) := fun i => hS_cl.inter (isClosed_titsAngle_right_le o (pts i) r)
    have hO_open : ∀ i, IsOpen (O i) := fun i => isOpen_titsAngle_right_gt o (pts i) (Real.pi - r)
    have hp0_not_B : ∀ i, p₀ ∉ B i := fun i h => by
      have h1 := h.2
      rw [titsAngle_symm, hpts_p0 i] at h1
      linarith [Real.pi_pos]
    have hp0_in_O : ∀ i, p₀ ∈ O i := fun i => by
      change Real.pi - r < titsAngle (pts i) p₀
      rw [titsAngle_symm, hpts_p0 i]
      linarith
    have hB_sub_O : ∀ i j : Fin 4, i ≠ j → B i ⊆ O j := by
      intro i j hij q hq
      obtain ⟨hpi, hRij⟩ := hpts_good i j hij
      have htri := pi_le_titsAngle_add_of_eq_pi hcat hpi (p := q)
      change Real.pi - r < titsAngle (pts j) q
      rw [titsAngle_symm]
      by_contra hle
      push Not at hle
      have hq_eq1 : titsAngle (pts i) q = r := by linarith [hq.2]
      have hq_eq2 : titsAngle q (pts j) = Real.pi - r := by linarith [hq.2]
      have hr_mem : r ∈ Rset (pts i) (pts j) :=
        ⟨⟨hr_pos.le, by linarith [Real.pi_pos]⟩, q, hq.1, hq_eq1, hq_eq2⟩
      rw [hRij] at hr_mem
      exact hr_not hr_mem
    have hB_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro q hqi hqj
      obtain ⟨hpi, hRij⟩ := hpts_good i j hij
      have htri := pi_le_titsAngle_add_of_eq_pi hcat hpi (p := q)
      rw [titsAngle_symm q (pts j)] at htri
      have h1 : titsAngle (pts i) q = r := by linarith [hqi.2, hqj.2, hr_half]
      have h2 : titsAngle q (pts j) = Real.pi - r := by
        rw [titsAngle_symm]; linarith [hqi.2, hqj.2, hr_half]
      have hr_mem : r ∈ Rset (pts i) (pts j) :=
        ⟨⟨hr_pos.le, by linarith [Real.pi_pos]⟩, q, hqi.1, h1, h2⟩
      rw [hRij] at hr_mem
      exact hr_not hr_mem
    have hsep_pair : ∀ i j : Fin 4, i ≠ j →
        ∃ W₁ W₂ : Set (GeodesicRay o), IsOpen W₁ ∧ IsOpen W₂ ∧
          B i ⊆ W₁ ∧ B j ⊆ W₂ ∧ Disjoint W₁ W₂ :=
      fun i j hij => normal_separation (hB_cl i) (hB_cl j) (hB_disj i j hij)
    have hU_exists : ∃ U : Fin 4 → Set (GeodesicRay o),
        (∀ i, IsOpen (U i)) ∧
        (∀ i, B i ⊆ U i) ∧
        (∀ i, p₀ ∉ closure (U i)) ∧
        (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
        (∀ i j, i ≠ j → closure (U i) ⊆ O j) := by
      have hpair_symm : ∃ W : Fin 4 → Fin 4 → Set (GeodesicRay o),
          (∀ i j, i ≠ j → IsOpen (W i j)) ∧
          (∀ i j, i ≠ j → B i ⊆ W i j) ∧
          (∀ i j, i ≠ j → Disjoint (W i j) (W j i)) := by
        have hlt : ∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
            ∃ W₁ W₂ : Set (GeodesicRay o), IsOpen W₁ ∧ IsOpen W₂ ∧
              B p.1.1 ⊆ W₁ ∧ B p.1.2 ⊆ W₂ ∧ Disjoint W₁ W₂ :=
          fun p => hsep_pair p.1.1 p.1.2 (ne_of_lt p.2)
        choose W₁ W₂ hW₁_op hW₂_op hW₁_sub hW₂_sub hW_disj using hlt
        let W : Fin 4 → Fin 4 → Set (GeodesicRay o) := fun i j =>
          if h : i < j then W₁ ⟨(i, j), h⟩
          else if h' : j < i then W₂ ⟨(j, i), h'⟩
          else Set.univ
        refine ⟨W, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
        · rcases lt_or_gt_of_ne hij with h | h
          · simp only [W, h, ↓reduceDIte]; exact hW₁_op ⟨(i, j), h⟩
          · have hnot : ¬ i < j := not_lt.mpr h.le
            simp only [W, hnot, h, ↓reduceDIte]; exact hW₂_op ⟨(j, i), h⟩
        · rcases lt_or_gt_of_ne hij with h | h
          · simp only [W, h, ↓reduceDIte]; exact hW₁_sub ⟨(i, j), h⟩
          · have hnot : ¬ i < j := not_lt.mpr h.le
            simp only [W, hnot, h, ↓reduceDIte]; exact hW₂_sub ⟨(j, i), h⟩
        · rcases lt_or_gt_of_ne hij with h | h
          · have hnot : ¬ j < i := not_lt.mpr h.le
            simp only [W, h, hnot, ↓reduceDIte]; exact hW_disj ⟨(i, j), h⟩
          · have hnot : ¬ i < j := not_lt.mpr h.le
            simp only [W, hnot, h, ↓reduceDIte]; exact (hW_disj ⟨(j, i), h⟩).symm
      rcases hpair_symm with ⟨W, hW_op, hW_sub, hW_disj⟩
      have hV : ∀ i : Fin 4, ∃ U_i : Set (GeodesicRay o),
          IsOpen U_i ∧ B i ⊆ U_i ∧
          closure U_i ⊆ ({p₀}ᶜ ∩ (⋂ (j : Fin 4) (_ : j ≠ i), O j) ∩
            (⋂ (j : Fin 4) (_ : j ≠ i), W i j)) := by
        intro i
        let V_i : Set (GeodesicRay o) :=
          {p₀}ᶜ ∩ (⋂ (j : Fin 4) (_ : j ≠ i), O j) ∩ (⋂ (j : Fin 4) (_ : j ≠ i), W i j)
        have hV_open : IsOpen V_i := by
          refine (isClosed_singleton.isOpen_compl.inter ?_).inter ?_
          · exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => hO_open j
          · exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hj => hW_op i j hj.symm
        have hBV : B i ⊆ V_i := by
          intro q hq
          refine ⟨⟨fun hqp => hp0_not_B i (hqp ▸ hq), ?_⟩, ?_⟩
          · simp only [Set.mem_iInter]
            exact fun j hj => hB_sub_O i j hj.symm hq
          · simp only [Set.mem_iInter]
            exact fun j hj => hW_sub i j hj.symm hq
        obtain ⟨U_i, U_c, hUi_op, hUc_op, hBUi, hVcUc, hdisj⟩ :=
          normal_separation (hB_cl i) hV_open.isClosed_compl
            (Set.disjoint_compl_right_iff_subset.mpr hBV)
        have hcl_sub : closure U_i ⊆ V_i := by
          have h1 : closure U_i ⊆ U_cᶜ :=
            closure_minimal (Set.subset_compl_iff_disjoint_right.mpr hdisj) hUc_op.isClosed_compl
          exact h1.trans (Set.compl_subset_comm.mp hVcUc)
        exact ⟨U_i, hUi_op, hBUi, hcl_sub⟩
      choose U hU_op hBU hclU using hV
      refine ⟨U, hU_op, hBU, fun i hp0 => (hclU i hp0).1.1 rfl, fun i j hij => ?_, fun i j hij q hq => ?_⟩
      · refine (hW_disj i j hij).mono ?_ ?_
        · exact fun q hq => Set.mem_iInter.mp (Set.mem_iInter.mp (hclU i (subset_closure hq)).2 j) hij.symm
        · exact fun q hq => Set.mem_iInter.mp (Set.mem_iInter.mp (hclU j (subset_closure hq)).2 i) hij
      · exact Set.mem_iInter.mp (Set.mem_iInter.mp (hclU i hq).1.2 j) hij.symm
    rcases hU_exists with ⟨U, hU_op, hBU, hp0_not_cl, _, hclU_sub_O⟩
    have hcontract : ∀ (g : ℕ → H) (i j : Fin 4) (K : Set (GeodesicRay o)),
        TendstoRay o (fun n => g n • o) (pts i) →
        TendstoRay o (fun n => (g n)⁻¹ • o) (pts j) →
        IsCompact K → K ⊆ S → K ⊆ O j →
        ∀ᶠ n in atTop, ∀ p ∈ K, boundaryAct hcat hiso o (g n) p ∈ U i := by
      intro g i j K hg hginv hK_comp hKS hKO
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop, ∃ p ∈ K, boundaryAct hcat hiso o (g n) p ∉ U i := by
        simpa [Filter.Frequently, Filter.Eventually] using hnot
      obtain ⟨φ, hφ, hφ_bad⟩ := Filter.extraction_of_frequently_atTop hfreq
      choose q hqK hq_not using hφ_bad
      obtain ⟨p, hpK, ψ, hψ, hplim⟩ := hK_comp.tendsto_subseq hqK
      have hgpS : ∀ k, boundaryAct hcat hiso o (g (φ (ψ k))) (q (ψ k)) ∈ S :=
        fun k => hS_inv _ _ (hKS (hqK (ψ k)))
      obtain ⟨p', hp'S, χ, hχ, hgp_lim⟩ := hS_comp.tendsto_subseq hgpS
      have hp'_not : p' ∉ U i :=
        (hU_op i).isClosed_compl.mem_of_tendsto hgp_lim
          (Eventually.of_forall fun k => hq_not (ψ (χ k)))
      have hsub_mono : StrictMono (fun k => φ (ψ (χ k))) := hφ.comp (hψ.comp hχ)
      have hga : TendstoRay o (fun k => g (φ (ψ (χ k))) • o) (pts i) := by
        rw [tendstoRay_iff_rayProj hcat] at hg ⊢
        exact ⟨hg.1.comp hsub_mono.tendsto_atTop, fun s => (hg.2 s).comp hsub_mono.tendsto_atTop⟩
      have hgainv : TendstoRay o (fun k => (g (φ (ψ (χ k))))⁻¹ • o) (pts j) := by
        rw [tendstoRay_iff_rayProj hcat] at hginv ⊢
        exact ⟨hginv.1.comp hsub_mono.tendsto_atTop, fun s => (hginv.2 s).comp hsub_mono.tendsto_atTop⟩
      have hpi := lemma_pi_conv hcat hiso hga hgainv (hplim.comp hχ.tendsto_atTop) hgp_lim
      have hpO : Real.pi - r < titsAngle (pts j) p := hKO hpK
      have hp'_in_B : p' ∈ B i := ⟨hp'S, by linarith⟩
      exact hp'_not (hBU i hp'_in_B)
    obtain ⟨a_seq, ha_pos, ha_neg⟩ := rw.h_duality_of_support x₀ (hpts_S 0) x₁ (hpts_S 1)
    obtain ⟨b_seq, hb_pos, hb_neg⟩ := rw.h_duality_of_support x₂ (hpts_S 2) x₃ (hpts_S 3)
    have ha_neg_inv : TendstoRay o (fun n => ((a_seq n)⁻¹)⁻¹ • o) (pts 0) := by
      simpa [pts, inv_inv] using ha_pos
    have hb_neg_inv : TendstoRay o (fun n => ((b_seq n)⁻¹)⁻¹ • o) (pts 2) := by
      simpa [pts, inv_inv] using hb_pos
    let K0 : Set (GeodesicRay o) := ({p₀} ∪ closure (U 0) ∪ closure (U 2) ∪ closure (U 3)) ∩ S
    let K1 : Set (GeodesicRay o) := ({p₀} ∪ closure (U 1) ∪ closure (U 2) ∪ closure (U 3)) ∩ S
    let K2 : Set (GeodesicRay o) := ({p₀} ∪ closure (U 0) ∪ closure (U 1) ∪ closure (U 2)) ∩ S
    let K3 : Set (GeodesicRay o) := ({p₀} ∪ closure (U 0) ∪ closure (U 1) ∪ closure (U 3)) ∩ S
    have hK0_comp : IsCompact K0 :=
      ((((isClosed_singleton.union isClosed_closure).union isClosed_closure).union isClosed_closure).inter hS_cl).isCompact
    have hK1_comp : IsCompact K1 :=
      ((((isClosed_singleton.union isClosed_closure).union isClosed_closure).union isClosed_closure).inter hS_cl).isCompact
    have hK2_comp : IsCompact K2 :=
      ((((isClosed_singleton.union isClosed_closure).union isClosed_closure).union isClosed_closure).inter hS_cl).isCompact
    have hK3_comp : IsCompact K3 :=
      ((((isClosed_singleton.union isClosed_closure).union isClosed_closure).union isClosed_closure).inter hS_cl).isCompact
    have hev0 := hcontract a_seq 0 1 K0 ha_pos ha_neg hK0_comp Set.inter_subset_right (by
      rintro q ⟨(((rfl | h) | h) | h), -⟩
      · exact hp0_in_O 1
      · exact hclU_sub_O 0 1 (by decide) h
      · exact hclU_sub_O 2 1 (by decide) h
      · exact hclU_sub_O 3 1 (by decide) h)
    have hev1 := hcontract (fun n => (a_seq n)⁻¹) 1 0 K1 ha_neg ha_neg_inv hK1_comp Set.inter_subset_right (by
      rintro q ⟨(((rfl | h) | h) | h), -⟩
      · exact hp0_in_O 0
      · exact hclU_sub_O 1 0 (by decide) h
      · exact hclU_sub_O 2 0 (by decide) h
      · exact hclU_sub_O 3 0 (by decide) h)
    have hev2 := hcontract b_seq 2 3 K2 hb_pos hb_neg hK2_comp Set.inter_subset_right (by
      rintro q ⟨(((rfl | h) | h) | h), -⟩
      · exact hp0_in_O 3
      · exact hclU_sub_O 0 3 (by decide) h
      · exact hclU_sub_O 1 3 (by decide) h
      · exact hclU_sub_O 2 3 (by decide) h)
    have hev3 := hcontract (fun n => (b_seq n)⁻¹) 3 2 K3 hb_neg hb_neg_inv hK3_comp Set.inter_subset_right (by
      rintro q ⟨(((rfl | h) | h) | h), -⟩
      · exact hp0_in_O 2
      · exact hclU_sub_O 0 2 (by decide) h
      · exact hclU_sub_O 1 2 (by decide) h
      · exact hclU_sub_O 3 2 (by decide) h)
    obtain ⟨N, hN0, hN1, hN2, hN3⟩ := (hev0.and (hev1.and (hev2.and hev3))).exists
    let a := a_seq N
    let b := b_seq N
    let V0 := U 0 ∩ S
    let V1 := U 1 ∩ S
    let V2 := U 2 ∩ S
    let V3 := U 3 ∩ S
    have hping : Function.Injective (FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b)) := by
      refine freeGroup2_injective_of_pingPong (boundaryAct hcat hiso o)
        (boundaryAct_one hcat hiso o) (boundaryAct_mul hcat hiso o)
        a b p₀ V0 V1 V2 V3
        (fun h => hp0_not_cl 0 (subset_closure h.1))
        (fun h => hp0_not_cl 1 (subset_closure h.1))
        (fun h => hp0_not_cl 2 (subset_closure h.1))
        (fun h => hp0_not_cl 3 (subset_closure h.1))
        ?_ ?_ ?_ ?_
      · rintro x (rfl | hx | hx | hx)
        · exact ⟨hN0 x ⟨Or.inl (Or.inl (Or.inl rfl)), hp₀S⟩, hS_inv a x hp₀S⟩
        · exact ⟨hN0 x ⟨Or.inl (Or.inl (Or.inr (subset_closure hx.1))), hx.2⟩, hS_inv a x hx.2⟩
        · exact ⟨hN0 x ⟨Or.inl (Or.inr (subset_closure hx.1)), hx.2⟩, hS_inv a x hx.2⟩
        · exact ⟨hN0 x ⟨Or.inr (subset_closure hx.1), hx.2⟩, hS_inv a x hx.2⟩
      · rintro x (rfl | hx | hx | hx)
        · exact ⟨hN1 x ⟨Or.inl (Or.inl (Or.inl rfl)), hp₀S⟩, hS_inv a⁻¹ x hp₀S⟩
        · exact ⟨hN1 x ⟨Or.inl (Or.inl (Or.inr (subset_closure hx.1))), hx.2⟩, hS_inv a⁻¹ x hx.2⟩
        · exact ⟨hN1 x ⟨Or.inl (Or.inr (subset_closure hx.1)), hx.2⟩, hS_inv a⁻¹ x hx.2⟩
        · exact ⟨hN1 x ⟨Or.inr (subset_closure hx.1), hx.2⟩, hS_inv a⁻¹ x hx.2⟩
      · rintro x (rfl | hx | hx | hx)
        · exact ⟨hN2 x ⟨Or.inl (Or.inl (Or.inl rfl)), hp₀S⟩, hS_inv b x hp₀S⟩
        · exact ⟨hN2 x ⟨Or.inl (Or.inl (Or.inr (subset_closure hx.1))), hx.2⟩, hS_inv b x hx.2⟩
        · exact ⟨hN2 x ⟨Or.inl (Or.inr (subset_closure hx.1)), hx.2⟩, hS_inv b x hx.2⟩
        · exact ⟨hN2 x ⟨Or.inr (subset_closure hx.1), hx.2⟩, hS_inv b x hx.2⟩
      · rintro x (rfl | hx | hx | hx)
        · exact ⟨hN3 x ⟨Or.inl (Or.inl (Or.inl rfl)), hp₀S⟩, hS_inv b⁻¹ x hp₀S⟩
        · exact ⟨hN3 x ⟨Or.inl (Or.inl (Or.inr (subset_closure hx.1))), hx.2⟩, hS_inv b⁻¹ x hx.2⟩
        · exact ⟨hN3 x ⟨Or.inl (Or.inr (subset_closure hx.1)), hx.2⟩, hS_inv b⁻¹ x hx.2⟩
        · exact ⟨hN3 x ⟨Or.inr (subset_closure hx.1), hx.2⟩, hS_inv b⁻¹ x hx.2⟩
    exact ⟨FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b), hping⟩
  filter_upwards [h_ae_eq] with p ⟨hpi, hR_p⟩
  refine ⟨hpi, fun r hr => ?_⟩
  have hmem : r ∈ Rset p.1 p.2 := by rw [hR_p, hR_eq_Icc]; exact hr
  exact hmem.2

/-- Immediate corollary of `lemma_rt_full`: if `(∂Y, ∠_T)` is discrete (all distinct rays have
Tits angle `π`), then any countable group admitting a positive-drift random walk on `Y` contains `F₂`. -/
theorem containsFreeSubgroup2_of_discrete_tits {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ)
    (hdisc : ∀ p q : GeodesicRay o, p ≠ q → titsAngle p q = Real.pi) :
    ContainsFreeSubgroup2 H := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  by_contra hnoF
  obtain ⟨⟨u, v⟩, _, hfull⟩ := (lemma_rt_full rw hnoF).exists
  obtain ⟨q, _, huq, _⟩ := hfull (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  by_cases h : u = q
  · rw [h, titsAngle_self] at huq; linarith [Real.pi_pos]
  · rw [hdisc u q h] at huq; linarith [Real.pi_pos]

end LemmaRTFull

/-! ### Section 2: Parallel Factors and `lem:rt_fixed` -/

section LemmaRTFixed

/-- If `ℝ × W` embeds isometrically into a proper cocompact CAT(0) space `X` of flat rank `≤ 2`
with `W` closed convex, then `∂_T W` is discrete: any two distinct rays in `W` have Tits angle `π`. -/
theorem titsAngle_eq_pi_of_parallel_factor {X : Type} [MetricSpace X] [ProperSpace X]
    (hinputs : RankTwoPublishedInputs)
    (hcat : IsCAT0 X)
    (hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X)
    (hrank : HasFlatRankLE X 2)
    (W : Set X) (hW : IsClosedConvex W) (w₀ : W)
    (P_emb : ℝ → W → X)
    (hP_zero : ∀ w : W, P_emb 0 w = w.1)
    (hP_dist : ∀ s t : ℝ, ∀ x y : W,
      dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2) :
    ∀ p q : GeodesicRay w₀, p ≠ q → titsAngle p q = Real.pi := by
  have _ : ProperSpace W := isClosedConvex_properSpace hW
  have hcatW : IsCAT0 W := isClosedConvex_isCAT0 hcat hW
  let o_X : X := w₀.1
  intro p q hpq
  by_contra hne_pi
  have hα_lt : titsAngle p q < Real.pi := lt_of_le_of_ne (titsAngle_le_pi p q) hne_pi
  have hα_pos : 0 < titsAngle p q :=
    lt_of_le_of_ne (titsAngle_nonneg p q) (Ne.symm fun h0 =>
      hpq ((titsAngle_eq_zero_iff hinputs hcatW p q).mp h0))
  set α : ℝ := titsAngle p q
  -- Obtain the unit-speed Tits geodesic `γ : [0, α] → GeodesicRay w₀` in `W`.
  obtain ⟨γ, hγ, _⟩ := (hinputs.bh99_cat1_tits w₀ hcatW).2.2.2.2.2.2.2.1 p q hα_lt
  -- Spherical suspension ray `susp φ r : GeodesicRay o_X` for `φ ∈ [0, π]` and `r : GeodesicRay w₀`.
  let susp : ∀ (φ : ℝ), 0 ≤ φ → φ ≤ Real.pi → GeodesicRay w₀ → GeodesicRay o_X :=
    fun φ hφ0 hφpi r =>
      { toFun := fun t => P_emb ((t : ℝ) * Real.cos φ)
          (r (Real.toNNReal ((t : ℝ) * Real.sin φ)))
        map_zero' := by
          simp only [NNReal.coe_zero, zero_mul, Real.toNNReal_zero, r.map_zero', hP_zero, o_X]
        dist_eq := fun s t => by
          have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi
          have hsq := hP_dist ((s : ℝ) * Real.cos φ) ((t : ℝ) * Real.cos φ)
            (r (Real.toNNReal ((s : ℝ) * Real.sin φ)))
            (r (Real.toNNReal ((t : ℝ) * Real.sin φ)))
          have hr_dist : dist (r (Real.toNNReal ((s : ℝ) * Real.sin φ))).1
              (r (Real.toNNReal ((t : ℝ) * Real.sin φ))).1 =
              |((s : ℝ) - (t : ℝ)) * Real.sin φ| := by
            change dist (r (Real.toNNReal ((s : ℝ) * Real.sin φ)))
              (r (Real.toNNReal ((t : ℝ) * Real.sin φ))) = _
            rw [r.dist_eq, Real.coe_toNNReal _ (mul_nonneg s.coe_nonneg hsin_nn),
              Real.coe_toNNReal _ (mul_nonneg t.coe_nonneg hsin_nn), ← sub_mul]
          rw [hr_dist, sq_abs] at hsq
          have htrig : ((s : ℝ) * Real.cos φ - (t : ℝ) * Real.cos φ) ^ 2 +
              (((s : ℝ) - (t : ℝ)) * Real.sin φ) ^ 2 = ((s : ℝ) - (t : ℝ)) ^ 2 := by
            have h1 := Real.sin_sq_add_cos_sq φ
            nlinarith
          rw [htrig, ← sq_abs ((s : ℝ) - (t : ℝ))] at hsq
          nlinarith [dist_nonneg (x := P_emb ((s : ℝ) * Real.cos φ)
            (r (Real.toNNReal ((s : ℝ) * Real.sin φ))))
            (y := P_emb ((t : ℝ) * Real.cos φ)
            (r (Real.toNNReal ((t : ℝ) * Real.sin φ)))), abs_nonneg ((s : ℝ) - (t : ℝ))] }
  -- Bound 1: `titsAngle (susp φ r₁) (susp φ r₂) ≤ titsAngle r₁ r₂`.
  have hsusp_r : ∀ (φ : ℝ) (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) (r₁ r₂ : GeodesicRay w₀),
      titsAngle (susp φ hφ0 hφpi r₁) (susp φ hφ0 hφpi r₂) ≤ titsAngle r₁ r₂ := by
    intro φ hφ0 hφpi r₁ r₂
    have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi
    have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
    have hrat : ∀ t : Set.Ioi (0 : ℝ),
        dist (susp φ hφ0 hφpi r₁ ⟨t.1, t.2.le⟩) (susp φ hφ0 hφpi r₂ ⟨t.1, t.2.le⟩) / (2 * t.1) ≤
          Real.sin (titsAngle r₁ r₂ / 2) := by
      intro t
      have ht : 0 < t.1 := t.2
      have hsq := hP_dist (t.1 * Real.cos φ) (t.1 * Real.cos φ)
        (r₁ (Real.toNNReal (t.1 * Real.sin φ)))
        (r₂ (Real.toNNReal (t.1 * Real.sin φ)))
      rw [sub_self, zero_pow two_ne_zero, zero_add] at hsq
      have hdeq : dist (susp φ hφ0 hφpi r₁ ⟨t.1, ht.le⟩) (susp φ hφ0 hφpi r₂ ⟨t.1, ht.le⟩) =
          dist (r₁ (Real.toNNReal (t.1 * Real.sin φ))) (r₂ (Real.toNNReal (t.1 * Real.sin φ))) := by
        change dist (P_emb (t.1 * Real.cos φ) (r₁ (Real.toNNReal (t.1 * Real.sin φ))))
          (P_emb (t.1 * Real.cos φ) (r₂ (Real.toNNReal (t.1 * Real.sin φ)))) =
          dist (r₁ (Real.toNNReal (t.1 * Real.sin φ))).1 (r₂ (Real.toNNReal (t.1 * Real.sin φ))).1
        nlinarith [dist_nonneg (x := P_emb (t.1 * Real.cos φ) (r₁ (Real.toNNReal (t.1 * Real.sin φ))))
          (y := P_emb (t.1 * Real.cos φ) (r₂ (Real.toNNReal (t.1 * Real.sin φ)))),
          dist_nonneg (x := (r₁ (Real.toNNReal (t.1 * Real.sin φ))).1)
          (y := (r₂ (Real.toNNReal (t.1 * Real.sin φ))).1)]
      rw [hdeq]
      have h1 := dist_rays_le_two_mul_sin_half_titsAngle r₁ r₂ (Real.toNNReal (t.1 * Real.sin φ))
      rw [Real.coe_toNNReal _ (mul_nonneg ht.le hsin_nn)] at h1
      have hsin_ang_nn : 0 ≤ Real.sin (titsAngle r₁ r₂ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [titsAngle_nonneg r₁ r₂])
          (by linarith [titsAngle_le_pi r₁ r₂, Real.pi_pos])
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * t.1)]
      calc dist (r₁ (Real.toNNReal (t.1 * Real.sin φ))) (r₂ (Real.toNNReal (t.1 * Real.sin φ)))
          ≤ 2 * (t.1 * Real.sin φ) * Real.sin (titsAngle r₁ r₂ / 2) := h1
        _ = (Real.sin (titsAngle r₁ r₂ / 2) * (2 * t.1)) * Real.sin φ := by ring
        _ ≤ Real.sin (titsAngle r₁ r₂ / 2) * (2 * t.1) * 1 :=
            mul_le_mul_of_nonneg_left hsin_le1 (by positivity)
        _ = Real.sin (titsAngle r₁ r₂ / 2) * (2 * t.1) := mul_one _
    unfold titsAngle
    have hsup : (⨆ t : Set.Ioi (0 : ℝ),
        dist (susp φ hφ0 hφpi r₁ ⟨t.1, t.2.le⟩) (susp φ hφ0 hφpi r₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤
        Real.sin (titsAngle r₁ r₂ / 2) := ciSup_le hrat
    have harc := Real.arcsin_le_arcsin hsup
    rw [Real.arcsin_sin (by linarith [titsAngle_nonneg r₁ r₂, Real.pi_pos])
      (by linarith [titsAngle_le_pi r₁ r₂])] at harc
    unfold titsAngle at harc
    linarith
  -- Bound 2: `titsAngle (susp φ₁ r) (susp φ₂ r) ≤ |φ₁ - φ₂|`.
  have hsusp_φ : ∀ (φ₁ φ₂ : ℝ) (h10 : 0 ≤ φ₁) (h1pi : φ₁ ≤ Real.pi)
      (h20 : 0 ≤ φ₂) (h2pi : φ₂ ≤ Real.pi) (r : GeodesicRay w₀),
      titsAngle (susp φ₁ h10 h1pi r) (susp φ₂ h20 h2pi r) ≤ |φ₁ - φ₂| := by
    intro φ₁ φ₂ h10 h1pi h20 h2pi r
    have hsin1 : 0 ≤ Real.sin φ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h10 h1pi
    have hsin2 : 0 ≤ Real.sin φ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h20 h2pi
    have habs_le : |φ₁ - φ₂| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsin_abs_nn : 0 ≤ Real.sin (|φ₁ - φ₂| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hrat : ∀ t : Set.Ioi (0 : ℝ),
        dist (susp φ₁ h10 h1pi r ⟨t.1, t.2.le⟩) (susp φ₂ h20 h2pi r ⟨t.1, t.2.le⟩) / (2 * t.1) =
          Real.sin (|φ₁ - φ₂| / 2) := by
      intro t
      have ht : 0 < t.1 := t.2
      have hsq := hP_dist (t.1 * Real.cos φ₁) (t.1 * Real.cos φ₂)
        (r (Real.toNNReal (t.1 * Real.sin φ₁)))
        (r (Real.toNNReal (t.1 * Real.sin φ₂)))
      have hr_dist : dist (r (Real.toNNReal (t.1 * Real.sin φ₁))).1
          (r (Real.toNNReal (t.1 * Real.sin φ₂))).1 = |t.1 * (Real.sin φ₁ - Real.sin φ₂)| := by
        change dist (r (Real.toNNReal (t.1 * Real.sin φ₁)))
          (r (Real.toNNReal (t.1 * Real.sin φ₂))) = _
        rw [r.dist_eq, Real.coe_toNNReal _ (mul_nonneg ht.le hsin1),
          Real.coe_toNNReal _ (mul_nonneg ht.le hsin2), ← mul_sub]
      rw [hr_dist, sq_abs] at hsq
      have htrig : (t.1 * Real.cos φ₁ - t.1 * Real.cos φ₂) ^ 2 +
          (t.1 * (Real.sin φ₁ - Real.sin φ₂)) ^ 2 =
          (2 * t.1 * Real.sin (|φ₁ - φ₂| / 2)) ^ 2 := by
        have hcs1 := Real.sin_sq_add_cos_sq φ₁
        have hcs2 := Real.sin_sq_add_cos_sq φ₂
        have hcos_sub := Real.cos_sub φ₁ φ₂
        have hcos_abs : Real.cos |φ₁ - φ₂| = Real.cos (φ₁ - φ₂) := Real.cos_abs (φ₁ - φ₂)
        have hcos2 : Real.cos |φ₁ - φ₂| = 1 - 2 * Real.sin (|φ₁ - φ₂| / 2) ^ 2 := by
          have h := Real.cos_two_mul' (|φ₁ - φ₂| / 2)
          have h2 := Real.sin_sq_add_cos_sq (|φ₁ - φ₂| / 2)
          rw [show 2 * (|φ₁ - φ₂| / 2) = |φ₁ - φ₂| by ring] at h
          linarith
        have hunit : (Real.cos φ₁ - Real.cos φ₂) ^ 2 + (Real.sin φ₁ - Real.sin φ₂) ^ 2 =
            4 * Real.sin (|φ₁ - φ₂| / 2) ^ 2 := by nlinarith
        calc (t.1 * Real.cos φ₁ - t.1 * Real.cos φ₂) ^ 2 + (t.1 * (Real.sin φ₁ - Real.sin φ₂)) ^ 2
            = t.1 ^ 2 * ((Real.cos φ₁ - Real.cos φ₂) ^ 2 + (Real.sin φ₁ - Real.sin φ₂) ^ 2) := by ring
          _ = t.1 ^ 2 * (4 * Real.sin (|φ₁ - φ₂| / 2) ^ 2) := by rw [hunit]
          _ = (2 * t.1 * Real.sin (|φ₁ - φ₂| / 2)) ^ 2 := by ring
      rw [htrig] at hsq
      have hd_eq : dist (susp φ₁ h10 h1pi r ⟨t.1, ht.le⟩) (susp φ₂ h20 h2pi r ⟨t.1, ht.le⟩) =
          2 * t.1 * Real.sin (|φ₁ - φ₂| / 2) := by
        change dist (P_emb (t.1 * Real.cos φ₁) (r (Real.toNNReal (t.1 * Real.sin φ₁))))
          (P_emb (t.1 * Real.cos φ₂) (r (Real.toNNReal (t.1 * Real.sin φ₂)))) = _
        nlinarith [dist_nonneg (x := P_emb (t.1 * Real.cos φ₁) (r (Real.toNNReal (t.1 * Real.sin φ₁))))
          (y := P_emb (t.1 * Real.cos φ₂) (r (Real.toNNReal (t.1 * Real.sin φ₂)))),
          show 0 ≤ 2 * t.1 * Real.sin (|φ₁ - φ₂| / 2) by positivity]
      rw [hd_eq]
      field_simp [ht.ne']
    unfold titsAngle
    simp_rw [hrat]
    rw [ciSup_const, Real.arcsin_sin (by linarith [abs_nonneg (φ₁ - φ₂), Real.pi_pos])
      (by linarith)]
    linarith
  -- Embed the compact square `Q = [π/4, 3π/4] × [0, α]` into `(TitsPt o_X, titsAngle)`.
  let _ := titsPtMetricSpace o_X hinputs hcat
  let Q := Set.Icc (Real.pi / 4) (3 * Real.pi / 4) × Set.Icc (0 : ℝ) α
  let F : Q → TitsPt o_X := fun x =>
    ⟨susp x.1.1 (by linarith [x.1.2.1, Real.pi_pos]) (by linarith [x.1.2.2, Real.pi_pos]) (γ x.2.1)⟩
  have hF_lip : ∀ x y : Q, dist (F x) (F y) ≤ |x.1.1 - y.1.1| + |x.2.1 - y.2.1| := by
    intro x y
    have htri := titsAngle_triangle hinputs hcat (F x).val
      (susp x.1.1 (by linarith [x.1.2.1, Real.pi_pos]) (by linarith [x.1.2.2, Real.pi_pos]) (γ y.2.1))
      (F y).val
    have h1 := hsusp_r x.1.1 (by linarith [x.1.2.1, Real.pi_pos]) (by linarith [x.1.2.2, Real.pi_pos])
      (γ x.2.1) (γ y.2.1)
    have h2 := hsusp_φ x.1.1 y.1.1
      (by linarith [x.1.2.1, Real.pi_pos]) (by linarith [x.1.2.2, Real.pi_pos])
      (by linarith [y.1.2.1, Real.pi_pos]) (by linarith [y.1.2.2, Real.pi_pos]) (γ y.2.1)
    have hγ_ang : titsAngle (γ x.2.1) (γ y.2.1) ≤ |x.2.1 - y.2.1| :=
      titsAngle_le_of_isTitsGeodesic hinputs hcatW hγ x.2.2 y.2.2
    change titsAngle (F x).val (F y).val ≤ _
    linarith
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / 2, by linarith, fun y hy => ?_⟩
    have h1 : |x.1.1 - y.1.1| < ε / 2 := by
      have := (Prod.dist_eq (x := y) (y := x)).symm ▸ hy
      rw [max_lt_iff] at this
      simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using this.1
    have h2 : |x.2.1 - y.2.1| < ε / 2 := by
      have := (Prod.dist_eq (x := y) (y := x)).symm ▸ hy
      rw [max_lt_iff] at this
      simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using this.2
    rw [dist_comm]
    linarith [hF_lip x y]
  have hF_inj : Function.Injective F := by
    intro x y hxy
    have hray : (F x).val = (F y).val := congrArg TitsPt.val hxy
    have h1 := congrArg (fun ξ : GeodesicRay o_X => ξ 1) hray
    have hsq := hP_dist (1 * Real.cos x.1.1) (1 * Real.cos y.1.1)
      (γ x.2.1 (Real.toNNReal (1 * Real.sin x.1.1)))
      (γ y.2.1 (Real.toNNReal (1 * Real.sin y.1.1)))
    change P_emb ((1 : NNReal) * Real.cos x.1.1) (γ x.2.1 (Real.toNNReal ((1 : NNReal) * Real.sin x.1.1))) =
      P_emb ((1 : NNReal) * Real.cos y.1.1) (γ y.2.1 (Real.toNNReal ((1 : NNReal) * Real.sin y.1.1))) at h1
    simp only [NNReal.coe_one] at h1
    rw [h1, dist_self, zero_pow two_ne_zero] at hsq
    have hcos_eq : Real.cos x.1.1 = Real.cos y.1.1 := by
      nlinarith [sq_nonneg (1 * Real.cos x.1.1 - 1 * Real.cos y.1.1),
        sq_nonneg (dist (γ x.2.1 (Real.toNNReal (1 * Real.sin x.1.1))).1
          (γ y.2.1 (Real.toNNReal (1 * Real.sin y.1.1))).1)]
    have hφ_eq : x.1.1 = y.1.1 :=
      Real.injOn_cos ⟨by linarith [x.1.2.1, Real.pi_pos], by linarith [x.1.2.2, Real.pi_pos]⟩
        ⟨by linarith [y.1.2.1, Real.pi_pos], by linarith [y.1.2.2, Real.pi_pos]⟩ hcos_eq
    have hsin_pos : 0 < Real.sin x.1.1 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [x.1.2.1, Real.pi_pos]) (by linarith [x.1.2.2, Real.pi_pos])
    have hγ_eq : γ x.2.1 = γ y.2.1 := by
      ext t
      let s : NNReal := ⟨(t : ℝ) / Real.sin x.1.1, div_nonneg t.2 hsin_pos.le⟩
      have ht_eval := congrArg (fun ξ : GeodesicRay o_X => ξ s) hray
      change P_emb ((s : ℝ) * Real.cos x.1.1) (γ x.2.1 (Real.toNNReal ((s : ℝ) * Real.sin x.1.1))) =
        P_emb ((s : ℝ) * Real.cos y.1.1) (γ y.2.1 (Real.toNNReal ((s : ℝ) * Real.sin y.1.1))) at ht_eval
      rw [← hφ_eq] at ht_eval
      have hsq' := hP_dist ((s : ℝ) * Real.cos x.1.1) ((s : ℝ) * Real.cos x.1.1)
        (γ x.2.1 (Real.toNNReal ((s : ℝ) * Real.sin x.1.1)))
        (γ y.2.1 (Real.toNNReal ((s : ℝ) * Real.sin x.1.1)))
      rw [ht_eval, dist_self, sub_self, zero_pow two_ne_zero, zero_add] at hsq'
      have hd0 : dist (γ x.2.1 (Real.toNNReal ((s : ℝ) * Real.sin x.1.1))).1
          (γ y.2.1 (Real.toNNReal ((s : ℝ) * Real.sin x.1.1))).1 = 0 :=
        sq_eq_zero_iff.mp hsq'.symm
      have harg : Real.toNNReal ((s : ℝ) * Real.sin x.1.1) = t := by
        ext; change (Real.toNNReal ((t : ℝ) / Real.sin x.1.1 * Real.sin x.1.1) : ℝ) = (t : ℝ)
        rw [div_mul_cancel₀ _ hsin_pos.ne', Real.coe_toNNReal _ t.coe_nonneg]
      rw [harg] at hd0
      exact congrArg Subtype.val (dist_eq_zero.mp (show dist (γ x.2.1 t) (γ y.2.1 t) = 0 from hd0))
    have hs_eq : x.2.1 = y.2.1 := by
      have hd : titsAngle (γ x.2.1) (γ y.2.1) = |x.2.1 - y.2.1| :=
        titsAngle_eq_of_isTitsGeodesic hinputs hcatW hγ x.2.2 y.2.2
          (abs_le.mpr ⟨by linarith [x.2.2.1, y.2.2.2], by linarith [x.2.2.2, y.2.2.1]⟩)
      rw [hγ_eq, titsAngle_self] at hd
      exact sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
    exact Prod.ext (Subtype.ext hφ_eq) (Subtype.ext hs_eq)
  -- `K = Set.range F` is compact of covering dim `≤ 1`, homeomorphic to `Q` (hence contractible
  -- and containing an embedded `SphereVec 2`), contradicting `topology_dim_theory.1`.
  let K : Set (TitsPt o_X) := Set.range F
  have hK_comp : IsCompact K := isCompact_range hF_cont
  have hK_dim : HasCoveringDimLE K 1 := hasCoveringDimLE_titsPt o_X hinputs hcat hcoc hrank K hK_comp
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let F_equiv : Q ≃ K := Equiv.ofBijective (fun x => ⟨F x, ⟨x, rfl⟩⟩)
    ⟨fun x y h => hF_inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
  let F_homeo : Q ≃ₜ K := Continuous.homeoOfEquivCompactToT2 (f := F_equiv) (hF_cont.subtype_mk _)
  -- Contraction of `Q` to `(π/2, 0)` transported to `K`.
  let q₀ : Q := (⟨Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨0, le_rfl, hα_pos.le⟩)
  let H_Q : Set.Icc (0 : ℝ) 1 × Q → Q := fun p =>
    (⟨(1 - p.1.1) * p.2.1.1 + p.1.1 * (Real.pi / 2),
      by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.1, Real.pi_pos],
      by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2, Real.pi_pos]⟩,
     ⟨(1 - p.1.1) * p.2.2.1,
      mul_nonneg (by linarith [p.1.2.2]) p.2.2.2.1,
      by nlinarith [p.1.2.1, p.1.2.2, p.2.2.2.1, p.2.2.2.2]⟩)
  have hHQ_cont : Continuous H_Q := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    · refine Continuous.subtype_mk ?_ _
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hK_contr : ∃ (H : Set.Icc (0 : ℝ) 1 × K → K) (k₀ : K),
      Continuous H ∧ (∀ x : K, H (⟨0, le_rfl, zero_le_one⟩, x) = x) ∧
      (∀ x : K, H (⟨1, zero_le_one, le_rfl⟩, x) = k₀) := by
    refine ⟨fun p => F_homeo (H_Q (p.1, F_homeo.symm p.2)), F_homeo q₀,
      F_homeo.continuous.comp (hHQ_cont.comp (continuous_fst.prodMk
        (F_homeo.continuous_symm.comp continuous_snd))),
      fun x => ?_, fun x => ?_⟩
    · dsimp only
      have h0 : H_Q (⟨0, le_rfl, zero_le_one⟩, F_homeo.symm x) = F_homeo.symm x := by
        ext <;> simp [H_Q]
      rw [h0, F_homeo.apply_symm_apply]
    · dsimp only
      have h1 : H_Q (⟨1, zero_le_one, le_rfl⟩, F_homeo.symm x) = q₀ := by
        ext <;> simp [H_Q, q₀]
      rw [h1]
  -- Continuous embedding `SphereVec 2 → Q → K`.
  have hv_bound : ∀ (v : SphereVec 2) (i : Fin 2), |v.1 i| ≤ 1 := fun v i => by
    have h1 := PiLp.norm_apply_le v.1 i
    rw [v.2, Real.norm_eq_abs] at h1
    exact h1
  let embQ : SphereVec 2 → Q := fun v =>
    (⟨Real.pi / 2 + (Real.pi / 4) * v.1 0,
      by have := (abs_le.mp (hv_bound v 0)).1; nlinarith [Real.pi_pos],
      by have := (abs_le.mp (hv_bound v 0)).2; nlinarith [Real.pi_pos]⟩,
     ⟨α / 2 + (α / 2) * v.1 1,
      by have := (abs_le.mp (hv_bound v 1)).1; nlinarith [hα_pos],
      by have := (abs_le.mp (hv_bound v 1)).2; nlinarith [hα_pos]⟩)
  have hembQ_cont : Continuous embQ := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val))
    · refine Continuous.subtype_mk ?_ _
      exact continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
  have hembQ_inj : Function.Injective embQ := by
    intro u v huv
    have h0 : u.1 0 = v.1 0 := by
      have h := congrArg (fun p : Q => p.1.1) huv
      dsimp [embQ] at h
      nlinarith [Real.pi_pos]
    have h1 : u.1 1 = v.1 1 := by
      have h := congrArg (fun p : Q => p.2.1) huv
      dsimp [embQ] at h
      nlinarith [hα_pos]
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
  exact hinputs.topology_dim_theory.1 K hK_dim hK_contr
    ⟨F_homeo ∘ embQ, F_homeo.continuous.comp hembQ_cont, F_homeo.injective.comp hembQ_inj⟩

/-- Helper: transport a `CountableProb` along a group isomorphism `e : H ≃* H'`. -/
private def mapCountableProb {H H' : Type*} [Group H] [Group H']
    (e : H ≃* H') (μ : CountableProb H) : CountableProb H' where
  weight g := μ.weight (e.symm g)
  nonneg g := μ.nonneg (e.symm g)
  summable := (e.symm.summable_iff (f := μ.weight)).mpr μ.summable
  tsum_eq_one := by
    change ∑' g : H', μ.weight (e.symm.toEquiv g) = 1
    rw [e.symm.toEquiv.tsum_eq μ.weight]
    exact μ.tsum_eq_one

/-- **Lemma 2.3 (`lem:rt_fixed`, random-walk version)**: If a finitely generated subgroup `H ≤ Γ`
admits a symmetric generating finite-first-moment random walk with positive linear drift on `X`
(where `Γ ↷ X` is geometric and `HasFlatRankLE X 2`) and fixes a point of `∂X`, then `H`
contains `F₂`. -/
theorem lemma_rt_fixed_of_drift {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs)
    (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) (hfg : Group.FG H) (o : X)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o) (hdrift : HasPositiveLinearDrift μ o)
    (hfix : FixesBoundaryPoint H o) :
    ContainsFreeSubgroup2 H := by
  have hcat : IsCAT0 X := hact.1
  have hiso_Γ : ∀ g : Γ, Isometry (fun x : X => g • x) := hact.2.1
  have hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X :=
    ⟨Γ, inferInstance, inferInstance, hiso_Γ, hact.2.2.2⟩
  obtain ⟨r₀, hr₀_fix⟩ := hfix
  have hr₀_fix_Γ : ∀ h : H, BoundaryFixes h.1 r₀ := fun h => hr₀_fix h
  -- Step 1: Stabilize a geodesic line `σ` for a conjugate `H' = γ H γ⁻¹`.
  obtain ⟨γ, g, t, σ, _, ht_top, hg_conj, hσ_line, hσ_unif⟩ :=
    parallel_set_stabilization hact H hfg r₀ hr₀_fix_Γ
  let conjAut : Γ ≃* Γ := MulAut.conj γ
  let H' : Subgroup Γ := H.map conjAut.toMonoidHom
  let e : H ≃* H' := Subgroup.equivMapOfInjective H conjAut.toMonoidHom conjAut.injective
  have he_val : ∀ h : H, (e h).1 = γ * h.1 * γ⁻¹ := fun _ => rfl
  -- Construct ideal endpoints `η, η' : GeodesicRay o` of `σ`.
  let σ_pos : GeodesicRay (σ 0) :=
    ⟨fun s => σ (s : ℝ), rfl, fun s t => hσ_line (s : ℝ) (t : ℝ)⟩
  let σ_neg : GeodesicRay (σ 0) :=
    ⟨fun s => σ (-(s : ℝ)), by simp, fun s t => by
      rw [hσ_line (-(s : ℝ)) (-(t : ℝ)), show -(s : ℝ) - -(t : ℝ) = -((s : ℝ) - (t : ℝ)) by ring, abs_neg]⟩
  obtain ⟨η, hη⟩ := exists_asymptotic_ray_basepoint hcat (σ 0) o σ_pos
  obtain ⟨η', hη'⟩ := exists_asymptotic_ray_basepoint hcat (σ 0) o σ_neg
  have hσ_ends : LineHasEndpoints σ η η' :=
    ⟨⟨dist o (σ 0), fun s => by rw [dist_comm]; exact hη s⟩,
     ⟨dist o (σ 0), fun s => by rw [dist_comm]; exact hη' s⟩⟩
  -- Every `h' ∈ H'` fixes both `η` and `η'`.
  have hH'_fix : ∀ h' : H', BoundaryFixes h' η ∧ BoundaryFixes h' η' := by
    intro h'
    obtain ⟨h, rfl⟩ := e.surjective h'
    obtain ⟨C, hC⟩ := hr₀_fix_Γ h
    have hσ_bdd : ∀ s : ℝ, dist (σ s) ((e h).1 • σ s) ≤ C := by
      intro s
      have hlim_l : Tendsto (fun n : ℕ =>
          dist (g n • r₀ (Real.toNNReal (t n + s))) ((e h).1 • (g n • r₀ (Real.toNNReal (t n + s)))))
          atTop (nhds (dist (σ s) ((e h).1 • σ s))) := by
        have hpt : Tendsto (fun n : ℕ => g n • r₀ (Real.toNNReal (t n + s))) atTop (nhds (σ s)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := hσ_unif |s| ε hε
          refine ⟨N, fun n hn => ?_⟩
          have hs_mem : s ∈ Set.Icc (-|s|) |s| := ⟨neg_abs_le s, le_abs_self s⟩
          obtain ⟨hnn, hdist⟩ := hN n hn s hs_mem
          have heq : Real.toNNReal (t n + s) = ⟨t n + s, hnn⟩ := by
            ext; exact Real.coe_toNNReal _ hnn
          rw [heq]; exact hdist hnn
        exact hpt.dist ((hiso_Γ (e h).1).continuous.continuousAt.tendsto.comp hpt)
      refine le_of_tendsto hlim_l ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp ht_top |s|)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : (e h).1 • (g n • r₀ (Real.toNNReal (t n + s))) =
          g n • (h.1 • r₀ (Real.toNNReal (t n + s))) := by
        rw [he_val, ← hg_conj n h, ← mul_smul, ← mul_smul]
        congr 1; group
      rw [h1, (hiso_Γ (g n)).dist_eq]
      exact hC (Real.toNNReal (t n + s))
    have hB1 : BoundaryFixes (e h) η := by
      refine ⟨2 * dist o (σ 0) + C, fun s => ?_⟩
      have t1 := dist_triangle (η s) (σ (s : ℝ)) ((e h).1 • η s)
      have t2 := dist_triangle (σ (s : ℝ)) ((e h).1 • σ (s : ℝ)) ((e h).1 • η s)
      have hd3 : dist ((e h).1 • σ (s : ℝ)) ((e h).1 • η s) = dist (σ (s : ℝ)) (η s) :=
        (hiso_Γ (e h).1).dist_eq _ _
      have hd1 : dist (η s) (σ (s : ℝ)) ≤ dist o (σ 0) := hη s
      have hd2 : dist (σ (s : ℝ)) (η s) ≤ dist o (σ 0) := by rw [dist_comm]; exact hd1
      change dist (η s) ((e h).1 • η s) ≤ _
      linarith [hσ_bdd (s : ℝ)]
    have hB2 : BoundaryFixes (e h) η' := by
      refine ⟨2 * dist o (σ 0) + C, fun s => ?_⟩
      have t1 := dist_triangle (η' s) (σ (-(s : ℝ))) ((e h).1 • η' s)
      have t2 := dist_triangle (σ (-(s : ℝ))) ((e h).1 • σ (-(s : ℝ))) ((e h).1 • η' s)
      have hd3 : dist ((e h).1 • σ (-(s : ℝ))) ((e h).1 • η' s) = dist (σ (-(s : ℝ))) (η' s) :=
        (hiso_Γ (e h).1).dist_eq _ _
      have hd1 : dist (η' s) (σ (-(s : ℝ))) ≤ dist o (σ 0) := hη' s
      have hd2 : dist (σ (-(s : ℝ))) (η' s) ≤ dist o (σ 0) := by rw [dist_comm]; exact hd1
      change dist (η' s) ((e h).1 • η' s) ≤ _
      linarith [hσ_bdd (-(s : ℝ))]
    exact ⟨hB1, hB2⟩
  -- Step 2: Parallel-set splitting `P(σ) ≅ ℝ × W` for `H'`.
  have hiso_H' : ∀ h' : H', Isometry (fun x : X => h' • x) := fun h' => hiso_Γ h'.1
  obtain ⟨W, w₀_val, hw₀, P_emb, β, actW, hW_conv, hP_zero, _, hP_dist, hP_equiv, _, _, _⟩ :=
    hinputs.parallel_inputs.bh99_cm15_line_split X H' o σ η η' hcat hiso_H' hσ_line hσ_ends hH'_fix
  let w₀ : W := ⟨w₀_val, hw₀⟩
  -- Step 3: Transport `μ` to `H'`, preserve positive drift, then project to `W`.
  have _ : Countable H := countable_of_fg hfg
  have _ : Countable H' := Countable.of_equiv H e.toEquiv
  let μ' : CountableProb H' := mapCountableProb e μ
  have hsym' : μ'.IsSymmetric := fun g => by
    change μ.weight (e.symm g⁻¹) = μ.weight (e.symm g)
    rw [map_inv, hsym]
  have hgen' : μ'.IsGenerating := by
    rw [CountableProb.IsGenerating, eq_top_iff]
    intro g _
    have hmem : e.symm g ∈ Subgroup.closure μ.supp := by
      rw [hgen]; exact Subgroup.mem_top _
    have hmap := Subgroup.mem_map_of_mem e.toMonoidHom hmem
    rw [MonoidHom.map_closure] at hmap
    have hsub : (e.toMonoidHom '' μ.supp) ⊆ μ'.supp := by
      rintro _ ⟨a, ha, rfl⟩
      change 0 < μ.weight (e.symm (e a))
      rw [e.symm_apply_apply]
      exact ha
    have heq : e.toMonoidHom (e.symm g) = g := e.apply_symm_apply g
    rw [heq] at hmap
    exact Subgroup.closure_mono hsub hmap
  have hdist_conj : ∀ h : H, dist (γ • o) ((e h) • (γ • o)) = dist o (h • o) := fun h => by
    change dist (γ • o) ((γ * h.1 * γ⁻¹) • (γ • o)) = dist o (h.1 • o)
    have h1 : (γ * h.1 * γ⁻¹) • (γ • o) = γ • (h.1 • o) := by
      rw [mul_smul, mul_smul, inv_smul_smul]
    rw [h1, (hiso_Γ γ).dist_eq]
  have hmom_γo : μ'.HasFiniteFirstMoment (γ • o) := by
    change Summable (fun g : H' => μ.weight (e.symm g) * dist (γ • o) (g • (γ • o)))
    rw [← e.toEquiv.summable_iff]
    have hfn : (fun g : H' => μ.weight (e.symm g) * dist (γ • o) (g • (γ • o))) ∘ e.toEquiv =
        (fun h : H => μ.weight h * dist o (h • o)) := by
      ext h; simp [hdist_conj h]
    rw [hfn]
    exact hmom
  have hmom' : μ'.HasFiniteFirstMoment o :=
    hasFiniteFirstMoment_change_basepoint hiso_H' μ' (γ • o) o hmom_γo
  rcases hdrift with ⟨ℓ, hℓ, hlin⟩
  have hlin_γo : HasLinearDrift μ' (γ • o) ℓ := by
    have hwalk_eq : ∀ n : ℕ, walkExpectedDist μ' (γ • o) n = walkExpectedDist μ o n := by
      intro n
      let _ : MeasurableSpace H := ⊤
      let _ : MeasurableSpace H' := ⊤
      let φ : (ℤ → H) → (ℤ → H') := fun ω k => e (ω k)
      have hφ_meas : Measurable φ := Measurable.of_eval fun k =>
        (measurable_from_top (f := (e : H → H'))).comp (measurable_pi_apply k)
      have hmap_coord : μ.toMeasure.map e = μ'.toMeasure := by
        refine Measure.ext fun s _ => ?_
        rw [Measure.map_apply measurable_from_top MeasurableSet.of_discrete]
        change μ.toPMF.toMeasure (e ⁻¹' s) = μ'.toPMF.toMeasure s
        rw [PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum]
        rw [← e.toEquiv.tsum_eq]
        refine tsum_congr fun h => ?_
        by_cases hh : e h ∈ s
        · have hh' : e.toEquiv h ∈ s := hh
          simp only [Set.mem_preimage, hh, hh', Set.indicator_of_mem, CountableProb.toPMF, μ', mapCountableProb]
          change ENNReal.ofReal (μ.weight h) = ENNReal.ofReal (μ.weight (e.symm (e h)))
          rw [e.symm_apply_apply]
        · simp [hh]
      have hφ_mp : MeasurePreserving φ (walkSpaceMeasure μ) (walkSpaceMeasure μ') := by
        refine ⟨hφ_meas, ?_⟩
        dsimp [walkSpaceMeasure]
        have h := Measure.infinitePi_map_pi (μ := fun _ : ℤ => μ.toMeasure)
          (f := fun (_ : ℤ) (g : H) => e g) (fun _ => measurable_from_top)
        rw [h]
        congr 1; funext _; exact hmap_coord
      dsimp [walkExpectedDist]
      have hmeas_int : Measurable (fun ω : ℤ → H' => dist (γ • o) (walkPos ω n • (γ • o))) :=
        (measurable_from_top (f := fun g : H' => dist (γ • o) (g • (γ • o)))).comp (measurable_walkPos n)
      rw [← hφ_mp.map_eq, integral_map hφ_meas.aemeasurable hmeas_int.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have hwp : ∀ m : ℕ, walkPos (φ ω) m = e (walkPos ω m) := fun m => by
        induction m with
        | zero => simp [walkPos]
        | succ k ih =>
          rw [walkPos, walkPos, ih, map_mul]
      dsimp only
      rw [hwp n, hdist_conj]
    simpa [HasLinearDrift, hwalk_eq] using hlin
  have hlin' : HasLinearDrift μ' o ℓ :=
    hasLinearDrift_change_basepoint hiso_H' μ' (γ • o) o hmom_γo ℓ hlin_γo
  obtain ⟨hisoW, hmomW, hlinW⟩ :=
    lemma_stabilize_drift_eq o hiso_H' μ' hsym' hmom' ℓ hlin' W w₀ P_emb β actW
      hP_zero hP_dist hP_equiv
  -- Step 4: `∂_T W` is discrete by `titsAngle_eq_pi_of_parallel_factor`, so `H'` contains `F₂`.
  have _ : ProperSpace W := isClosedConvex_properSpace hW_conv
  have hcatW : IsCAT0 W := isClosedConvex_isCAT0 hcat hW_conv
  have hdiscW : ∀ p q : GeodesicRay w₀, p ≠ q → titsAngle p q = Real.pi :=
    titsAngle_eq_pi_of_parallel_factor hinputs hcat hcoc hrank W hW_conv w₀ P_emb hP_zero hP_dist
  let _ : MulAction H' W := actW
  let rwW := randomWalkHittingData hinputs.rw_inputs hcatW hisoW w₀ μ' ℓ hsym' hgen' hmomW hℓ hlinW
  obtain ⟨f, hf⟩ := containsFreeSubgroup2_of_discrete_tits rwW hdiscW
  exact ⟨e.symm.toMonoidHom.comp f, e.symm.injective.comp hf⟩

/-- **Lemma 2.3 (`lem:rt_fixed`)**: If a finitely generated nonamenable subgroup `H ≤ Γ`
(acting geometrically on a proper CAT(0) space `X` of flat rank `≤ 2`) fixes a point of `∂X`,
then `H` contains `F₂`. -/
theorem lemma_rt_fixed {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs)
    (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) (hfg : Group.FG H) (hnonam : ¬ IsAmenableGroup H) (o : X)
    (hfix : FixesBoundaryPoint H o) :
    ContainsFreeSubgroup2 H := by
  obtain ⟨μ, hsym, hgen, hfin, h1, hunif, hmom⟩ := exists_uniform_finset_prob hfg
  have hdrift := hinputs.kesten_pos_drift Γ X hact H o μ hfg hnonam hsym hgen hfin h1 hunif
  exact lemma_rt_fixed_of_drift hinputs hact hrank H hfg o μ hsym hgen (hmom o) hdrift hfix

end LemmaRTFixed

/-! ### Section 3: `lem:rt_tripod`, Concatenation, and Tripod Midpoint Identity -/

section LemmaRTTripod

/-- **Lemma 2.4 (`lem:rt_tripod`, tripod theorem)**: In a proper cocompact CAT(0) space `X` of
flat rank `≤ 2`, every geodesic triangle `(a, b, c)` in `∂_T X` of perimeter `< 2π` is a tripod:
there exists a center `m ∈ ∂X` lying on all three sides. -/
theorem lemma_rt_tripod {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs)
    (hcat : IsCAT0 X)
    (hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X)
    (hrank : HasFlatRankLE X 2)
    (a b c : GeodesicRay o)
    (hperim : titsAngle a b + titsAngle b c + titsAngle c a < 2 * Real.pi) :
    ∃ m : GeodesicRay o,
      titsAngle a b = titsAngle a m + titsAngle m b ∧
      titsAngle b c = titsAngle b m + titsAngle m c ∧
      titsAngle c a = titsAngle c m + titsAngle m a := by
  have hcat1 := hinputs.bh99_cat1_tits o hcat
  have hgeod := hcat1.2.2.2.2.2.2.2.1
  have hcont_geod := hcat1.2.2.2.2.2.2.2.2.1
  have hab_lt : titsAngle a b < Real.pi := by
    have htri := titsAngle_triangle hinputs hcat a c b
    rw [titsAngle_symm a c, titsAngle_symm c b] at htri; linarith
  have hbc_lt : titsAngle b c < Real.pi := by
    have htri := titsAngle_triangle hinputs hcat b a c
    rw [titsAngle_symm b a, titsAngle_symm a c] at htri; linarith
  have hac_lt : titsAngle a c < Real.pi := by
    have htri := titsAngle_triangle hinputs hcat a b c
    rw [titsAngle_symm c a] at hperim; linarith
  set Lab := titsAngle a b
  set Lbc := titsAngle b c
  set Lac := titsAngle a c
  obtain ⟨γab, hγab, _⟩ := hgeod a b hab_lt
  obtain ⟨γbc, hγbc, _⟩ := hgeod b c hbc_lt
  obtain ⟨γac, hγac, _⟩ := hgeod a c hac_lt
  let _ := titsPtMetricSpace o hinputs hcat
  have hγab_iso : ∀ s ∈ Set.Icc (0 : ℝ) Lab, ∀ t ∈ Set.Icc (0 : ℝ) Lab,
      titsAngle (γab s) (γab t) = |s - t| := fun s hs t ht =>
    titsAngle_eq_of_isTitsGeodesic hinputs hcat hγab hs ht
      (abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)
  have hγbc_iso : ∀ s ∈ Set.Icc (0 : ℝ) Lbc, ∀ t ∈ Set.Icc (0 : ℝ) Lbc,
      titsAngle (γbc s) (γbc t) = |s - t| := fun s hs t ht =>
    titsAngle_eq_of_isTitsGeodesic hinputs hcat hγbc hs ht
      (abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)
  have hγac_iso : ∀ s ∈ Set.Icc (0 : ℝ) Lac, ∀ t ∈ Set.Icc (0 : ℝ) Lac,
      titsAngle (γac s) (γac t) = |s - t| := fun s hs t ht =>
    titsAngle_eq_of_isTitsGeodesic hinputs hcat hγac hs ht
      (abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)
  have hγ_cont : ∀ {p q : GeodesicRay o} {L : ℝ} {γ : ℝ → GeodesicRay o},
      IsTitsGeodesic p q L γ → L < Real.pi →
      ContinuousOn (fun t => (⟨γ t⟩ : TitsPt o)) (Set.Icc (0 : ℝ) L) := by
    intro p q L γ hγ hL
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε, hε, fun t ht hst => ?_⟩
    change titsAngle (γ t) (γ s) < ε
    rw [titsAngle_eq_of_isTitsGeodesic hinputs hcat hγ ht hs
      (abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩)]
    simpa [Real.dist_eq] using hst
  -- Helper: any point `m` lying on all three sides gives the tripod conclusion.
  have hdone_of_common : ∀ (m : GeodesicRay o),
      m ∈ γab '' Set.Icc (0 : ℝ) Lab → m ∈ γbc '' Set.Icc (0 : ℝ) Lbc →
      m ∈ γac '' Set.Icc (0 : ℝ) Lac →
      ∃ m' : GeodesicRay o,
        titsAngle a b = titsAngle a m' + titsAngle m' b ∧
        titsAngle b c = titsAngle b m' + titsAngle m' c ∧
        titsAngle c a = titsAngle c m' + titsAngle m' a := by
    rintro m ⟨t1, ht1, rfl⟩ ⟨t2, ht2, h2⟩ ⟨t3, ht3, h3⟩
    refine ⟨γab t1, ?_, ?_, ?_⟩
    · have ha1 : titsAngle a (γab t1) = t1 := by
        rw [← hγab.2.1, hγab_iso 0 ⟨le_rfl, hγab.1⟩ t1 ht1, zero_sub, abs_neg, abs_of_nonneg ht1.1]
      have hb1 : titsAngle (γab t1) b = Lab - t1 := by
        rw [← hγab.2.2.1, hγab_iso t1 ht1 Lab ⟨hγab.1, le_rfl⟩, abs_of_nonpos (by linarith [ht1.2])]
        ring
      linarith
    · rw [← h2]
      have hb2 : titsAngle b (γbc t2) = t2 := by
        rw [← hγbc.2.1, hγbc_iso 0 ⟨le_rfl, hγbc.1⟩ t2 ht2, zero_sub, abs_neg, abs_of_nonneg ht2.1]
      have hc2 : titsAngle (γbc t2) c = Lbc - t2 := by
        rw [← hγbc.2.2.1, hγbc_iso t2 ht2 Lbc ⟨hγbc.1, le_rfl⟩, abs_of_nonpos (by linarith [ht2.2])]
        ring
      linarith
    · rw [← h3, titsAngle_symm c a, titsAngle_symm c (γac t3), titsAngle_symm (γac t3) a]
      have ha3 : titsAngle a (γac t3) = t3 := by
        rw [← hγac.2.1, hγac_iso 0 ⟨le_rfl, hγac.1⟩ t3 ht3, zero_sub, abs_neg, abs_of_nonneg ht3.1]
      have hc3 : titsAngle (γac t3) c = Lac - t3 := by
        rw [← hγac.2.2.1, hγac_iso t3 ht3 Lac ⟨hγac.1, le_rfl⟩, abs_of_nonpos (by linarith [ht3.2])]
        ring
      linarith
  -- Step 1: `s_u = last common time of γab and γac`.
  let K_u : Set ℝ := Set.Icc (0 : ℝ) Lab ∩ (fun t => (⟨γab t⟩ : TitsPt o)) ⁻¹'
    ((fun t => (⟨γac t⟩ : TitsPt o)) '' Set.Icc (0 : ℝ) Lac)
  have hKu_cl : IsClosed K_u :=
    (hγ_cont hγab hab_lt).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (hγ_cont hγac hac_lt)).isClosed
  have h0Ku : (0 : ℝ) ∈ K_u :=
    ⟨⟨le_rfl, hγab.1⟩, 0, ⟨le_rfl, hγac.1⟩, congrArg TitsPt.mk (by rw [hγac.2.1, hγab.2.1])⟩
  let su : ℝ := sSup K_u
  have hsu_mem : su ∈ K_u := hKu_cl.csSup_mem ⟨0, h0Ku⟩ ⟨Lab, fun _ ht => ht.1.2⟩
  rcases hsu_mem.2 with ⟨su', hsu'_Icc, hsu'_eq⟩
  have hsu'_val : su' = su := by
    have heq : γac su' = γab su := congrArg TitsPt.val hsu'_eq
    have h1 : titsAngle a (γab su) = su := by
      rw [← hγab.2.1, hγab_iso 0 ⟨le_rfl, hγab.1⟩ su hsu_mem.1, zero_sub, abs_neg,
        abs_of_nonneg hsu_mem.1.1]
    have h2 : titsAngle a (γac su') = su' := by
      rw [← hγac.2.1, hγac_iso 0 ⟨le_rfl, hγac.1⟩ su' hsu'_Icc, zero_sub, abs_neg,
        abs_of_nonneg hsu'_Icc.1]
    rw [heq] at h2; linarith
  have hsu_ac_Icc : su ∈ Set.Icc (0 : ℝ) Lac := hsu'_val ▸ hsu'_Icc
  have hsu_eq : γac su = γab su := by
    have heq : γac su' = γab su := congrArg TitsPt.val hsu'_eq
    rwa [hsu'_val] at heq
  -- Step 2: `s_v = first time ≥ su where γab meets γbc`.
  let K_v : Set ℝ := Set.Icc su Lab ∩ (fun t => (⟨γab t⟩ : TitsPt o)) ⁻¹'
    ((fun t => (⟨γbc t⟩ : TitsPt o)) '' Set.Icc (0 : ℝ) Lbc)
  have hKv_cl : IsClosed K_v :=
    ((hγ_cont hγab hab_lt).mono fun _ ht => ⟨le_trans hsu_mem.1.1 ht.1, ht.2⟩).preimage_isClosed_of_isClosed
      isClosed_Icc (isCompact_Icc.image_of_continuousOn (hγ_cont hγbc hbc_lt)).isClosed
  have hLabKv : Lab ∈ K_v :=
    ⟨⟨hsu_mem.1.2, le_rfl⟩, 0, ⟨le_rfl, hγbc.1⟩, congrArg TitsPt.mk (by rw [hγbc.2.1, hγab.2.2.1])⟩
  let sv : ℝ := sInf K_v
  have hsv_mem : sv ∈ K_v := hKv_cl.csInf_mem ⟨Lab, hLabKv⟩ ⟨su, fun _ ht => ht.1.1⟩
  rcases hsv_mem.2 with ⟨rv, hrv_Icc, hrv_eq⟩
  have hrv_val : γbc rv = γab sv := congrArg TitsPt.val hrv_eq
  -- Step 3: `s_w = first time ≥ su where γac meets γbc`.
  let K_w : Set ℝ := Set.Icc su Lac ∩ (fun t => (⟨γac t⟩ : TitsPt o)) ⁻¹'
    ((fun t => (⟨γbc t⟩ : TitsPt o)) '' Set.Icc (0 : ℝ) Lbc)
  have hKw_cl : IsClosed K_w :=
    ((hγ_cont hγac hac_lt).mono fun _ ht => ⟨le_trans hsu_ac_Icc.1 ht.1, ht.2⟩).preimage_isClosed_of_isClosed
      isClosed_Icc (isCompact_Icc.image_of_continuousOn (hγ_cont hγbc hbc_lt)).isClosed
  have hLacKw : Lac ∈ K_w :=
    ⟨⟨hsu_ac_Icc.2, le_rfl⟩, Lbc, ⟨hγbc.1, le_rfl⟩, congrArg TitsPt.mk (by rw [hγbc.2.2.1, hγac.2.2.1])⟩
  let sw : ℝ := sInf K_w
  have hsw_mem : sw ∈ K_w := hKw_cl.csInf_mem ⟨Lac, hLacKw⟩ ⟨su, fun _ ht => ht.1.1⟩
  rcases hsw_mem.2 with ⟨rw_, hrw_Icc, hrw_eq⟩
  have hrw_val : γbc rw_ = γac sw := congrArg TitsPt.val hrw_eq
  -- If the triangle degenerates to a tripod (`sv = su`, `sw = su`, or `rv = rw_`), we are done!
  by_cases hdeg1 : sv = su
  · exact hdone_of_common (γab su) ⟨su, hsu_mem.1, rfl⟩
      ⟨rv, hrv_Icc, by rw [hrv_val, hdeg1]⟩ ⟨su, hsu_ac_Icc, hsu_eq⟩
  by_cases hdeg2 : sw = su
  · exact hdone_of_common (γab su) ⟨su, hsu_mem.1, rfl⟩
      ⟨rw_, hrw_Icc, by rw [hrw_val, hdeg2, hsu_eq]⟩ ⟨su, hsu_ac_Icc, hsu_eq⟩
  by_cases hdeg3 : rv = rw_
  · have heq_vw : γab sv = γac sw := by rw [← hrv_val, hdeg3, hrw_val]
    have hsv_in_Ku : sv ∈ K_u :=
      ⟨⟨le_trans hsu_mem.1.1 hsv_mem.1.1, hsv_mem.1.2⟩,
       sw, ⟨le_trans hsu_ac_Icc.1 hsw_mem.1.1, hsw_mem.1.2⟩, congrArg TitsPt.mk heq_vw.symm⟩
    have hsv_le : sv ≤ su := le_csSup ⟨Lab, fun _ ht => ht.1.2⟩ hsv_in_Ku
    exact absurd (le_antisymm hsv_le hsv_mem.1.1) hdeg1
  -- Non-degenerate case: `su < sv`, `su < sw`, `rv ≠ rw_` form an embedded circle `S¹`!
  exfalso
  have hsv_gt : su < sv := lt_of_le_of_ne hsv_mem.1.1 (Ne.symm hdeg1)
  have hsw_gt : su < sw := lt_of_le_of_ne hsw_mem.1.1 (Ne.symm hdeg2)
  -- Disjointness properties of the three open arcs.
  have hab_ac_disj : ∀ s ∈ Set.Icc su sv, ∀ t ∈ Set.Icc su sw,
      γab s = γac t → s = su ∧ t = su := by
    intro s hs t ht heq
    have hs_in_Ku : s ∈ K_u :=
      ⟨⟨le_trans hsu_mem.1.1 hs.1, le_trans hs.2 hsv_mem.1.2⟩,
       t, ⟨le_trans hsu_ac_Icc.1 ht.1, le_trans ht.2 hsw_mem.1.2⟩, congrArg TitsPt.mk heq.symm⟩
    have hs_eq : s = su := le_antisymm (le_csSup ⟨Lab, fun _ h => h.1.2⟩ hs_in_Ku) hs.1
    have ht_eq : t = s := by
      have h1 : titsAngle a (γab s) = s := by
        rw [← hγab.2.1, hγab_iso 0 ⟨le_rfl, hγab.1⟩ s ⟨le_trans hsu_mem.1.1 hs.1, le_trans hs.2 hsv_mem.1.2⟩,
          zero_sub, abs_neg, abs_of_nonneg (le_trans hsu_mem.1.1 hs.1)]
      have h2 : titsAngle a (γac t) = t := by
        rw [← hγac.2.1, hγac_iso 0 ⟨le_rfl, hγac.1⟩ t ⟨le_trans hsu_ac_Icc.1 ht.1, le_trans ht.2 hsw_mem.1.2⟩,
          zero_sub, abs_neg, abs_of_nonneg (le_trans hsu_ac_Icc.1 ht.1)]
      rw [← heq] at h2; linarith
    exact ⟨hs_eq, ht_eq.trans hs_eq⟩
  have hab_bc_disj : ∀ s ∈ Set.Icc su sv, ∀ r ∈ Set.Icc (0 : ℝ) Lbc,
      γab s = γbc r → s = sv ∧ r = rv := by
    intro s hs r hr heq
    have hs_in_Kv : s ∈ K_v :=
      ⟨⟨hs.1, le_trans hs.2 hsv_mem.1.2⟩, r, hr, congrArg TitsPt.mk heq.symm⟩
    have hs_eq : s = sv := le_antisymm hs.2 (csInf_le ⟨su, fun _ h => h.1.1⟩ hs_in_Kv)
    have hr_eq : r = rv := by
      have heq' : γbc r = γbc rv := by rw [hrv_val, ← hs_eq, heq]
      have hd := hγbc_iso r hr rv hrv_Icc
      rw [heq', titsAngle_self] at hd
      exact sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
    exact ⟨hs_eq, hr_eq⟩
  have hac_bc_disj : ∀ t ∈ Set.Icc su sw, ∀ r ∈ Set.Icc (0 : ℝ) Lbc,
      γac t = γbc r → t = sw ∧ r = rw_ := by
    intro t ht r hr heq
    have ht_in_Kw : t ∈ K_w :=
      ⟨⟨ht.1, le_trans ht.2 hsw_mem.1.2⟩, r, hr, congrArg TitsPt.mk heq.symm⟩
    have ht_eq : t = sw := le_antisymm ht.2 (csInf_le ⟨su, fun _ h => h.1.1⟩ ht_in_Kw)
    have hr_eq : r = rw_ := by
      have heq' : γbc r = γbc rw_ := by rw [hrw_val, ← ht_eq, heq]
      have hd := hγbc_iso r hr rw_ hrw_Icc
      rw [heq', titsAngle_self] at hd
      exact sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
    exact ⟨ht_eq, hr_eq⟩
  -- Build the continuous injection `f : SphereVec 2 → TitsPt o` tracing `u → v → w → u`.
  have hv_sq : ∀ v : SphereVec 2, v.1 0 ^ 2 + v.1 1 ^ 2 = 1 := fun v => by
    have h := congrArg (· ^ 2) v.2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hv_bound : ∀ (v : SphereVec 2) (i : Fin 2), |v.1 i| ≤ 1 := fun v i => by
    have h1 := PiLp.norm_apply_le v.1 i
    rw [v.2, Real.norm_eq_abs] at h1; exact h1
  let f1 : SphereVec 2 → TitsPt o := fun v => ⟨γab (su + ((1 - v.1 0) / 2) * (sv - su))⟩
  let f2 : SphereVec 2 → TitsPt o := fun v => ⟨γbc (rv + (v.1 0 + 1) * (rw_ - rv))⟩
  let f3 : SphereVec 2 → TitsPt o := fun v => ⟨γac (sw - v.1 0 * (sw - su))⟩
  let f : SphereVec 2 → TitsPt o := fun v =>
    if 0 ≤ v.1 1 then f1 v else if v.1 0 ≤ 0 then f2 v else f3 v
  have hf_lt_pi : ∀ v : SphereVec 2, titsAngle a (f v).val < Real.pi := by
    intro v
    have h0b := abs_le.mp (hv_bound v 0)
    dsimp [f]
    split_ifs with h1 h2
    · have ht : su + ((1 - v.1 0) / 2) * (sv - su) ∈ Set.Icc (0 : ℝ) Lab :=
        ⟨by nlinarith [hsu_mem.1.1], by nlinarith [hsv_mem.1.2]⟩
      have hd : titsAngle a (γab (su + ((1 - v.1 0) / 2) * (sv - su))) =
          su + ((1 - v.1 0) / 2) * (sv - su) := by
        rw [← hγab.2.1, hγab_iso 0 ⟨le_rfl, hγab.1⟩ _ ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
      dsimp [f1]; linarith [ht.2]
    · set r := rv + (v.1 0 + 1) * (rw_ - rv)
      have hr : r ∈ Set.Icc (0 : ℝ) Lbc :=
        ⟨by nlinarith [hrv_Icc.1, hrw_Icc.1], by nlinarith [hrv_Icc.2, hrw_Icc.2]⟩
      have hb : titsAngle b (γbc r) = r := by
        rw [← hγbc.2.1, hγbc_iso 0 ⟨le_rfl, hγbc.1⟩ r hr, zero_sub, abs_neg, abs_of_nonneg hr.1]
      have hc : titsAngle c (γbc r) = Lbc - r := by
        rw [titsAngle_symm, ← hγbc.2.2.1, hγbc_iso r hr Lbc ⟨hγbc.1, le_rfl⟩,
          abs_of_nonpos (by linarith [hr.2])]
        ring
      have t1 := titsAngle_triangle hinputs hcat a b (γbc r)
      have t2 := titsAngle_triangle hinputs hcat a c (γbc r)
      rw [titsAngle_symm c a] at hperim
      dsimp [f2]; linarith
    · have ht : sw - v.1 0 * (sw - su) ∈ Set.Icc (0 : ℝ) Lac :=
        ⟨by nlinarith [hsu_ac_Icc.1], by nlinarith [hsw_mem.1.2]⟩
      have hd : titsAngle a (γac (sw - v.1 0 * (sw - su))) = sw - v.1 0 * (sw - su) := by
        rw [← hγac.2.1, hγac_iso 0 ⟨le_rfl, hγac.1⟩ _ ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
      dsimp [f3]; linarith [ht.2]
  have hf_cont : Continuous f := by
    let p0 : SphereVec 2 → ℝ := fun v => v.1 0
    let p1 : SphereVec 2 → ℝ := fun v => v.1 1
    have hp0 : Continuous p0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have hp1 : Continuous p1 := (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    have hf1_cont : Continuous f1 := by
      have harg : Continuous (fun v : SphereVec 2 => su + ((1 - p0 v) / 2) * (sv - su)) :=
        continuous_const.add (((continuous_const.sub hp0).div_const 2).mul continuous_const)
      refine (hγ_cont hγab hab_lt).comp_continuous harg fun v => ?_
      have h0b := abs_le.mp (hv_bound v 0)
      exact ⟨by nlinarith [hsu_mem.1.1], by nlinarith [hsv_mem.1.2]⟩
    have hf2_cont : ContinuousOn f2 {v : SphereVec 2 | p0 v ≤ 0} := by
      have harg : Continuous (fun v : SphereVec 2 => rv + (p0 v + 1) * (rw_ - rv)) :=
        continuous_const.add ((hp0.add continuous_const).mul continuous_const)
      refine (hγ_cont hγbc hbc_lt).comp harg.continuousOn fun v hv => ?_
      have hv' : v.1 0 ≤ 0 := hv
      have h0b := abs_le.mp (hv_bound v 0)
      change rv + (v.1 0 + 1) * (rw_ - rv) ∈ Set.Icc (0 : ℝ) Lbc
      exact ⟨by nlinarith [hrv_Icc.1, hrw_Icc.1, hv'], by nlinarith [hrv_Icc.2, hrw_Icc.2, hv']⟩
    have hf3_cont : ContinuousOn f3 {v : SphereVec 2 | 0 ≤ p0 v} := by
      have harg : Continuous (fun v : SphereVec 2 => sw - p0 v * (sw - su)) :=
        continuous_const.sub (hp0.mul continuous_const)
      refine (hγ_cont hγac hac_lt).comp harg.continuousOn fun v hv => ?_
      have hv' : 0 ≤ v.1 0 := hv
      have h0b := abs_le.mp (hv_bound v 0)
      change sw - v.1 0 * (sw - su) ∈ Set.Icc (0 : ℝ) Lac
      exact ⟨by nlinarith [hsu_ac_Icc.1, hv'], by nlinarith [hsw_mem.1.2, hv']⟩
    let g_lo : SphereVec 2 → TitsPt o := fun v => if p0 v ≤ 0 then f2 v else f3 v
    have hg_lo_cont : Continuous g_lo := by
      rw [← continuousOn_univ]
      have hunion : (Set.univ : Set (SphereVec 2)) = {v | p0 v ≤ 0} ∪ {v | 0 ≤ p0 v} := by
        ext v; simp [le_total]
      rw [hunion]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hp0 continuous_const)
        (isClosed_le continuous_const hp0)
      · refine hf2_cont.congr fun v hv => ?_
        have hv' : p0 v ≤ 0 := hv
        simp [g_lo, hv']
      · refine hf3_cont.congr fun v hv => ?_
        have hv' : 0 ≤ p0 v := hv
        by_cases h0 : p0 v ≤ 0
        · have hp00 : p0 v = 0 := le_antisymm h0 hv'
          simp only [g_lo, h0, ↓reduceIte, f2, f3, p0] at hp00 ⊢
          rw [hp00]; simp [hrw_val]
        · simp [g_lo, h0]
    rw [← continuousOn_univ]
    have hunion : (Set.univ : Set (SphereVec 2)) = {v | 0 ≤ p1 v} ∪ {v | p1 v ≤ 0} := by
      ext v; simp [le_total]
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hp1)
      (isClosed_le hp1 continuous_const)
    · refine hf1_cont.continuousOn.congr fun v hv => ?_
      have hv' : 0 ≤ v.1 1 := hv
      simp [f, hv']
    · refine hg_lo_cont.continuousOn.congr fun v hv => ?_
      have hv' : v.1 1 ≤ 0 := hv
      by_cases h1 : 0 ≤ v.1 1
      · have hp10 : v.1 1 = 0 := le_antisymm hv' h1
        have hsq := hv_sq v
        rw [hp10] at hsq
        have hcase : v.1 0 = 1 ∨ v.1 0 = -1 := by
          have : (v.1 0 - 1) * (v.1 0 + 1) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
        rcases hcase with h0 | h0
        · have hnot : ¬ v.1 0 ≤ 0 := by linarith
          dsimp only [f, g_lo, p0]
          simp only [h1, hnot, ↓reduceIte]
          dsimp only [f1, f3]
          rw [h0]; congr 1; ring_nf; exact hsu_eq.symm
        · have hle : v.1 0 ≤ 0 := by linarith
          dsimp only [f, g_lo, p0]
          simp only [h1, hle, ↓reduceIte]
          dsimp only [f1, f2]
          rw [h0]; congr 1; ring_nf; exact hrv_val.symm
      · dsimp only [f, g_lo, p0]
        simp only [h1, ↓reduceIte]
  have hf_inj : Function.Injective f := by
    -- Elementary convex-combination bounds avoiding heavy `nlinarith`.
    have hseg_ab : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → su + ((1 - t) / 2) * (sv - su) ∈ Set.Icc su sv := by
      intro t ht1 ht2
      have h1 : 0 ≤ (1 - t) / 2 := by linarith
      have h2 : (1 - t) / 2 ≤ 1 := by linarith
      have hsv_nn : 0 ≤ sv - su := sub_nonneg.mpr hsv_gt.le
      exact ⟨by linarith [mul_nonneg h1 hsv_nn],
        by linarith [mul_le_of_le_one_left hsv_nn h2]⟩
    have hseg_bc : ∀ t : ℝ, -1 ≤ t → t ≤ 0 → rv + (t + 1) * (rw_ - rv) ∈ Set.Icc (0 : ℝ) Lbc := by
      intro t ht1 ht2
      have h1 : 0 ≤ t + 1 := by linarith
      have h2 : 0 ≤ -t := by linarith
      have hrew : rv + (t + 1) * (rw_ - rv) = (-t) * rv + (t + 1) * rw_ := by ring
      rw [hrew]
      exact ⟨add_nonneg (mul_nonneg h2 hrv_Icc.1) (mul_nonneg h1 hrw_Icc.1),
        by have ha := mul_le_mul_of_nonneg_left hrv_Icc.2 h2
           have hb := mul_le_mul_of_nonneg_left hrw_Icc.2 h1
           linarith⟩
    have hseg_ac : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → sw - t * (sw - su) ∈ Set.Icc su sw := by
      intro t ht1 ht2
      have hsw_nn : 0 ≤ sw - su := sub_nonneg.mpr hsw_gt.le
      exact ⟨by linarith [mul_le_of_le_one_left hsw_nn ht2],
        by linarith [mul_nonneg ht1 hsw_nn]⟩
    have hpair_eq : ∀ u v : SphereVec 2, u.1 0 = v.1 0 →
        ((0 ≤ u.1 1 ∧ 0 ≤ v.1 1) ∨ (u.1 1 ≤ 0 ∧ v.1 1 ≤ 0)) → u = v := by
      intro u v h0 hsign
      have h1sq : u.1 1 ^ 2 = v.1 1 ^ 2 := by
        have hsu' := hv_sq u; have hsv' := hv_sq v; rw [h0] at hsu'; linarith
      have h1 : u.1 1 = v.1 1 := by
        have hfac : (u.1 1 - v.1 1) * (u.1 1 + v.1 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h | h
        · linarith
        · rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> linarith
      apply Subtype.ext; ext i; fin_cases i <;> assumption
    have hzero_of_abs1 : ∀ w : SphereVec 2, (w.1 0 = 1 ∨ w.1 0 = -1) → w.1 1 = 0 := by
      intro w hw
      have hsq := hv_sq w
      have h1 : w.1 1 ^ 2 = 0 := by rcases hw with h | h <;> rw [h] at hsq <;> linarith
      exact sq_eq_zero_iff.mp h1
    have hf1_eq_f2 : ∀ u v : SphereVec 2, 0 ≤ u.1 1 → ¬ 0 ≤ v.1 1 → v.1 0 ≤ 0 →
        (f1 u).val = (f2 v).val → u = v := by
      intro u v _ _ hv2 hval
      have hu0 := abs_le.mp (hv_bound u 0)
      have hv0 := abs_le.mp (hv_bound v 0)
      have hres := hab_bc_disj _ (hseg_ab (u.1 0) hu0.1 hu0.2) _
        (hseg_bc (v.1 0) hv0.1 hv2) hval
      have hu_eq : u.1 0 = -1 := by
        have hfac : ((1 - u.1 0) / 2 - 1) * (sv - su) = 0 := by linarith [hres.1]
        have h0 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hsv_gt.ne')
        linarith
      have hv_eq : v.1 0 = -1 := by
        have hfac : (v.1 0 + 1) * (rw_ - rv) = 0 := by linarith [hres.2]
        have h0 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr (Ne.symm hdeg3))
        linarith
      have hu1_0 : u.1 1 = 0 := hzero_of_abs1 u (Or.inr hu_eq)
      have hv1_0 : v.1 1 = 0 := hzero_of_abs1 v (Or.inr hv_eq)
      exact hpair_eq u v (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
    have hf1_eq_f3 : ∀ u v : SphereVec 2, 0 ≤ u.1 1 → ¬ 0 ≤ v.1 1 → ¬ v.1 0 ≤ 0 →
        (f1 u).val = (f3 v).val → u = v := by
      intro u v _ _ hv2 hval
      have hu0 := abs_le.mp (hv_bound u 0)
      have hv0 := abs_le.mp (hv_bound v 0)
      have hres := hab_ac_disj _ (hseg_ab (u.1 0) hu0.1 hu0.2) _
        (hseg_ac (v.1 0) (not_le.mp hv2).le hv0.2) hval
      have hu_eq : u.1 0 = 1 := by
        have hfac : ((1 - u.1 0) / 2) * (sv - su) = 0 := by linarith [hres.1]
        have h0 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hsv_gt.ne')
        linarith
      have hv_eq : v.1 0 = 1 := by
        have hfac : (1 - v.1 0) * (sw - su) = 0 := by linarith [hres.2]
        have h0 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hsw_gt.ne')
        linarith
      have hu1_0 : u.1 1 = 0 := hzero_of_abs1 u (Or.inl hu_eq)
      have hv1_0 : v.1 1 = 0 := hzero_of_abs1 v (Or.inl hv_eq)
      exact hpair_eq u v (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
    have hf2_eq_f3 : ∀ u v : SphereVec 2, u.1 0 ≤ 0 → ¬ v.1 0 ≤ 0 →
        (f2 u).val = (f3 v).val → False := by
      intro u v hu2 hv2 hval
      have hu0 := abs_le.mp (hv_bound u 0)
      have hv0 := abs_le.mp (hv_bound v 0)
      have hres := hac_bc_disj _ (hseg_ac (v.1 0) (not_le.mp hv2).le hv0.2) _
        (hseg_bc (u.1 0) hu0.1 hu2) hval.symm
      have hv_eq : v.1 0 = 0 := by
        have hfac : v.1 0 * (sw - su) = 0 := by linarith [hres.1]
        exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hsw_gt.ne')
      linarith [not_le.mp hv2]
    intro u v huv
    have hval : (f u).val = (f v).val := congrArg TitsPt.val huv
    have hu0 := abs_le.mp (hv_bound u 0)
    have hv0 := abs_le.mp (hv_bound v 0)
    by_cases hu1 : 0 ≤ u.1 1 <;> by_cases hv1 : 0 ≤ v.1 1
    · simp only [f, hu1, hv1, ↓reduceIte] at hval
      have hsu_u := hseg_ab (u.1 0) hu0.1 hu0.2
      have hsu_v := hseg_ab (v.1 0) hv0.1 hv0.2
      have hd := hγab_iso _ ⟨le_trans hsu_mem.1.1 hsu_u.1, le_trans hsu_u.2 hsv_mem.1.2⟩
        _ ⟨le_trans hsu_mem.1.1 hsu_v.1, le_trans hsu_v.2 hsv_mem.1.2⟩
      dsimp only [f1] at hval
      rw [hval, titsAngle_self] at hd
      have harg := sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
      have h0 : u.1 0 = v.1 0 := by
        have hfac : (v.1 0 - u.1 0) * (sv - su) = 0 := by linarith
        have h := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hsv_gt.ne')
        linarith
      exact hpair_eq u v h0 (Or.inl ⟨hu1, hv1⟩)
    · by_cases hv2 : v.1 0 ≤ 0
      · simp only [f, hu1, hv1, hv2, ↓reduceIte] at hval
        exact hf1_eq_f2 u v hu1 hv1 hv2 hval
      · simp only [f, hu1, hv1, hv2, ↓reduceIte] at hval
        exact hf1_eq_f3 u v hu1 hv1 hv2 hval
    · by_cases hu2 : u.1 0 ≤ 0
      · simp only [f, hu1, hv1, hu2, ↓reduceIte] at hval
        exact (hf1_eq_f2 v u hv1 hu1 hu2 hval.symm).symm
      · simp only [f, hu1, hv1, hu2, ↓reduceIte] at hval
        exact (hf1_eq_f3 v u hv1 hu1 hu2 hval.symm).symm
    · by_cases hu2 : u.1 0 ≤ 0 <;> by_cases hv2 : v.1 0 ≤ 0
      · simp only [f, hu1, hv1, hu2, hv2, ↓reduceIte] at hval
        have hd := hγbc_iso _ (hseg_bc (u.1 0) hu0.1 hu2) _ (hseg_bc (v.1 0) hv0.1 hv2)
        dsimp only [f2] at hval
        rw [hval, titsAngle_self] at hd
        have harg := sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
        have h0 : u.1 0 = v.1 0 := by
          have hfac : (u.1 0 - v.1 0) * (rw_ - rv) = 0 := by linarith
          have h := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr (Ne.symm hdeg3))
          linarith
        exact hpair_eq u v h0 (Or.inr ⟨by linarith, by linarith⟩)
      · simp only [f, hu1, hv1, hu2, hv2, ↓reduceIte] at hval
        exact (hf2_eq_f3 u v hu2 hv2 hval).elim
      · simp only [f, hu1, hv1, hu2, hv2, ↓reduceIte] at hval
        exact (hf2_eq_f3 v u hv2 hu2 hval.symm).elim
      · simp only [f, hu1, hv1, hu2, hv2, ↓reduceIte] at hval
        have htu := hseg_ac (u.1 0) (not_le.mp hu2).le hu0.2
        have htv := hseg_ac (v.1 0) (not_le.mp hv2).le hv0.2
        have hd := hγac_iso _ ⟨le_trans hsu_ac_Icc.1 htu.1, le_trans htu.2 hsw_mem.1.2⟩
          _ ⟨le_trans hsu_ac_Icc.1 htv.1, le_trans htv.2 hsw_mem.1.2⟩
        dsimp only [f3] at hval
        rw [hval, titsAngle_self] at hd
        have harg := sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
        have h0 : u.1 0 = v.1 0 := by
          have hfac : (v.1 0 - u.1 0) * (sw - su) = 0 := by linarith
          have h := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hsw_gt.ne')
          linarith
        exact hpair_eq u v h0 (Or.inr ⟨by linarith, by linarith⟩)
  -- Build the geodesic cone `K = ⋃_{v ∈ S¹} [a, f v]`, compact and contractible!
  let geoFromA : ∀ z : TitsPt o, titsAngle a z.val < Real.pi → ℝ → GeodesicRay o :=
    fun z hz => Classical.choose (hgeod a z.val hz)
  have hgeoFromA_spec : ∀ (z : TitsPt o) (hz : titsAngle a z.val < Real.pi),
      IsTitsGeodesic a z.val (titsAngle a z.val) (geoFromA z hz) ∧
      ∀ γ' : ℝ → GeodesicRay o, IsTitsGeodesic a z.val (titsAngle a z.val) γ' →
        ∀ t ∈ Set.Icc (0 : ℝ) (titsAngle a z.val), γ' t = geoFromA z hz t :=
    fun z hz => Classical.choose_spec (hgeod a z.val hz)
  let Φ : Set.Icc (0 : ℝ) 1 × SphereVec 2 → TitsPt o := fun p =>
    ⟨geoFromA (f p.2) (hf_lt_pi p.2) ((1 - p.1.1) * titsAngle a (f p.2).val)⟩
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_seqContinuous]
    intro u p hu
    have hu1 : Tendsto (fun n => 1 - (u n).1.1) atTop (nhds (1 - p.1.1)) :=
      tendsto_const_nhds.sub (continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hu))
    have hu2 : Tendsto (fun n => titsAngle (f (u n).2).val (f p.2).val) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hf_cont.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hu))
    have hlim := hcont_geod a (fun n => (f (u n).2).val) (f p.2).val
      (fun n => geoFromA (f (u n).2) (hf_lt_pi (u n).2)) (geoFromA (f p.2) (hf_lt_pi p.2))
      (hf_lt_pi p.2) (fun n => ⟨hf_lt_pi (u n).2, (hgeoFromA_spec (f (u n).2) (hf_lt_pi (u n).2)).1⟩)
      (hgeoFromA_spec (f p.2) (hf_lt_pi p.2)).1 hu2 (fun n => 1 - (u n).1.1) (1 - p.1.1)
      (fun n => ⟨by linarith [(u n).1.2.2], by linarith [(u n).1.2.1]⟩) hu1
    exact tendsto_iff_dist_tendsto_zero.mpr hlim
  have _ : CompactSpace (SphereVec 2) := by
    have hsp : IsCompact {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ = 1} := by
      have heq : {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ = 1} = Metric.sphere 0 1 := by
        ext v; simp
      rw [heq]; exact isCompact_sphere 0 1
    exact isCompact_iff_compactSpace.mp hsp
  let K : Set (TitsPt o) := Set.range Φ
  have hK_comp : IsCompact K := isCompact_range hΦ_cont
  have hK_dim : HasCoveringDimLE K 1 := hasCoveringDimLE_titsPt o hinputs hcat hcoc hrank K hK_comp
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hK_lt_pi : ∀ x : K, titsAngle a x.1.val < Real.pi := by
    rintro ⟨_, ⟨t, v⟩, rfl⟩
    have hsp := (hgeoFromA_spec (f v) (hf_lt_pi v)).1
    have harg : (1 - t.1) * titsAngle a (f v).val ∈ Set.Icc (0 : ℝ) (titsAngle a (f v).val) :=
      ⟨mul_nonneg (by linarith [t.2.2]) (titsAngle_nonneg _ _),
       mul_le_of_le_one_left (titsAngle_nonneg _ _) (by linarith [t.2.1])⟩
    have hd : titsAngle a (Φ (t, v)).val = (1 - t.1) * titsAngle a (f v).val := by
      have h1 := titsAngle_eq_of_isTitsGeodesic hinputs hcat hsp
        (s := 0) (t := (1 - t.1) * titsAngle a (f v).val) ⟨le_rfl, hsp.1⟩ harg
        (by rw [zero_sub, abs_neg, abs_of_nonneg harg.1]; linarith [harg.2, hf_lt_pi v])
      rw [hsp.2.1, zero_sub, abs_neg, abs_of_nonneg harg.1] at h1
      exact h1
    rw [hd]
    exact lt_of_le_of_lt harg.2 (hf_lt_pi v)
  -- Geodesic contraction of `K` to `a` stays inside `K` by uniqueness of geodesics of length `< π`!
  have hH_mem : ∀ (s : Set.Icc (0 : ℝ) 1) (x : K),
      (⟨geoFromA x.1 (hK_lt_pi x) ((1 - s.1) * titsAngle a x.1.val)⟩ : TitsPt o) ∈ K := by
    rintro s ⟨_, ⟨t, v⟩, rfl⟩
    let L := titsAngle a (f v).val
    let σ := geoFromA (f v) (hf_lt_pi v)
    have hσ := (hgeoFromA_spec (f v) (hf_lt_pi v)).1
    have h1t_in : (1 - t.1) * L ∈ Set.Icc (0 : ℝ) L :=
      ⟨mul_nonneg (by linarith [t.2.2]) (titsAngle_nonneg _ _),
       mul_le_of_le_one_left (titsAngle_nonneg _ _) (by linarith [t.2.1])⟩
    have hdx : titsAngle a (Φ (t, v)).val = (1 - t.1) * L := by
      have h1 := titsAngle_eq_of_isTitsGeodesic hinputs hcat hσ
        (s := 0) (t := (1 - t.1) * L) ⟨le_rfl, hσ.1⟩ h1t_in
        (by rw [zero_sub, abs_neg, abs_of_nonneg h1t_in.1]; linarith [h1t_in.2, hf_lt_pi v])
      rw [hσ.2.1, zero_sub, abs_neg, abs_of_nonneg h1t_in.1] at h1
      exact h1
    have hσ_sub : IsTitsGeodesic a (Φ (t, v)).val (titsAngle a (Φ (t, v)).val) σ := by
      rw [hdx]
      exact ⟨h1t_in.1, hσ.2.1, rfl, fun r₁ hr₁ r₂ hr₂ =>
        hσ.2.2.2 r₁ ⟨hr₁.1, hr₁.2.trans h1t_in.2⟩ r₂ ⟨hr₂.1, hr₂.2.trans h1t_in.2⟩⟩
    have huniq := (hgeoFromA_spec (Φ (t, v)) (hK_lt_pi ⟨Φ (t, v), ⟨(t, v), rfl⟩⟩)).2 σ hσ_sub
      ((1 - s.1) * titsAngle a (Φ (t, v)).val)
      ⟨mul_nonneg (by linarith [s.2.2]) (titsAngle_nonneg _ _),
       mul_le_of_le_one_left (titsAngle_nonneg _ _) (by linarith [s.2.1])⟩
    let u_val : ℝ := 1 - (1 - s.1) * (1 - t.1)
    have hu_in : u_val ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2], by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩
    refine ⟨(⟨u_val, hu_in⟩, v), ?_⟩
    apply congrArg TitsPt.mk
    rw [← huniq, hdx]
    have hmul_eq : (1 - u_val) * L = (1 - s.1) * ((1 - t.1) * L) := by
      dsimp only [u_val]; ring
    change geoFromA (f v) (hf_lt_pi v) ((1 - u_val) * L) =
      geoFromA (f v) (hf_lt_pi v) ((1 - s.1) * ((1 - t.1) * L))
    rw [hmul_eq]
  let H : Set.Icc (0 : ℝ) 1 × K → K := fun p =>
    ⟨⟨geoFromA p.2.1 (hK_lt_pi p.2) ((1 - p.1.1) * titsAngle a p.2.1.val)⟩, hH_mem p.1 p.2⟩
  have hH_cont : Continuous H := by
    rw [continuous_iff_seqContinuous]
    intro u p hu
    have hu1 : Tendsto (fun n => 1 - (u n).1.1) atTop (nhds (1 - p.1.1)) :=
      tendsto_const_nhds.sub (continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hu))
    have hu2 : Tendsto (fun n => titsAngle (u n).2.1.val p.2.1.val) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp (continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hu))
    have hlim := hcont_geod a (fun n => (u n).2.1.val) p.2.1.val
      (fun n => geoFromA (u n).2.1 (hK_lt_pi (u n).2)) (geoFromA p.2.1 (hK_lt_pi p.2))
      (hK_lt_pi p.2) (fun n => ⟨hK_lt_pi (u n).2, (hgeoFromA_spec (u n).2.1 (hK_lt_pi (u n).2)).1⟩)
      (hgeoFromA_spec p.2.1 (hK_lt_pi p.2)).1 hu2 (fun n => 1 - (u n).1.1) (1 - p.1.1)
      (fun n => ⟨by linarith [(u n).1.2.2], by linarith [(u n).1.2.1]⟩) hu1
    exact tendsto_iff_dist_tendsto_zero.mpr hlim
  have ha_K : (⟨a⟩ : TitsPt o) ∈ K := by
    let v₀ : SphereVec 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨(⟨1, zero_le_one, le_rfl⟩, v₀), ?_⟩
    apply congrArg TitsPt.mk
    dsimp [Φ]; rw [sub_self, zero_mul, (hgeoFromA_spec (f v₀) (hf_lt_pi v₀)).1.2.1]
  have hK_contr : ∃ (H' : Set.Icc (0 : ℝ) 1 × K → K) (k₀ : K),
      Continuous H' ∧ (∀ x : K, H' (⟨0, le_rfl, zero_le_one⟩, x) = x) ∧
      (∀ x : K, H' (⟨1, zero_le_one, le_rfl⟩, x) = k₀) := by
    refine ⟨H, ⟨⟨a⟩, ha_K⟩, hH_cont, fun x => ?_, fun x => ?_⟩
    · apply Subtype.ext; apply congrArg TitsPt.mk
      dsimp [H]; rw [sub_zero, one_mul, (hgeoFromA_spec x.1 (hK_lt_pi x)).1.2.2.1]
    · apply Subtype.ext; apply congrArg TitsPt.mk
      dsimp [H]; rw [sub_self, zero_mul, (hgeoFromA_spec x.1 (hK_lt_pi x)).1.2.1]
  have hf_K : ∀ v : SphereVec 2, f v ∈ K := fun v => by
    refine ⟨(⟨0, le_rfl, zero_le_one⟩, v), ?_⟩
    cases hfv : f v with
    | mk r =>
      apply congrArg TitsPt.mk
      change geoFromA (f v) (hf_lt_pi v) ((1 - 0) * titsAngle a (f v).val) = r
      rw [sub_zero, one_mul, (hgeoFromA_spec (f v) (hf_lt_pi v)).1.2.2.1, hfv]
  exact hinputs.topology_dim_theory.1 K hK_dim hK_contr
    ⟨fun v => ⟨f v, hf_K v⟩, hf_cont.subtype_mk _, fun u v h => hf_inj (congrArg Subtype.val h)⟩

/-- **Lemma 2.4 (`lem:rt_tripod`, concatenation corollary)**: If two Tits geodesics `γ₁` (length `L₁`)
and `γ₂` (length `L₂`) start at `p` with no common initial segment and `L₁ + L₂ < π`, then
`∠_T(γ₁ L₁, γ₂ L₂) = L₁ + L₂` and their union is a Tits geodesic of length `L₁ + L₂`. -/
theorem lemma_rt_tripod_concat {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs)
    (hcat : IsCAT0 X)
    (hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X)
    (hrank : HasFlatRankLE X 2)
    {p x y : GeodesicRay o} {L₁ L₂ : ℝ} {γ₁ γ₂ : ℝ → GeodesicRay o}
    (hγ₁ : IsTitsGeodesic p x L₁ γ₁) (hγ₂ : IsTitsGeodesic p y L₂ γ₂)
    (hsum_lt : L₁ + L₂ < Real.pi)
    (hdisj : ∀ s ∈ Set.Ioc (0 : ℝ) L₁, ∀ t ∈ Set.Ioc (0 : ℝ) L₂, γ₁ s ≠ γ₂ t) :
    titsAngle x y = L₁ + L₂ ∧
    IsTitsGeodesic x y (L₁ + L₂) (fun t => if t ≤ L₁ then γ₁ (L₁ - t) else γ₂ (t - L₁)) := by
  have hpx : titsAngle p x = L₁ := by
    rw [← hγ₁.2.1, ← hγ₁.2.2.1, titsAngle_eq_of_isTitsGeodesic hinputs hcat hγ₁
      ⟨le_rfl, hγ₁.1⟩ ⟨hγ₁.1, le_rfl⟩ (by rw [zero_sub, abs_neg, abs_of_nonneg hγ₁.1]; linarith [hγ₂.1]),
      zero_sub, abs_neg, abs_of_nonneg hγ₁.1]
  have hpy : titsAngle p y = L₂ := by
    rw [← hγ₂.2.1, ← hγ₂.2.2.1, titsAngle_eq_of_isTitsGeodesic hinputs hcat hγ₂
      ⟨le_rfl, hγ₂.1⟩ ⟨hγ₂.1, le_rfl⟩ (by rw [zero_sub, abs_neg, abs_of_nonneg hγ₂.1]; linarith [hγ₁.1]),
      zero_sub, abs_neg, abs_of_nonneg hγ₂.1]
  have hxy_le : titsAngle x y ≤ L₁ + L₂ := by
    have := titsAngle_triangle hinputs hcat x p y
    rw [titsAngle_symm x p, hpx, hpy] at this; exact this
  have hperim : titsAngle p x + titsAngle x y + titsAngle y p < 2 * Real.pi := by
    rw [titsAngle_symm y p, hpx, hpy]; linarith
  obtain ⟨m, hpmx, hxmy, hymp⟩ := lemma_rt_tripod hinputs hcat hcoc hrank p x y hperim
  have hγ₁' : IsTitsGeodesic p x (titsAngle p x) γ₁ := hpx ▸ hγ₁
  have hγ₂' : IsTitsGeodesic p y (titsAngle p y) γ₂ := hpy ▸ hγ₂
  have hm1 : γ₁ (titsAngle p m) = m :=
    isTitsGeodesic_passes_through hinputs hcat hγ₁' (by linarith [hγ₂.1]) hpmx
  have hm2 : γ₂ (titsAngle p m) = m :=
    isTitsGeodesic_passes_through hinputs hcat hγ₂' (by linarith [hγ₁.1])
      (by rw [titsAngle_symm p y, titsAngle_symm p m, titsAngle_symm m y]; linarith)
  have hpm0 : titsAngle p m = 0 := by
    by_contra hne
    have hpos : 0 < titsAngle p m := lt_of_le_of_ne (titsAngle_nonneg p m) (Ne.symm hne)
    have hle1 : titsAngle p m ≤ L₁ := by linarith [titsAngle_nonneg m x]
    have hle2 : titsAngle p m ≤ L₂ := by
      rw [titsAngle_symm y p, titsAngle_symm y m, titsAngle_symm m p] at hymp
      linarith [titsAngle_nonneg m y]
    exact hdisj (titsAngle p m) ⟨hpos, hle1⟩ (titsAngle p m) ⟨hpos, hle2⟩ (hm1.trans hm2.symm)
  have hmp : m = p := ((titsAngle_eq_zero_iff hinputs hcat p m).mp hpm0).symm
  rw [hmp] at hxmy
  have hxy_eq : titsAngle x y = L₁ + L₂ := by
    rw [titsAngle_symm x p, hpx, hpy] at hxmy; exact hxmy
  have hγ₁_rev : IsTitsGeodesic x p L₁ (fun t => γ₁ (L₁ - t)) := by
    refine ⟨hγ₁.1, by simp [hγ₁.2.2.1], by simp [hγ₁.2.1], fun s hs t ht => ?_⟩
    rw [hγ₁.2.2.2 (L₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (L₁ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    congr 1
    rw [show (L₁ - s) - (L₁ - t) = -(s - t) by ring, abs_neg]
  have hdist_xy : ENNReal.ofReal (L₁ + L₂) ≤ titsDist x y := by
    rw [← hxy_eq, titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hcat (by linarith)]
  exact ⟨hxy_eq, isTitsGeodesic_concat hinputs hcat hγ₁_rev hγ₂ hdist_xy⟩

/-- Tripod midpoint distance identity in `(∂_T X, ∠_T)`. -/
lemma tripod_midpoint_dist_tits {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs)
    (hcat : IsCAT0 X)
    (hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X)
    (hrank : HasFlatRankLE X 2)
    (x y z e : GeodesicRay o)
    (hperim : titsAngle x y + titsAngle y z + titsAngle z x < 2 * Real.pi)
    (hey : titsAngle y e = titsAngle y z / 2)
    (hez : titsAngle e z = titsAngle y z / 2) :
    titsAngle x e = max (titsAngle x y) (titsAngle x z) - titsAngle y z / 2 := by
  have hyz_lt : titsAngle y z < Real.pi := by
    have t := titsAngle_triangle hinputs hcat y x z
    rw [titsAngle_symm y x, titsAngle_symm x z] at t; linarith
  obtain ⟨m, hxy, hyz, hzx⟩ := lemma_rt_tripod hinputs hcat hcoc hrank x y z hperim
  obtain ⟨γ, hγ, _⟩ := (hinputs.bh99_cat1_tits o hcat).2.2.2.2.2.2.2.1 y z hyz_lt
  have hγ_e : γ (titsAngle y z / 2) = e := by
    have := isTitsGeodesic_passes_through hinputs hcat hγ hyz_lt (m := e) (by linarith)
    rwa [hey] at this
  have hγ_m : γ (titsAngle y m) = m :=
    isTitsGeodesic_passes_through hinputs hcat hγ hyz_lt hyz
  have hd_me : titsAngle m e = |titsAngle y m - titsAngle y z / 2| := by
    have h1 := titsAngle_eq_of_isTitsGeodesic hinputs hcat hγ
      (s := titsAngle y m) (t := titsAngle y z / 2)
      ⟨titsAngle_nonneg y m, by linarith [titsAngle_nonneg m z]⟩
      ⟨by linarith [titsAngle_nonneg y z], by linarith [titsAngle_nonneg y z]⟩
      (abs_le.mpr ⟨by linarith [titsAngle_nonneg y m, titsAngle_nonneg y z, hyz_lt],
        by linarith [titsAngle_nonneg m z, titsAngle_nonneg y z, hyz_lt]⟩)
    rwa [hγ_m, hγ_e] at h1
  have hup : titsAngle x e ≤ titsAngle x m + titsAngle m e :=
    titsAngle_triangle hinputs hcat x m e
  have hxy' : titsAngle x y = titsAngle x m + titsAngle y m := by
    rw [titsAngle_symm y m]; exact hxy
  have hxz' : titsAngle x z = titsAngle x m + titsAngle m z := by
    rw [titsAngle_symm x z, titsAngle_symm m z, titsAngle_symm x m]; linarith
  have hmax_eq : max (titsAngle x y) (titsAngle x z) - titsAngle y z / 2 =
      titsAngle x m + |titsAngle y m - titsAngle y z / 2| := by
    rcases le_total (titsAngle y m) (titsAngle y z / 2) with hle | hge
    · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hlo : max (titsAngle x y) (titsAngle x z) - titsAngle y z / 2 ≤ titsAngle x e := by
    have t1 := titsAngle_triangle hinputs hcat x e y
    have t2 := titsAngle_triangle hinputs hcat x e z
    rw [titsAngle_symm e y] at t1
    rcases le_total (titsAngle x y) (titsAngle x z) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  linarith

end LemmaRTTripod

/-! ### Section 4: `lem:rt_half_pi` and `lem:rt_star` -/

section LemmaRTHalfPiAndStar

/-- **Lemma 2.5 (`lem:rt_half_pi`)**: If a minimal nonempty closed `H`-invariant subset `M ⊆ S`
has constancy angle `θ_M = π / 2` (in a geometric CAT(0) space of flat rank `≤ 2`), then `H`
contains a nonabelian free subgroup `F₂`. -/
theorem lemma_rt_half_pi {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs)
    (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) [Countable H] (hfg : Group.FG H) (o : X)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o) (ℓ : ℝ) (hℓ : 0 < ℓ) (hlin : HasLinearDrift μ o ℓ)
    (rw : RandomWalkHittingData hact.1 (fun h : H => hact.2.1 h.1) o μ ℓ)
    (M : Set (GeodesicRay o)) (hM_ne : M.Nonempty)
    (hM_inv : ∀ h : H, ∀ ξ ∈ M, boundaryAct hact.1 (fun h : H => hact.2.1 h.1) o h ξ ∈ M)
    (hM_diam : ∀ p ∈ M, ∀ q ∈ M, titsAngle p q ≤ Real.pi / 2) :
    ContainsFreeSubgroup2 H := by
  have hcat : IsCAT0 X := hact.1
  have hiso_H : ∀ h : H, Isometry (fun x : X => h • x) := fun h => hact.2.1 h.1
  have hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X :=
    ⟨Γ, inferInstance, inferInstance, hact.2.1, hact.2.2.2⟩
  have hcat1 := hinputs.bh99_cat1_tits o hcat
  have hgeod := hcat1.2.2.2.2.2.2.2.1
  have _ := rw
  -- Construct an `H`-fixed point `e ∈ ∂X` via the tripod circumcenter sequence.
  have hfix : FixesBoundaryPoint H o := by
    rw [fixesBoundaryPoint_iff hcat hiso_H]
    let dists : Set ℝ := {r : ℝ | ∃ x ∈ M, ∃ y ∈ M, r = titsAngle x y}
    have hd_ne : dists.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hM_ne
      exact ⟨0, x₀, hx₀, x₀, hx₀, (titsAngle_self x₀).symm⟩
    have hd_bdd : BddAbove dists :=
      ⟨Real.pi / 2, fun r ⟨x, hx, y, hy, hr⟩ => by rw [hr]; exact hM_diam x hx y hy⟩
    let D : ℝ := sSup dists
    have hD_le : D ≤ Real.pi / 2 :=
      csSup_le hd_ne fun r ⟨x, hx, y, hy, hr⟩ => by rw [hr]; exact hM_diam x hx y hy
    have hD_ge : ∀ x ∈ M, ∀ y ∈ M, titsAngle x y ≤ D :=
      fun x hx y hy => le_csSup hd_bdd ⟨x, hx, y, hy, rfl⟩
    have hex_pair : ∀ k : ℕ, ∃ p : GeodesicRay o × GeodesicRay o,
        p.1 ∈ M ∧ p.2 ∈ M ∧ D - 1 / ((k : ℝ) + 1) < titsAngle p.1 p.2 := by
      intro k
      have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hlt : D - 1 / ((k : ℝ) + 1) < D := by linarith
      obtain ⟨r, ⟨x, hx, y, hy, hr⟩, hgt⟩ := exists_lt_of_lt_csSup hd_ne hlt
      exact ⟨(x, y), hx, hy, by linarith⟩
    choose mk hmk1 hmk2 hmkD using hex_pair
    have hex_mid : ∀ k : ℕ, ∃ e : GeodesicRay o,
        titsAngle (mk k).1 e = titsAngle (mk k).1 (mk k).2 / 2 ∧
        titsAngle e (mk k).2 = titsAngle (mk k).1 (mk k).2 / 2 := by
      intro k
      have hlt : titsAngle (mk k).1 (mk k).2 < Real.pi := by
        have := hD_ge _ (hmk1 k) _ (hmk2 k); linarith [Real.pi_pos]
      obtain ⟨γ, hγ, _⟩ := hgeod (mk k).1 (mk k).2 hlt
      set dk := titsAngle (mk k).1 (mk k).2
      have hdk_nn : 0 ≤ dk := titsAngle_nonneg _ _
      let mid := dk / 2
      have hmid_in : mid ∈ Set.Icc (0 : ℝ) dk := by dsimp [mid]; exact ⟨by linarith, by linarith⟩
      refine ⟨γ mid, ?_, ?_⟩
      · have h1 := titsAngle_eq_of_isTitsGeodesic hinputs hcat hγ ⟨le_rfl, hγ.1⟩ hmid_in
          (by rw [zero_sub, abs_neg, abs_of_nonneg hmid_in.1]; linarith [hmid_in.2])
        rw [hγ.2.1, zero_sub, abs_neg, abs_of_nonneg hmid_in.1] at h1
        exact h1
      · have h2 := titsAngle_eq_of_isTitsGeodesic hinputs hcat hγ hmid_in ⟨hγ.1, le_rfl⟩
          (by rw [abs_of_nonpos (by linarith [hmid_in.2])]; linarith [hmid_in.1])
        rw [hγ.2.2.1, abs_of_nonpos (by linarith [hmid_in.2])] at h2
        dsimp [mid] at h2 ⊢; linarith
    choose ek hek1 hek2 using hex_mid
    have hdist_x_ek : ∀ x ∈ M, ∀ k : ℕ,
        titsAngle x (ek k) ≤ D - titsAngle (mk k).1 (mk k).2 / 2 := by
      intro x hx k
      have h1 := hD_ge x hx (mk k).1 (hmk1 k)
      have h2 := hD_ge (mk k).1 (hmk1 k) (mk k).2 (hmk2 k)
      have h3 := hD_ge (mk k).2 (hmk2 k) x hx
      have hperim : titsAngle x (mk k).1 + titsAngle (mk k).1 (mk k).2 +
          titsAngle (mk k).2 x < 2 * Real.pi := by linarith [Real.pi_pos, hD_le]
      rw [tripod_midpoint_dist_tits hinputs hcat hcoc hrank x (mk k).1 (mk k).2 (ek k)
        hperim (hek1 k) (hek2 k)]
      have hmax : max (titsAngle x (mk k).1) (titsAngle x (mk k).2) ≤ D :=
        max_le h1 (by rw [titsAngle_symm]; exact h3)
      linarith
    have hdist_ek_el : ∀ (h : H) (k l : ℕ),
        titsAngle (boundaryAct hcat hiso_H o h (ek k)) (ek l) ≤
          D - (titsAngle (mk k).1 (mk k).2 + titsAngle (mk l).1 (mk l).2) / 2 := by
      intro h k l
      have ha : titsAngle (boundaryAct hcat hiso_H o h (ek k)) (mk l).1 ≤
          D - titsAngle (mk k).1 (mk k).2 / 2 := by
        have h1 := titsAngle_boundaryAct hcat hiso_H o h⁻¹ (boundaryAct hcat hiso_H o h (ek k)) (mk l).1
        rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h1
        rw [← h1, titsAngle_symm]
        exact hdist_x_ek _ (hM_inv h⁻¹ _ (hmk1 l)) k
      have hb : titsAngle (boundaryAct hcat hiso_H o h (ek k)) (mk l).2 ≤
          D - titsAngle (mk k).1 (mk k).2 / 2 := by
        have h1 := titsAngle_boundaryAct hcat hiso_H o h⁻¹ (boundaryAct hcat hiso_H o h (ek k)) (mk l).2
        rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h1
        rw [← h1, titsAngle_symm]
        exact hdist_x_ek _ (hM_inv h⁻¹ _ (hmk2 l)) k
      have hc := hD_ge (mk l).1 (hmk1 l) (mk l).2 (hmk2 l)
      have hperim : titsAngle (boundaryAct hcat hiso_H o h (ek k)) (mk l).1 +
          titsAngle (mk l).1 (mk l).2 + titsAngle (mk l).2 (boundaryAct hcat hiso_H o h (ek k)) <
          2 * Real.pi := by
        rw [titsAngle_symm (mk l).2]; linarith [Real.pi_pos, titsAngle_nonneg (mk k).1 (mk k).2]
      rw [tripod_midpoint_dist_tits hinputs hcat hcoc hrank
        (boundaryAct hcat hiso_H o h (ek k)) (mk l).1 (mk l).2 (ek l) hperim (hek1 l) (hek2 l)]
      have hmax : max (titsAngle (boundaryAct hcat hiso_H o h (ek k)) (mk l).1)
          (titsAngle (boundaryAct hcat hiso_H o h (ek k)) (mk l).2) ≤
          D - titsAngle (mk k).1 (mk k).2 / 2 := max_le ha hb
      linarith
    -- Extract a cone-convergent subsequence `ek (φ n) → e`; lower semicontinuity of `titsAngle`
    -- gives `titsAngle (ek k) e → 0` directly!
    have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
    have _ : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
    obtain ⟨e, _, φ, hφ, he_cone⟩ := isCompact_univ.tendsto_subseq (x := ek) (fun _ => Set.mem_univ _)
    have he_ang_le : ∀ k : ℕ, titsAngle (ek k) e ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have htail : ∀ n : ℕ, titsAngle (ek k) (ek (φ (n + N))) ≤ 1 / ((k : ℝ) + 1) + ε := by
        intro n
        have h1 := hdist_ek_el 1 k (φ (n + N))
        rw [boundaryAct_one] at h1
        have hleN : N ≤ φ (n + N) := le_trans (Nat.le_add_left N n) (hφ.id_le (n + N))
        have hinv : 1 / (((φ (n + N) : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hleN 1)
        have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith [hmkD k, hmkD (φ (n + N))]
      have hcone_shift : Tendsto (fun n => ek (φ (n + N))) atTop (nhds e) :=
        he_cone.comp (tendsto_add_atTop_nat N)
      exact titsAngle_le_of_tendsto tendsto_const_nhds hcone_shift htail
    have he_ang : Tendsto (fun k => titsAngle (ek k) e) atTop (nhds 0) :=
      squeeze_zero (fun _ => titsAngle_nonneg _ _) he_ang_le tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨e, fun h => ?_⟩
    have h0 : titsAngle (boundaryAct hcat hiso_H o h e) e = 0 := by
      refine le_antisymm ?_ (titsAngle_nonneg _ _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp he_ang (ε / 3) (by linarith)
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
      let k := max N₁ N₂
      have hk1 : titsAngle (ek k) e < ε / 3 := by
        have := hN₁ k (le_max_left _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (titsAngle_nonneg _ _)] at this
      have hk2 : titsAngle (boundaryAct hcat hiso_H o h (ek k)) (ek k) < ε / 3 := by
        have h1 := hdist_ek_el h k k
        have h2 := hmkD k
        have hinv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_right N₁ N₂) 1)
        linarith
      have t1 := titsAngle_triangle hinputs hcat (boundaryAct hcat hiso_H o h e)
        (boundaryAct hcat hiso_H o h (ek k)) e
      have t2 := titsAngle_triangle hinputs hcat (boundaryAct hcat hiso_H o h (ek k)) (ek k) e
      rw [titsAngle_boundaryAct, titsAngle_symm e (ek k)] at t1
      linarith
    exact (titsAngle_eq_zero_iff hinputs hcat _ _).mp h0
  exact lemma_rt_fixed_of_drift hinputs hact hrank H hfg o μ hsym hgen hmom ⟨ℓ, hℓ, hlin⟩ hfix

/-- General compactness-closure helper: if a compact `K ⊆ hitSupport ν` realizes angle `r`
for `ν × ν`-almost every pair, then EVERY pair `(u, u') ∈ S × S` admits `q ∈ K` with
`∠_T(u, q) ≤ r` and `∠_T(q, u') ≤ π - r`. -/
lemma realized_on_all_of_ae {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ)
    {K : Set (GeodesicRay o)} (hK_comp : IsCompact K) {r : ℝ}
    (hae : letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
      ∀ᵐ p ∂(rw.ν.prod rw.ν), ∃ q ∈ K, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r) :
    ∀ u ∈ hitSupport rw.ν, ∀ v ∈ hitSupport rw.ν,
      ∃ q ∈ K, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : SecondCountableTopology (GeodesicRay o) := ray_secondCountable hcat o
  have _ : BorelSpace (GeodesicRay o × GeodesicRay o) := Prod.borelSpace
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have _ : T2Space (GeodesicRay o) := ray_t2Space o
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  let S := hitSupport rw.ν
  let F : Set ((GeodesicRay o × GeodesicRay o) × GeodesicRay o) :=
    ((S ×ˢ S) ×ˢ K) ∩
    {t | titsAngle t.1.1 t.2 ≤ r} ∩
    {t | titsAngle t.2 t.1.2 ≤ Real.pi - r}
  have hF_comp : IsCompact F := by
    have hprod : IsCompact ((S ×ˢ S) ×ˢ K) :=
      ((isCompact_hitSupport rw.ν).prod (isCompact_hitSupport rw.ν)).prod hK_comp
    have hc1 : IsClosed {t : (GeodesicRay o × GeodesicRay o) × GeodesicRay o |
        titsAngle t.1.1 t.2 ≤ r} :=
      (isClosed_titsAngle_le o r).preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hc2 : IsClosed {t : (GeodesicRay o × GeodesicRay o) × GeodesicRay o |
        titsAngle t.2 t.1.2 ≤ Real.pi - r} :=
      (isClosed_titsAngle_le o (Real.pi - r)).preimage
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact (hprod.inter_right hc1).inter_right hc2
  let E : Set (GeodesicRay o × GeodesicRay o) := Prod.fst '' F
  have hE_cl : IsClosed E := (hF_comp.image continuous_fst).isClosed
  have hS_ae : ∀ᵐ x ∂rw.ν, x ∈ S := by
    rw [ae_iff]; exact measure_hitSupport_compl_eq_zero hcat rw.ν
  have hE_full : (rw.ν.prod rw.ν) Eᶜ = 0 := by
    change (rw.ν.prod rw.ν) {p | ¬ p ∈ E} = 0
    rw [← ae_iff]
    have hf : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.1 ∈ S := Measure.quasiMeasurePreserving_fst.ae hS_ae
    have hs : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.2 ∈ S := Measure.quasiMeasurePreserving_snd.ae hS_ae
    filter_upwards [hf, hs, hae] with p hp1 hp2 ⟨q, hqK, h1, h2⟩
    exact ⟨(p, q), ⟨⟨⟨⟨hp1, hp2⟩, hqK⟩, h1⟩, h2⟩, rfl⟩
  intro u hu v hv
  have huv_E : (u, v) ∈ E := by
    by_contra hnot
    obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ :=
      isOpen_prod_iff.mp hE_cl.isOpen_compl u v hnot
    have hpos : (rw.ν.prod rw.ν) (U ×ˢ V) ≠ 0 := by
      rw [Measure.prod_prod]
      exact mul_ne_zero (hu U hU huU) (hv V hV hvV)
    exact hpos (le_antisymm ((measure_mono hUV).trans hE_full.le) bot_le)
  rcases huv_E with ⟨⟨⟨_, _⟩, q⟩, ⟨⟨⟨_, hqK⟩, h1⟩, h2⟩, heq⟩
  cases heq
  exact ⟨q, hqK, h1, h2⟩

/-- **Lemma 2.6 (`lem:rt_star`)**: Suppose `H` contains no `F₂`. For every antipodal pair
`u, u' ∈ S = hitSupport ν` and every `r ∈ [0, π]`, there exists `q ∈ S` with
`∠_T(u, q) = r` and `∠_T(q, u') = π - r`. -/
theorem lemma_rt_star {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H)
    {u u' : GeodesicRay o} (hu : u ∈ hitSupport rw.ν) (hu' : u' ∈ hitSupport rw.ν)
    (hant : titsAngle u u' = Real.pi)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) Real.pi) :
    ∃ q ∈ hitSupport rw.ν, titsAngle u q = r ∧ titsAngle q u' = Real.pi - r := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hae : ∀ᵐ p ∂(rw.ν.prod rw.ν),
      ∃ q ∈ hitSupport rw.ν, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r := by
    filter_upwards [lemma_rt_full rw hnoF] with p hp
    obtain ⟨q, hqS, h1, h2⟩ := hp.2 r hr
    exact ⟨q, hqS, h1.le, h2.le⟩
  obtain ⟨q, hqS, h1, h2⟩ := realized_on_all_of_ae rw (isCompact_hitSupport rw.ν) hae u hu u' hu'
  have htri := pi_le_titsAngle_add_of_eq_pi hcat hant (p := q)
  exact ⟨q, hqS, by linarith, by linarith⟩

/-- Companion to `lemma_rt_star` for a minimal closed `H`-invariant `M ⊆ S` with `θ_M > π/2`. -/
lemma lemma_rt_star_M {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H)
    {M : Set (GeodesicRay o)} (hM_sub : M ⊆ hitSupport rw.ν)
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M)
    (hM_inv : ∀ h : H, ∀ ξ ∈ M, boundaryAct hcat hiso o h ξ ∈ M)
    {θ_M : ℝ} (hθ_gt : Real.pi / 2 < θ_M) (hθ_hi : θ_M ≤ Real.pi)
    (hconst : letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
      ∀ p ∈ M, ∀ᵐ ξ ∂rw.ν, titsAngle p ξ = θ_M) :
    ∀ u ∈ hitSupport rw.ν, ∀ v ∈ hitSupport rw.ν,
      ∀ r ∈ Set.Icc (Real.pi - θ_M) θ_M,
        ∃ q ∈ M, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  obtain ⟨R, _, _, _, hR_ae, hR_free⟩ :=
    proposition_missing_dist rw M hM_sub hM_ne hM_cl hM_inv θ_M hθ_gt.le hθ_hi hconst
  have hR_eq : R = Set.Icc (Real.pi - θ_M) θ_M := by
    by_contra hne; exact hnoF (hR_free hθ_gt hne)
  intro u hu v hv r hr
  have hae : ∀ᵐ p ∂(rw.ν.prod rw.ν),
      ∃ q ∈ M, titsAngle p.1 q ≤ r ∧ titsAngle q p.2 ≤ Real.pi - r := by
    filter_upwards [hR_ae] with p hp
    have hmem : r ∈ {r ∈ Set.Icc (Real.pi - θ_M) θ_M |
        ∃ q ∈ M, titsAngle p.1 q = r ∧ titsAngle q p.2 = Real.pi - r} := by
      rw [hp.2, hR_eq]; exact hr
    obtain ⟨q, hqM, h1, h2⟩ := hmem.2
    exact ⟨q, hqM, h1.le, h2.le⟩
  exact realized_on_all_of_ae rw hM_cl.isCompact hae u hu v hv

end LemmaRTHalfPiAndStar

/-! ### Section 5: `prop:rt_arcs` (Geodesics in the Limit Set) -/

section PropositionRTArcs

/-- Helper: If two rays `ξ, η` stay within bounded distance of opposite ends of a geodesic line
`σ`, then `titsAngle ξ η = π`. -/
private lemma titsAngle_eq_pi_of_line {X : Type*} [MetricSpace X] {o : X}
    {ξ η : GeodesicRay o} {σ : ℝ → X} (hσ : IsGeodesicLine σ)
    (h1 : ∃ B : ℝ, ∀ t : NNReal, dist (ξ t) (σ t) ≤ B)
    (h2 : ∃ B : ℝ, ∀ t : NNReal, dist (η t) (σ (-t)) ≤ B) :
    titsAngle ξ η = Real.pi := by
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  rw [titsAngle_eq_pi_iff]
  apply le_antisymm (ciSup_le (titsAngle_ratio_le_one ξ η))
  by_contra hlt
  push Not at hlt
  let δ : ℝ := 1 - ⨆ t : Set.Ioi (0 : ℝ),
    dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let T : ℝ := max 1 ((|B₁| + |B₂| + 1) / δ)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hle := le_ciSup (titsAngle_ratio_bddAbove ξ η) ⟨T, hT_pos⟩
  have hline : dist (σ T) (σ (-T)) = 2 * T := by
    rw [hσ T (-T), show T - (-T) = 2 * T by ring, abs_of_pos (by linarith)]
  have htri1 := dist_triangle (σ T) (ξ ⟨T, hT_pos.le⟩) (σ (-T))
  have htri2 := dist_triangle (ξ ⟨T, hT_pos.le⟩) (η ⟨T, hT_pos.le⟩) (σ (-T))
  rw [dist_comm (σ T) (ξ ⟨T, hT_pos.le⟩)] at htri1
  have hd_ge : 2 * T - (|B₁| + |B₂|) ≤ dist (ξ ⟨T, hT_pos.le⟩) (η ⟨T, hT_pos.le⟩) := by
    have ha : dist (ξ ⟨T, hT_pos.le⟩) (σ T) ≤ |B₁| := le_trans (hB₁ ⟨T, hT_pos.le⟩) (le_abs_self B₁)
    have hb : dist (η ⟨T, hT_pos.le⟩) (σ (-T)) ≤ |B₂| := le_trans (hB₂ ⟨T, hT_pos.le⟩) (le_abs_self B₂)
    linarith
  have hrat : 1 - (|B₁| + |B₂|) / (2 * T) ≤
      dist (ξ ⟨T, hT_pos.le⟩) (η ⟨T, hT_pos.le⟩) / (2 * T) := by
    have hrew : (2 * T - (|B₁| + |B₂|)) / (2 * T) = 1 - (|B₁| + |B₂|) / (2 * T) := by
      field_simp [hT_pos.ne']
    rw [← hrew]; exact div_le_div_of_nonneg_right hd_ge (by linarith)
  have hsmall : (|B₁| + |B₂|) / (2 * T) < δ := by
    have h1 : |B₁| + |B₂| + 1 ≤ T * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [abs_nonneg B₁, abs_nonneg B₂]
  dsimp [δ] at hle hsmall
  linarith

/-- **Proposition 2.9 (`prop:rt_arcs`)**: Suppose `H` contains no `F₂` and `M ⊆ S = hitSupport ν`
is a minimal nonempty closed `H`-invariant subset with constancy angle `θ_M`. Then `θ_M > π/2`,
and for every antipodal pair `p, ζ ∈ S`, there exists a Tits geodesic `γ : [0, π] → ∂_T X` from
`p` to `ζ` with `γ([0, π]) ⊆ S` and `γ([π - θ_M, θ_M]) ⊆ M`. -/
theorem proposition_rt_arcs {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs)
    (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) [Countable H] (hfg : Group.FG H) (o : X)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o) (ℓ : ℝ) (hℓ : 0 < ℓ) (hlin : HasLinearDrift μ o ℓ)
    (rw : RandomWalkHittingData hact.1 (fun h : H => hact.2.1 h.1) o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H)
    (M : Set (GeodesicRay o)) (hM_sub : M ⊆ hitSupport rw.ν)
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M)
    (hM_inv : ∀ h : H, ∀ ξ ∈ M, boundaryAct hact.1 (fun h : H => hact.2.1 h.1) o h ξ ∈ M)
    (θ_M : ℝ) (hθ_lo : Real.pi / 2 ≤ θ_M) (hθ_hi : θ_M ≤ Real.pi)
    (hconst : letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
      ∀ p ∈ M, ∀ᵐ ξ ∂rw.ν, titsAngle p ξ = θ_M)
    (hupper : ∀ ξ ∈ hitSupport rw.ν, ∀ p ∈ M, titsAngle ξ p ≤ θ_M) :
    Real.pi / 2 < θ_M ∧
    ∀ p ∈ hitSupport rw.ν, ∀ ζ ∈ hitSupport rw.ν, titsAngle p ζ = Real.pi →
      ∃ γ : ℝ → GeodesicRay o,
        IsTitsGeodesic p ζ Real.pi γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, γ t ∈ hitSupport rw.ν) ∧
        (∀ t ∈ Set.Icc (Real.pi - θ_M) θ_M, γ t ∈ M) := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : SecondCountableTopology (GeodesicRay o) := ray_secondCountable hact.1 o
  have _ : BorelSpace (GeodesicRay o × GeodesicRay o) := Prod.borelSpace
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have _ : T2Space (GeodesicRay o) := ray_t2Space o
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hcat : IsCAT0 X := hact.1
  have hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X :=
    ⟨Γ, inferInstance, inferInstance, hact.2.1, hact.2.2.2⟩
  let S := hitSupport rw.ν
  have hS_cl : IsClosed S := isClosed_hitSupport rw.ν
  have hS_comp : IsCompact S := hS_cl.isCompact
  have hM_comp : IsCompact M := hM_cl.isCompact
  -- Step 0: `θ_M > π / 2` by `lemma_rt_half_pi`.
  have hθ_gt : Real.pi / 2 < θ_M := by
    refine lt_of_le_of_ne hθ_lo (fun heq => hnoF ?_)
    have hdiam : ∀ p ∈ M, ∀ q ∈ M, titsAngle p q ≤ Real.pi / 2 := fun p hp q hq => by
      rw [heq]; exact hupper p (hM_sub hp) q hq
    exact lemma_rt_half_pi hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw
      M hM_ne hM_inv hdiam
  refine ⟨hθ_gt, fun p hp ζ hζ hant => ?_⟩
  -- Realization on all of `S × S` for `S` and `M`.
  have hreal_S : ∀ u ∈ S, ∀ v ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ q ∈ S, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r := by
    intro u hu v hv r hr
    have hae : ∀ᵐ pair ∂(rw.ν.prod rw.ν),
        ∃ q ∈ S, titsAngle pair.1 q ≤ r ∧ titsAngle q pair.2 ≤ Real.pi - r := by
      filter_upwards [lemma_rt_full rw hnoF] with pair hpair
      obtain ⟨q, hqS, h1, h2⟩ := hpair.2 r hr
      exact ⟨q, hqS, h1.le, h2.le⟩
    exact realized_on_all_of_ae rw hS_comp hae u hu v hv
  have hreal_M : ∀ u ∈ S, ∀ v ∈ S, ∀ r ∈ Set.Icc (Real.pi - θ_M) θ_M,
      ∃ q ∈ M, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r :=
    lemma_rt_star_M rw hnoF hM_sub hM_ne hM_cl hM_inv hθ_gt hθ_hi hconst
  -- Density of antipodal pairs in `S × S`.
  have hdense_ant : S ×ˢ S ⊆ closure {pair : GeodesicRay o × GeodesicRay o |
      pair.1 ∈ S ∧ pair.2 ∈ S ∧ titsAngle pair.1 pair.2 = Real.pi} := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [mem_closure_iff]
    intro W hW huvW
    obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ := isOpen_prod_iff.mp hW u v huvW
    have hpos : (rw.ν.prod rw.ν) (U ×ˢ V) ≠ 0 := by
      rw [Measure.prod_prod]; exact mul_ne_zero (hu U hU huU) (hv V hV hvV)
    have hS_ae : ∀ᵐ x ∂rw.ν, x ∈ S := by
      rw [ae_iff]; exact measure_hitSupport_compl_eq_zero hcat rw.ν
    have hfull : (rw.ν.prod rw.ν) {pair | pair.1 ∈ S ∧ pair.2 ∈ S ∧ titsAngle pair.1 pair.2 = Real.pi}ᶜ = 0 := by
      change (rw.ν.prod rw.ν) {pair | ¬ (pair.1 ∈ S ∧ pair.2 ∈ S ∧ titsAngle pair.1 pair.2 = Real.pi)} = 0
      rw [← ae_iff]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS_ae,
        Measure.quasiMeasurePreserving_snd.ae hS_ae, rw.antipodal_ae] with pair h1 h2 h3
      exact ⟨h1, h2, h3⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ×ˢ V ⊆ {pair : GeodesicRay o × GeodesicRay o |
        pair.1 ∈ S ∧ pair.2 ∈ S ∧ titsAngle pair.1 pair.2 = Real.pi}ᶜ := fun x hx hxA => by
      have : x ∈ W ∩ {pair | pair.1 ∈ S ∧ pair.2 ∈ S ∧ titsAngle pair.1 pair.2 = Real.pi} :=
        ⟨hUV hx, hxA⟩
      rw [hemp] at this; exact this
    exact hpos (le_antisymm ((measure_mono hsub).trans hfull.le) bot_le)
  -- Step 1: Every compact-ball geodesic-line locus `A_k` has empty interior in `S × S`.
  have hAk_empty : ∀ (k : ℕ), interior ({pair : S ×ˢ S |
      ∃ σ : ℝ → X, IsGeodesicLine σ ∧ dist o (σ 0) ≤ k ∧
        (∃ B : ℝ, ∀ t : NNReal, dist (pair.1.1 t) (σ t) ≤ B) ∧
        (∃ B : ℝ, ∀ t : NNReal, dist (pair.1.2 t) (σ (-t)) ≤ B)}) = ∅ := by
    intro k
    ext pair
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hmem
    rw [mem_interior_iff_mem_nhds, nhds_induced] at hmem
    rcases Filter.mem_comap.mp hmem with ⟨U, hU_nhds, hU_sub⟩
    rcases mem_nhds_prod_iff.mp hU_nhds with ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩
    rcases mem_nhds_iff.mp hW₁_nhds with ⟨V, hV_sub, hV_open, hu_V⟩
    have huS : pair.1.1 ∈ S := pair.2.1
    have hvS : pair.1.2 ∈ S := pair.2.2
    let F : ℕ → Set (GeodesicRay o) := fun n =>
      S ∩ {ξ : GeodesicRay o | titsAngle pair.1.1 ξ ≤ Real.pi / ((n : ℝ) + 2)} ∩ Vᶜ
    have hF_cl : ∀ n : ℕ, IsClosed (F n) := fun n =>
      (hS_cl.inter (isClosed_titsAngle_right_le o pair.1.1 (Real.pi / ((n : ℝ) + 2)))).inter
        hV_open.isClosed_compl
    have hF_inter_empty : (⋂ n : ℕ, F n) = ∅ := by
      ext ξ
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hall
      have hle0 : titsAngle pair.1.1 ξ ≤ 0 := by
        by_contra hpos; push Not at hpos
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hpos Real.pi_pos)
        have h1 : titsAngle pair.1.1 ξ ≤ Real.pi / ((N : ℝ) + 2) := (hall N).1.2
        have hlt1 : 1 / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hlt2 := (lt_div_iff₀ Real.pi_pos).mp (lt_trans hlt1 hN)
        linarith [show 1 / ((N : ℝ) + 2) * Real.pi = Real.pi / ((N : ℝ) + 2) by ring]
      have hξ_eq : ξ = pair.1.1 :=
        ((titsAngle_eq_zero_iff hinputs hcat pair.1.1 ξ).mp
          (le_antisymm hle0 (titsAngle_nonneg _ _))).symm
      exact (hall 0).2 (hξ_eq ▸ hu_V)
    have hF_empty_ex : ∃ N : ℕ, F N = ∅ := by
      have hdisj : Disjoint S (⋂ n : ℕ, F n) := by rw [hF_inter_empty]; exact disjoint_bot_right
      obtain ⟨T, hT⟩ := hS_comp.elim_finite_subfamily_closed F hF_cl hdisj
      let N : ℕ := T.sup id
      refine ⟨N, ?_⟩
      ext ξ; simp only [Set.mem_empty_iff_false, iff_false]
      intro hξN
      have hξ_in_T : ξ ∈ ⋂ n ∈ T, F n := by
        refine Set.mem_iInter₂.mpr fun n hn => ⟨⟨hξN.1.1, ?_⟩, hξN.2⟩
        have hle : n ≤ N := Finset.le_sup (f := id) hn
        have hdiv : Real.pi / ((N : ℝ) + 2) ≤ Real.pi / ((n : ℝ) + 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hle 2)
        exact le_trans hξN.1.2 hdiv
      exact Set.disjoint_left.mp hT hξN.1.1 hξ_in_T
    obtain ⟨N, hFN⟩ := hF_empty_ex
    let r : ℝ := Real.pi / ((N : ℝ) + 2)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_le : r ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) N])
    obtain ⟨q, hqS, huq, hqv⟩ := hreal_S pair.1.1 huS pair.1.2 hvS r ⟨hr_pos.le, hr_le⟩
    have hq_in_V : q ∈ V := by
      by_contra hnotV
      have hmemFN : q ∈ F N := ⟨⟨hqS, huq⟩, hnotV⟩
      rw [hFN] at hmemFN; exact hmemFN
    let qpair : S ×ˢ S := ⟨(q, pair.1.2), ⟨hqS, hvS⟩⟩
    have hqv_mem_U : qpair.1 ∈ U := hW_sub ⟨hV_sub hq_in_V, mem_of_mem_nhds hW₂_nhds⟩
    obtain ⟨σ, hσ, _, h1, h2⟩ := hU_sub hqv_mem_U
    have hpi := titsAngle_eq_pi_of_line hσ h1 h2
    dsimp [qpair] at hpi
    linarith
  -- Steps 2–4: Extract the midpoint `w` and hemisphere-bounded witnesses via `Busemann.midpoint_from_empty_interior`!
  obtain ⟨w, hwp_le, hwζ_le, hqS, hqM⟩ :=
    midpoint_from_empty_interior hcat S M θ_M hS_comp hM_comp hM_sub
      (fun u _ v _ q _ => titsAngle_triangle hinputs hcat u q v)
      hdense_ant hreal_M hreal_S hAk_empty p ζ hp hζ hant
  have hpw_le : titsAngle p w ≤ Real.pi / 2 := by rw [titsAngle_symm]; exact hwp_le
  have htri_pwζ := titsAngle_triangle hinputs hcat p w ζ
  have hpw : titsAngle p w = Real.pi / 2 := by linarith
  have hwζ : titsAngle w ζ = Real.pi / 2 := by linarith
  have hgeod := (hinputs.bh99_cat1_tits o hcat).2.2.2.2.2.2.2.1
  obtain ⟨γ₁, hγ₁, _⟩ := hgeod p w (by linarith [Real.pi_pos])
  obtain ⟨γ₂, hγ₂, _⟩ := hgeod w ζ (by linarith [Real.pi_pos])
  have hγ₁' : IsTitsGeodesic p w (Real.pi / 2) γ₁ := hpw ▸ hγ₁
  have hγ₂' : IsTitsGeodesic w ζ (Real.pi / 2) γ₂ := hwζ ▸ hγ₂
  have hd_pζ : ENNReal.ofReal (Real.pi / 2 + Real.pi / 2) ≤ titsDist p ζ := by
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
    by_contra hlt_d; push Not at hlt_d
    have h1 := ((hinputs.bh99_cat1_tits o hcat).2.2.2.2.1 p ζ).1 hlt_d
    rw [h1, hant] at hlt_d; exact lt_irrefl _ hlt_d
  let γ : ℝ → GeodesicRay o := fun t => if t ≤ Real.pi / 2 then γ₁ t else γ₂ (t - Real.pi / 2)
  have hγ : IsTitsGeodesic p ζ Real.pi γ := by
    have := isTitsGeodesic_concat hinputs hcat hγ₁' hγ₂' hd_pζ
    rwa [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at this
  -- Step 5: Any `q` with `∠_T(p, q) = r ∈ (0, π) \ {π/2}`, `∠_T(q, ζ) = π - r`, and
  -- `∠_T(w, q) ≤ π / 2` MUST equal `γ r`!
  have hforce : ∀ r ∈ Set.Ioo (0 : ℝ) Real.pi, r ≠ Real.pi / 2 → ∀ q : GeodesicRay o,
      titsAngle p q = r → titsAngle q ζ = Real.pi - r → titsAngle w q ≤ Real.pi / 2 →
      q = γ r := by
    intro r hr hne_half q hpq hqζ hwq
    rcases lt_or_gt_of_ne hne_half with hlt_half | hgt_half
    · have hperim : titsAngle w p + titsAngle p q + titsAngle q w < 2 * Real.pi := by
        rw [titsAngle_symm q w]; linarith [Real.pi_pos]
      obtain ⟨m, hwp_m, hpq_m, hqw_m⟩ := lemma_rt_tripod hinputs hcat hcoc hrank w p q hperim
      have hpw_m : titsAngle p w = titsAngle p m + titsAngle m w := by
        rw [titsAngle_symm w p, titsAngle_symm w m, titsAngle_symm m p] at hwp_m; linarith
      have hpm_pos : 0 < titsAngle p m := by
        rw [titsAngle_symm q w, titsAngle_symm q m] at hqw_m
        linarith [hr.1]
      have hmζ : titsAngle m ζ = Real.pi - titsAngle p m := by
        have t1 := titsAngle_triangle hinputs hcat m q ζ
        have t2 := titsAngle_triangle hinputs hcat p m ζ
        linarith
      have hmζ_lt : titsAngle m ζ < Real.pi := by linarith
      have hm_eq_γ₁ : γ₁ (titsAngle p m) = m :=
        isTitsGeodesic_passes_through hinputs hcat hγ₁ (by linarith [Real.pi_pos]) hpw_m
      have hpm_le : titsAngle p m ≤ Real.pi / 2 := by linarith [titsAngle_nonneg m w]
      have hδ₁ : IsTitsGeodesic m ζ (titsAngle m ζ) (fun t => γ (titsAngle p m + t)) := by
        refine ⟨titsAngle_nonneg m ζ, ?_, ?_, fun s hs t ht => ?_⟩
        · simp [γ, hpm_le, hm_eq_γ₁]
        · dsimp only
          rw [show titsAngle p m + titsAngle m ζ = Real.pi by linarith, hγ.2.2.1]
        · have hs' : titsAngle p m + s ∈ Set.Icc (0 : ℝ) Real.pi :=
            ⟨by linarith [hs.1, titsAngle_nonneg p m], by linarith [hs.2]⟩
          have ht' : titsAngle p m + t ∈ Set.Icc (0 : ℝ) Real.pi :=
            ⟨by linarith [ht.1, titsAngle_nonneg p m], by linarith [ht.2]⟩
          rw [hγ.2.2.2 _ hs' _ ht']
          congr 2; ring
      have hmq_lt : titsAngle m q < Real.pi := by linarith [titsAngle_nonneg p m, Real.pi_pos]
      have hqζ_lt : titsAngle q ζ < Real.pi := by linarith [hr.1]
      obtain ⟨α', hα', _⟩ := hgeod m q hmq_lt
      obtain ⟨β', hβ', _⟩ := hgeod q ζ hqζ_lt
      have hd_mζ : ENNReal.ofReal (titsAngle m q + titsAngle q ζ) ≤ titsDist m ζ := by
        rw [show titsAngle m q + titsAngle q ζ = titsAngle m ζ by linarith,
          titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hcat hmζ_lt]
      have hδ₂ := isTitsGeodesic_concat hinputs hcat hα' hβ' hd_mζ
      rw [show titsAngle m q + titsAngle q ζ = titsAngle m ζ by linarith] at hδ₂
      obtain ⟨γ₀, _, huniq⟩ := hgeod m ζ hmζ_lt
      have hu1 := huniq _ hδ₁ (titsAngle m q) ⟨titsAngle_nonneg m q, by linarith [titsAngle_nonneg q ζ]⟩
      have hu2 := huniq _ hδ₂ (titsAngle m q) ⟨titsAngle_nonneg m q, by linarith [titsAngle_nonneg q ζ]⟩
      have hsum_r : titsAngle p m + titsAngle m q = r := by linarith
      rw [hsum_r] at hu1
      have hq_eq : γ r = q := by
        rw [hu1, ← hu2]; simp [hα'.2.2.1]
      exact hq_eq.symm
    · have hperim : titsAngle w ζ + titsAngle ζ q + titsAngle q w < 2 * Real.pi := by
        rw [titsAngle_symm ζ q, titsAngle_symm q w]; linarith [Real.pi_pos]
      obtain ⟨m, hwζ_m, hζq_m, hqw_m⟩ := lemma_rt_tripod hinputs hcat hcoc hrank w ζ q hperim
      have hζm_pos : 0 < titsAngle ζ m := by
        rw [titsAngle_symm ζ q] at hζq_m
        rw [titsAngle_symm q w, titsAngle_symm q m, titsAngle_symm m w] at hqw_m
        rw [titsAngle_symm m ζ] at hwζ_m
        linarith [hr.2]
      have hpm : titsAngle p m = Real.pi - titsAngle ζ m := by
        have t1 := titsAngle_triangle hinputs hcat p q m
        have t2 := titsAngle_triangle hinputs hcat p m ζ
        rw [titsAngle_symm ζ q, titsAngle_symm m q] at hζq_m
        rw [titsAngle_symm m ζ] at t2
        linarith
      have hpm_lt : titsAngle p m < Real.pi := by linarith
      have hm_eq_γ₂ : γ₂ (titsAngle w m) = m :=
        isTitsGeodesic_passes_through hinputs hcat hγ₂ (by linarith [Real.pi_pos]) hwζ_m
      have hwm_val : titsAngle w m = titsAngle p m - Real.pi / 2 := by
        rw [titsAngle_symm m ζ] at hwζ_m; linarith
      have hδ₁ : IsTitsGeodesic p m (titsAngle p m) γ := by
        refine ⟨titsAngle_nonneg p m, hγ.2.1, ?_, fun s hs t ht =>
          hγ.2.2.2 s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩⟩
        by_cases hhalf : titsAngle p m ≤ Real.pi / 2
        · have hwm0 : titsAngle w m = 0 := by linarith [titsAngle_nonneg w m]
          have hwm_eq : w = m := (titsAngle_eq_zero_iff hinputs hcat w m).mp hwm0
          have hpm_eq : titsAngle p m = Real.pi / 2 := by linarith
          simp [γ, hpm_eq, hγ₁'.2.2.1, hwm_eq]
        · simp only [γ, hhalf, ↓reduceIte]
          rw [← hwm_val, hm_eq_γ₂]
      have hpm_split : titsAngle p m = titsAngle p q + titsAngle q m := by
        rw [titsAngle_symm ζ q, titsAngle_symm m q] at hζq_m; linarith
      have hpq_lt : titsAngle p q < Real.pi := by linarith [hr.2]
      have hqm_lt : titsAngle q m < Real.pi := by linarith [titsAngle_nonneg p q]
      obtain ⟨α', hα', _⟩ := hgeod p q hpq_lt
      obtain ⟨β', hβ', _⟩ := hgeod q m hqm_lt
      have hd_pm : ENNReal.ofReal (titsAngle p q + titsAngle q m) ≤ titsDist p m := by
        rw [← hpm_split, titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hcat hpm_lt]
      have hδ₂ := isTitsGeodesic_concat hinputs hcat hα' hβ' hd_pm
      rw [← hpm_split] at hδ₂
      obtain ⟨γ₀, _, huniq⟩ := hgeod p m hpm_lt
      have hu1 := huniq γ hδ₁ r ⟨hr.1.le, by linarith [titsAngle_nonneg q m]⟩
      have hu2 := huniq _ hδ₂ r ⟨hr.1.le, by linarith [titsAngle_nonneg q m]⟩
      have hq_eq : γ r = q := by
        rw [hu1, ← hu2]; simp only [hpq, le_rfl, ↓reduceIte]; rw [← hpq, hα'.2.2.1]
      exact hq_eq.symm
  -- Helper: limit of `γ (r_n)` in the cone topology when `r_n → t` in `[0, π]`.
  have hγ_tendsto_cone : ∀ {u : ℕ → ℝ} {t : ℝ},
      (∀ n, u n ∈ Set.Icc (0 : ℝ) Real.pi) → t ∈ Set.Icc (0 : ℝ) Real.pi →
      Tendsto u atTop (nhds t) → Tendsto (fun n => γ (u n)) atTop (nhds (γ t)) := by
    intro u t hu ht hlim
    refine tendsto_cone_of_tendsto_titsAngle ?_
    refine squeeze_zero (fun _ => titsAngle_nonneg _ _)
      (fun n => titsAngle_le_of_isTitsGeodesic hinputs hcat hγ (hu n) ht) ?_
    simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hlim
  -- Conclude `γ([0, π]) ⊆ S` and `γ([π - θ_M, θ_M]) ⊆ M` by closedness!
  refine ⟨γ, hγ, ?_, ?_⟩
  · intro t ht
    by_cases h0 : t = 0
    · subst h0; rw [hγ.2.1]; exact hp
    by_cases hpi : t = Real.pi
    · subst hpi; rw [hγ.2.2.1]; exact hζ
    by_cases hhalf : t = Real.pi / 2
    · subst hhalf
      let u : ℕ → ℝ := fun n => Real.pi / 2 - Real.pi / (2 * ((n : ℝ) + 2))
      have hu_oo : ∀ n, u n ∈ Set.Ioo (0 : ℝ) Real.pi := fun n => by
        have hpos : 0 < Real.pi / (2 * ((n : ℝ) + 2)) := by positivity
        have hlt : Real.pi / (2 * ((n : ℝ) + 2)) < Real.pi / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [Real.pi_pos]⟩
      have hu_ne : ∀ n, u n ≠ Real.pi / 2 := fun n => by
        have hpos : 0 < Real.pi / (2 * ((n : ℝ) + 2)) := by positivity
        dsimp [u]; linarith
      have hu_lim : Tendsto u atTop (nhds (Real.pi / 2)) := by
        have h0' : Tendsto (fun n : ℕ => Real.pi / (2 * ((n : ℝ) + 2))) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos
            (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
        simpa [u] using tendsto_const_nhds.sub h0'
      refine hS_cl.mem_of_tendsto (hγ_tendsto_cone (fun n => ⟨(hu_oo n).1.le, (hu_oo n).2.le⟩)
        ht hu_lim) (Eventually.of_forall fun n => ?_)
      obtain ⟨q, hqS', hpq, hqζ, hwq⟩ := hqS (u n) ⟨(hu_oo n).1.le, (hu_oo n).2.le⟩
      rwa [← hforce (u n) (hu_oo n) (hu_ne n) q hpq hqζ hwq]
    · have ht_oo : t ∈ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 hpi⟩
      obtain ⟨q, hqS', hpq, hqζ, hwq⟩ := hqS t ht
      rwa [← hforce t ht_oo hhalf q hpq hqζ hwq]
  · intro t ht
    by_cases h_good : t ∈ Set.Ioo (0 : ℝ) Real.pi ∧ t ≠ Real.pi / 2
    · obtain ⟨q, hqM', hpq, hqζ, hwq⟩ := hqM t ht
      rwa [← hforce t h_good.1 h_good.2 q hpq hqζ hwq]
    · -- `t` is one of `{0, π/2, π}`; approximate `t` from within `(π - θ_M, θ_M) \ {π/2}`.
      have ht_in : t ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [ht.1, hθ_hi], by linarith [ht.2, hθ_hi]⟩
      have hex_seq : ∃ u : ℕ → ℝ, (∀ n, u n ∈ Set.Ioo (0 : ℝ) Real.pi ∧ u n ≠ Real.pi / 2 ∧
          u n ∈ Set.Icc (Real.pi - θ_M) θ_M) ∧ Tendsto u atTop (nhds t) := by
        by_cases hlt_half : t < Real.pi / 2
        · let δ : ℝ := Real.pi / 2 - t
          have hδ : 0 < δ := by dsimp [δ]; linarith
          refine ⟨fun n => t + δ / ((n : ℝ) + 2), fun n => ?_, ?_⟩
          · have hpos : 0 < δ / ((n : ℝ) + 2) := by positivity
            have hlt : δ / ((n : ℝ) + 2) < δ :=
              div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨⟨by linarith [ht_in.1], by dsimp [δ] at hlt; linarith [Real.pi_pos]⟩,
              by dsimp [δ] at hlt; linarith,
              ⟨by linarith [ht.1], by dsimp [δ] at hlt; linarith⟩⟩
          · have h0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
            simpa using tendsto_const_nhds.add h0
        · by_cases heq_half : t = Real.pi / 2
          · subst heq_half
            let δ : ℝ := θ_M - Real.pi / 2
            have hδ : 0 < δ := by dsimp [δ]; linarith
            refine ⟨fun n => Real.pi / 2 + δ / ((n : ℝ) + 2), fun n => ?_, ?_⟩
            · have hpos : 0 < δ / ((n : ℝ) + 2) := by positivity
              have hlt : δ / ((n : ℝ) + 2) < δ :=
                div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact ⟨⟨by linarith [Real.pi_pos], by dsimp [δ] at hlt; linarith⟩,
                by linarith,
                ⟨by linarith, by dsimp [δ] at hlt; linarith⟩⟩
            · have h0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop
                  (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
              simpa using tendsto_const_nhds.add h0
          · have hgt_half : Real.pi / 2 < t := lt_of_le_of_ne (not_lt.mp hlt_half) (Ne.symm heq_half)
            let δ : ℝ := t - Real.pi / 2
            have hδ : 0 < δ := by dsimp [δ]; linarith
            refine ⟨fun n => t - δ / ((n : ℝ) + 2), fun n => ?_, ?_⟩
            · have hpos : 0 < δ / ((n : ℝ) + 2) := by positivity
              have hlt : δ / ((n : ℝ) + 2) < δ :=
                div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact ⟨⟨by dsimp [δ] at hlt; linarith [Real.pi_pos], by linarith [ht_in.2]⟩,
                by dsimp [δ] at hlt; linarith,
                ⟨by dsimp [δ] at hlt; linarith, by linarith [ht.2]⟩⟩
            · have h0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop
                  (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
              simpa using tendsto_const_nhds.sub h0
      obtain ⟨u, hu_prop, hu_lim⟩ := hex_seq
      refine hM_cl.mem_of_tendsto (hγ_tendsto_cone
        (fun n => ⟨(hu_prop n).1.1.le, (hu_prop n).1.2.le⟩) ht_in hu_lim)
        (Eventually.of_forall fun n => ?_)
      obtain ⟨q, hqM', hpq, hqζ, hwq⟩ := hqM (u n) (hu_prop n).2.2
      rwa [← hforce (u n) (hu_prop n).1 (hu_prop n).2.1 q hpq hqζ hwq]

end PropositionRTArcs

/-! ### Section 6: `lem:rt_two`, `lem:rt_constant`, and `prop:rt_minimal` -/

section Section23

/-- Curve-length superadditivity: for `a ≤ c ≤ b`,
`titsCurveLength γ a c + titsCurveLength γ c b ≤ titsCurveLength γ a b`. -/
private lemma titsCurveLength_add_le {X : Type*} [MetricSpace X] {o : X}
    (γ : ℝ → GeodesicRay o) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    titsCurveLength γ a c + titsCurveLength γ c b ≤ titsCurveLength γ a b := by
  let Part (x y : ℝ) := {p : Σ n : ℕ, Fin (n + 1) → ℝ //
    Monotone p.2 ∧ p.2 0 = x ∧ p.2 (Fin.last p.1) = y}
  let psum {x y : ℝ} (p : Part x y) : ENNReal :=
    ∑ i : Fin p.1.1, ENNReal.ofReal (titsAngle (γ (p.1.2 i.castSucc)) (γ (p.1.2 i.succ)))
  have hlen_eq : ∀ x y : ℝ, titsCurveLength γ x y = ⨆ p : Part x y, psum p := by
    intro x y
    unfold titsCurveLength
    apply le_antisymm
    · refine iSup_le fun n => iSup_le fun P => iSup_le fun hPm => iSup_le fun hP0 => iSup_le fun hP1 => ?_
      exact le_iSup_of_le ⟨⟨n, P⟩, hPm, hP0, hP1⟩ le_rfl
    · refine iSup_le fun p => ?_
      exact le_iSup_of_le p.1.1 (le_iSup_of_le p.1.2 (le_iSup_of_le p.2.1
        (le_iSup_of_le p.2.2.1 (le_iSup_of_le p.2.2.2 le_rfl))))
  have hne : ∀ {x y : ℝ}, x ≤ y → Nonempty (Part x y) := fun {x y} hxy =>
    ⟨⟨⟨1, ![x, y]⟩, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl⟩⟩
  have _ : Nonempty (Part a c) := hne hac
  have _ : Nonempty (Part c b) := hne hcb
  rw [hlen_eq a c, hlen_eq c b, ENNReal.iSup_add]
  refine iSup_le fun p₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun p₂ => ?_
  rcases p₁ with ⟨⟨n₁, P₁⟩, hP₁m, hP₁0, hP₁1⟩
  rcases p₂ with ⟨⟨n₂, P₂⟩, hP₂m, hP₂0, hP₂1⟩
  dsimp only at hP₁m hP₁0 hP₁1 hP₂m hP₂0 hP₂1
  dsimp only [psum]
  unfold titsCurveLength
  let P : Fin (n₁ + n₂ + 1) → ℝ := fun k =>
    if h : k.1 ≤ n₁ then P₁ ⟨k.1, Nat.lt_succ_of_le h⟩
    else P₂ ⟨k.1 - n₁, by omega⟩
  have hPm : Monotone P := by
    intro i j hij
    dsimp only [P]
    split_ifs with hi hj hj
    · exact hP₁m (Fin.mk_le_mk.mpr hij)
    · have h1 : P₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ P₁ (Fin.last n₁) :=
        hP₁m (Fin.mk_le_mk.mpr hi)
      have h2 : P₂ 0 ≤ P₂ ⟨j.1 - n₁, by omega⟩ :=
        hP₂m (Fin.mk_le_mk.mpr (Nat.zero_le _))
      rw [hP₁1] at h1; rw [hP₂0] at h2; exact h1.trans h2
    · exfalso; exact hi (le_trans hij hj)
    · exact hP₂m (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij n₁))
  have hP0 : P 0 = a := by simp only [P, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hP₁0
  have hP1 : P (Fin.last (n₁ + n₂)) = b := by
    dsimp only [P]
    by_cases h : n₁ + n₂ ≤ n₁
    · have hn₂ : n₂ = 0 := by omega
      simp only [Fin.val_last, h, ↓reduceDIte]
      have hlast : (⟨n₁ + n₂, Nat.lt_succ_of_le h⟩ : Fin (n₁ + 1)) = Fin.last n₁ := by
        ext; simp [hn₂]
      rw [hlast, hP₁1]
      have hlast2 : (Fin.last n₂ : Fin (n₂ + 1)) = 0 := by ext; simp [hn₂]
      rw [hlast2, hP₂0] at hP₂1
      exact hP₂1
    · simp only [Fin.val_last, h, ↓reduceDIte]
      have hlast : (⟨n₁ + n₂ - n₁, by omega⟩ : Fin (n₂ + 1)) = Fin.last n₂ := by
        ext; simp
      rw [hlast, hP₂1]
  have hsum : (∑ i : Fin n₁, ENNReal.ofReal (titsAngle (γ (P₁ i.castSucc)) (γ (P₁ i.succ)))) +
      (∑ j : Fin n₂, ENNReal.ofReal (titsAngle (γ (P₂ j.castSucc)) (γ (P₂ j.succ)))) =
      ∑ k : Fin (n₁ + n₂), ENNReal.ofReal (titsAngle (γ (P k.castSucc)) (γ (P k.succ))) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : P (Fin.castAdd n₂ i).castSucc = P₁ i.castSucc := by
        dsimp only [P]; simp only [Fin.val_castSucc, Fin.val_castAdd, Nat.le_of_lt i.2, ↓reduceDIte]; rfl
      have h2 : P (Fin.castAdd n₂ i).succ = P₁ i.succ := by
        dsimp only [P]; simp only [Fin.val_succ, Fin.val_castAdd, Nat.succ_le_of_lt i.2, ↓reduceDIte]; rfl
      rw [h1, h2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : P (Fin.natAdd n₁ j).castSucc = P₂ j.castSucc := by
        dsimp only [P]
        by_cases hj : n₁ + j.1 ≤ n₁
        · have hj0 : j.1 = 0 := by omega
          simp only [Fin.val_castSucc, Fin.val_natAdd, hj, ↓reduceDIte]
          have hlast : (⟨n₁ + j.1, Nat.lt_succ_of_le hj⟩ : Fin (n₁ + 1)) = Fin.last n₁ := by
            ext; simp [hj0]
          have hj_zero : j.castSucc = 0 := by ext; exact hj0
          rw [hlast, hP₁1, hj_zero, hP₂0]
        · simp only [Fin.val_castSucc, Fin.val_natAdd, hj, ↓reduceDIte]
          congr 1; ext; simp
      have h2 : P (Fin.natAdd n₁ j).succ = P₂ j.succ := by
        dsimp only [P]
        have hgt : ¬ (n₁ + j.1 + 1 ≤ n₁) := by omega
        simp only [Fin.val_succ, Fin.val_natAdd, hgt, ↓reduceDIte]
        congr 1; ext; simp only [Fin.val_succ]; omega
      rw [h1, h2]
  rw [hsum]
  exact le_iSup_of_le (n₁ + n₂) (le_iSup_of_le P (le_iSup_of_le hPm
    (le_iSup_of_le hP0 (le_iSup_of_le hP1 le_rfl))))

/-- Affine reparametrization upper bound: `titsDist (γ a) (γ b) ≤ titsCurveLength γ a b` for any
Tits-angle-continuous curve `γ` on `[a, b]` (`a < b`). -/
private lemma titsDist_le_titsCurveLength {X : Type*} [MetricSpace X] {o : X}
    (γ : ℝ → GeodesicRay o) {a b : ℝ} (hab : a < b)
    (hcont : ∀ t ∈ Set.Icc a b, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Icc a b, |s - t| < δ → titsAngle (γ s) (γ t) < ε) :
    titsDist (γ a) (γ b) ≤ titsCurveLength γ a b := by
  let β : ℝ → GeodesicRay o := fun u => γ (a + u * (b - a))
  have hβ0 : β 0 = γ a := by simp [β]
  have hβ1 : β 1 = γ b := by simp [β]
  have hβ_cont : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - u| < δ → titsAngle (β s) (β u) < ε := by
    intro u hu ε hε
    have hu' : a + u * (b - a) ∈ Set.Icc a b :=
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    obtain ⟨δ', hδ', hball⟩ := hcont (a + u * (b - a)) hu' ε hε
    refine ⟨δ' / (b - a), div_pos hδ' (by linarith), fun s hs hsu => ?_⟩
    have hs' : a + s * (b - a) ∈ Set.Icc a b :=
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    refine hball (a + s * (b - a)) hs' ?_
    have hdiff : |(a + s * (b - a)) - (a + u * (b - a))| = |s - u| * (b - a) := by
      rw [show (a + s * (b - a)) - (a + u * (b - a)) = (s - u) * (b - a) by ring,
        abs_mul, abs_of_pos (show 0 < b - a by linarith)]
    rw [hdiff]
    exact (lt_div_iff₀ (by linarith)).mp hsu
  have hdist_le : titsDist (γ a) (γ b) ≤ titsCurveLength β 0 1 :=
    iInf_le_of_le β (iInf_le_of_le hβ0 (iInf_le_of_le hβ1 (iInf_le_of_le hβ_cont le_rfl)))
  refine hdist_le.trans ?_
  unfold titsCurveLength
  refine iSup_le fun n => iSup_le fun Q => iSup_le fun hQm =>
    iSup_le fun hQ0 => iSup_le fun hQ1 => ?_
  let P : Fin (n + 1) → ℝ := fun i => a + Q i * (b - a)
  have hPm : Monotone P := fun i j hij => by
    dsimp [P]; nlinarith [hQm hij]
  have hP0 : P 0 = a := by simp [P, hQ0]
  have hP1 : P (Fin.last n) = b := by simp [P, hQ1]
  exact le_iSup_of_le n (le_iSup_of_le P (le_iSup_of_le hPm
    (le_iSup_of_le hP0 (le_iSup_of_le hP1 le_rfl))))

/-- Exact tent-function formula for `titsDist` on a Tits-open geodesic interval `J = p((0, λ))`:
for any `ζ ∉ p([0, λ])` and `t ∈ (0, λ)`,
`d_T(ζ, p(t)) = min (d_T(ζ, p(0)) + t) (d_T(ζ, p(λ)) + (λ - t))`. -/
theorem titsDist_edge_min_formula {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs) (hcat : IsCAT0 X)
    {p : ℝ → GeodesicRay o} {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < Real.pi)
    (hp_geod : IsTitsGeodesic (p 0) (p lam) lam p)
    (hJ_open : IsTitsOpen (p '' Set.Ioo (0 : ℝ) lam))
    (ζ : GeodesicRay o) (hζ : ∀ t ∈ Set.Icc (0 : ℝ) lam, ζ ≠ p t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) lam) :
    titsDist ζ (p t) =
      min (titsDist ζ (p 0) + ENNReal.ofReal t) (titsDist ζ (p lam) + ENNReal.ofReal (lam - t)) := by
  have htri := (hinputs.bh99_cat1_tits o hcat).2.2.1
  have hsym := (hinputs.bh99_cat1_tits o hcat).2.1
  have h0t : titsDist (p 0) (p t) = ENNReal.ofReal t := by
    rw [hp_geod.2.2.2 0 ⟨le_rfl, hlam_pos.le⟩ t ⟨ht.1.le, ht.2.le⟩,
      zero_sub, abs_neg, abs_of_pos ht.1]
  have hlt : titsDist (p lam) (p t) = ENNReal.ofReal (lam - t) := by
    rw [hp_geod.2.2.2 lam ⟨hlam_pos.le, le_rfl⟩ t ⟨ht.1.le, ht.2.le⟩,
      abs_of_pos (by linarith [ht.2])]
  have hle1 : titsDist ζ (p t) ≤ titsDist ζ (p 0) + ENNReal.ofReal t := by
    rw [← h0t]; exact htri ζ (p 0) (p t)
  have hle2 : titsDist ζ (p t) ≤ titsDist ζ (p lam) + ENNReal.ofReal (lam - t) := by
    rw [← hlt]; exact htri ζ (p lam) (p t)
  apply le_antisymm (le_min hle1 hle2)
  -- Lower bound directly from the infimum definition of `titsDist`!
  unfold titsDist
  refine le_iInf fun α => le_iInf fun hα0 => le_iInf fun hα1 => le_iInf fun hα_cont => ?_
  let J : Set (GeodesicRay o) := p '' Set.Ioo (0 : ℝ) lam
  let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {s | α s ∉ J}
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [Set.mem_ofPred_eq, hα0]
    rintro ⟨u, hu, hueq⟩
    exact hζ u ⟨hu.1.le, hu.2.le⟩ hueq.symm
  have hA_cl : IsClosed A := by
    refine IsSeqClosed.isClosed fun u s hu hlim => ?_
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1)
    refine ⟨hs_Icc, fun hsJ => ?_⟩
    obtain ⟨r, hr, hball⟩ := hJ_open (α s) hsJ
    obtain ⟨δ, hδ, hα_δ⟩ := hα_cont s hs_Icc r hr
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
    have hlt_r : titsAngle (α (u N)) (α s) < r :=
      hα_δ (u N) (hu N).1 (by simpa [Real.dist_eq] using hN N le_rfl)
    rw [titsAngle_symm] at hlt_r
    exact (hu N).2 (hball (α (u N)) hlt_r)
  let s₀ : ℝ := sSup A
  have hs₀_A : s₀ ∈ A := hA_cl.csSup_mem ⟨0, h0A⟩ ⟨1, fun _ hs => hs.1.2⟩
  have hs₀_lt1 : s₀ < 1 := by
    refine lt_of_le_of_ne hs₀_A.1.2 fun h1 => ?_
    have hmem : α 1 ∈ J := by rw [hα1]; exact ⟨t, ht, rfl⟩
    exact hs₀_A.2 (h1 ▸ hmem)
  -- Approximate `s₀` from the right to show `α s₀ ∈ p '' [0, lam]`, hence `α s₀ ∈ {p 0, p lam}`!
  have hex_r : ∀ n : ℕ, ∃ r ∈ Set.Ioo (0 : ℝ) lam,
      α (s₀ + (1 - s₀) / ((n : ℝ) + 2)) = p r := by
    intro n
    have hpos : 0 < (1 - s₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    have hle : (1 - s₀) / ((n : ℝ) + 2) ≤ 1 - s₀ :=
      div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hu_in : s₀ + (1 - s₀) / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hs₀_A.1.1], by linarith⟩
    have hnotA : s₀ + (1 - s₀) / ((n : ℝ) + 2) ∉ A := fun hA => by
      have := le_csSup ⟨1, fun _ hs => hs.1.2⟩ hA; linarith
    have hinJ : α (s₀ + (1 - s₀) / ((n : ℝ) + 2)) ∈ J := by
      by_contra hnotJ; exact hnotA ⟨hu_in, hnotJ⟩
    rcases hinJ with ⟨r, hr, hreq⟩
    exact ⟨r, hr, hreq.symm⟩
  choose rseq hrseq_oo hrseq_eq using hex_r
  obtain ⟨r₀, hr₀_Icc, φ, hφ, hr₀_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun n => show rseq n ∈ Set.Icc (0 : ℝ) lam from
      ⟨(hrseq_oo n).1.le, (hrseq_oo n).2.le⟩)
  have hαs₀_eq : α s₀ = p r₀ := by
    apply (titsAngle_eq_zero_iff hinputs hcat _ _).mp
    refine le_antisymm ?_ (titsAngle_nonneg _ _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨δ, hδ, hα_δ⟩ := hα_cont s₀ hs₀_A.1 (ε / 2) (by linarith)
    have hu_tend : Tendsto (fun k : ℕ => s₀ + (1 - s₀) / ((φ k : ℝ) + 2)) atTop (nhds s₀) := by
      have h0 : Tendsto (fun k : ℕ => (1 - s₀) / ((φ k : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
      simpa using tendsto_const_nhds.add h0
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu_tend δ hδ)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hr₀_lim (ε / 2) (by linarith))
    let k := max N₁ N₂
    have hpos : 0 < (1 - s₀) / ((φ k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    have hle : (1 - s₀) / ((φ k : ℝ) + 2) ≤ 1 - s₀ :=
      div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
    have hu_in : s₀ + (1 - s₀) / ((φ k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hs₀_A.1.1], by linarith⟩
    have h1 : titsAngle (α (s₀ + (1 - s₀) / ((φ k : ℝ) + 2))) (α s₀) < ε / 2 := by
      have h1' := hN₁ k (le_max_left _ _)
      rw [Real.dist_eq] at h1'
      exact hα_δ _ hu_in h1'
    have h2 : titsAngle (p (rseq (φ k))) (p r₀) < ε / 2 := by
      have hle_p := titsAngle_le_of_isTitsGeodesic hinputs hcat hp_geod
        ⟨(hrseq_oo (φ k)).1.le, (hrseq_oo (φ k)).2.le⟩ hr₀_Icc
      have hdist_r : |rseq (φ k) - r₀| < ε / 2 := by
        simpa [Real.dist_eq] using hN₂ k (le_max_right _ _)
      linarith
    have htri' := titsAngle_triangle hinputs hcat (α s₀) (p (rseq (φ k))) (p r₀)
    rw [titsAngle_symm (α s₀) (p (rseq (φ k))), ← hrseq_eq (φ k)] at htri'
    rw [← hrseq_eq (φ k)] at h2
    linarith
  have hs₀_pos : 0 < s₀ := by
    refine lt_of_le_of_ne hs₀_A.1.1 fun h0 => ?_
    have : ζ = p r₀ := by rw [← hα0, h0, hαs₀_eq]
    exact hζ r₀ hr₀_Icc this
  have hr₀_bdry : r₀ = 0 ∨ r₀ = lam := by
    by_contra hne; push Not at hne
    have hr₀_oo : r₀ ∈ Set.Ioo (0 : ℝ) lam :=
      ⟨lt_of_le_of_ne hr₀_Icc.1 (Ne.symm hne.1), lt_of_le_of_ne hr₀_Icc.2 hne.2⟩
    exact hs₀_A.2 ⟨r₀, hr₀_oo, hαs₀_eq.symm⟩
  -- Split `titsCurveLength α 0 1` at `s₀`.
  have hsplit := titsCurveLength_add_le α hs₀_pos.le hs₀_lt1.le
  have hd1 : titsDist ζ (α s₀) ≤ titsCurveLength α 0 s₀ := by
    rw [← hα0]
    exact titsDist_le_titsCurveLength α hs₀_pos fun s hs ε hε => by
      obtain ⟨δ, hδ, hball⟩ := hα_cont s ⟨hs.1, hs.2.trans hs₀_lt1.le⟩ ε hε
      exact ⟨δ, hδ, fun u hu => hball u ⟨hu.1, hu.2.trans hs₀_lt1.le⟩⟩
  have hd2 : titsDist (α s₀) (p t) ≤ titsCurveLength α s₀ 1 := by
    rw [← hα1]
    exact titsDist_le_titsCurveLength α hs₀_lt1 fun s hs ε hε => by
      obtain ⟨δ, hδ, hball⟩ := hα_cont s ⟨hs₀_pos.le.trans hs.1, hs.2⟩ ε hε
      exact ⟨δ, hδ, fun u hu => hball u ⟨hs₀_pos.le.trans hu.1, hu.2⟩⟩
  have htot : titsDist ζ (α s₀) + titsDist (α s₀) (p t) ≤ titsCurveLength α 0 1 :=
    (add_le_add hd1 hd2).trans hsplit
  rw [hαs₀_eq] at htot
  rcases hr₀_bdry with rfl | rfl
  · rw [h0t] at htot; exact (min_le_left _ _).trans htot
  · rw [hlt] at htot; exact (min_le_right _ _).trans htot

/-- **Lemma 2.10 (`lem:rt_two`)**: Suppose `H` contains no `F₂` and `M ⊆ S = hitSupport ν` is
minimal. Any Tits-open geodesic interval `J = p((0, λ))` of length `λ < π / 2` contains at most
two points of `M` (no three strictly ordered points `t₁ < t₂ < t₃ ∈ (0, λ)` lie in `M`). -/
theorem lemma_rt_two {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs)
    (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) [Countable H] (hfg : Group.FG H) (o : X)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o) (ℓ : ℝ) (hℓ : 0 < ℓ) (hlin : HasLinearDrift μ o ℓ)
    (rw : RandomWalkHittingData hact.1 (fun h : H => hact.2.1 h.1) o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H)
    (M : Set (GeodesicRay o)) (hM_sub : M ⊆ hitSupport rw.ν)
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M)
    (hM_inv : ∀ h : H, ∀ ξ ∈ M, boundaryAct hact.1 (fun h : H => hact.2.1 h.1) o h ξ ∈ M)
    (hM_min : ∀ M' ⊆ M, M'.Nonempty → IsClosed M' →
      (∀ h : H, ∀ ξ ∈ M', boundaryAct hact.1 (fun h : H => hact.2.1 h.1) o h ξ ∈ M') → M' = M)
    {p : ℝ → GeodesicRay o} {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < Real.pi / 2)
    (hp_geod : IsTitsGeodesic (p 0) (p lam) lam p)
    (hJ_open : IsTitsOpen (p '' Set.Ioo (0 : ℝ) lam))
    {t₁ t₂ t₃ : ℝ} (ht1 : t₁ ∈ Set.Ioo (0 : ℝ) lam) (ht2 : t₂ ∈ Set.Ioo (0 : ℝ) lam)
    (ht3 : t₃ ∈ Set.Ioo (0 : ℝ) lam) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hp1 : p t₁ ∈ M) (hp2 : p t₂ ∈ M) (hp3 : p t₃ ∈ M) :
    False := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hcat : IsCAT0 X := hact.1
  obtain ⟨θ_M, hθ_lo, hθ_hi, hconst, _, hupper⟩ :=
    rw.lemma_constancy M hM_sub hM_ne hM_cl hM_inv hM_min
  obtain ⟨hθ_gt, harcs⟩ :=
    proposition_rt_arcs hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw
      hnoF M hM_sub hM_ne hM_cl hM_inv θ_M hθ_lo hθ_hi hconst hupper
  -- Pick `ζ ∈ S` with `titsAngle ζ (p t_i) = θ_M` for `i = 1, 2, 3`.
  have hS_ae : ∀ᵐ ζ ∂rw.ν, ζ ∈ hitSupport rw.ν := by
    rw [ae_iff]; exact measure_hitSupport_compl_eq_zero hcat rw.ν
  obtain ⟨ζ, hζS, hζ1, hζ2, hζ3⟩ :=
    (hS_ae.and ((hconst (p t₁) hp1).and ((hconst (p t₂) hp2).and (hconst (p t₃) hp3)))).exists
  rw [titsAngle_symm] at hζ1 hζ2 hζ3
  -- Compute `titsDist ζ (p t_i) = ENNReal.ofReal θ_M` for `i = 1, 2, 3`.
  have hd_eq : ∀ q ∈ M, titsAngle ζ q = θ_M → titsDist ζ q = ENNReal.ofReal θ_M := by
    intro q hqM hang
    by_cases hpi : θ_M = Real.pi
    · rw [hpi] at hang ⊢
      obtain ⟨γ, hγ, -, -⟩ := harcs ζ hζS q (hM_sub hqM) hang
      have := hγ.2.2.2 0 ⟨le_rfl, Real.pi_pos.le⟩ Real.pi ⟨Real.pi_pos.le, le_rfl⟩
      rw [hγ.2.1, hγ.2.2.1, zero_sub, abs_neg, abs_of_pos Real.pi_pos] at this
      exact this
    · have hlt : titsAngle ζ q < Real.pi := by rw [hang]; exact lt_of_le_of_ne hθ_hi hpi
      rw [titsDist_eq_ofReal_titsAngle_of_lt_pi hinputs hcat hlt, hang]
  have hd1 : titsDist ζ (p t₁) = ENNReal.ofReal θ_M := hd_eq (p t₁) hp1 hζ1
  have hd2 : titsDist ζ (p t₂) = ENNReal.ofReal θ_M := hd_eq (p t₂) hp2 hζ2
  have hd3 : titsDist ζ (p t₃) = ENNReal.ofReal θ_M := hd_eq (p t₃) hp3 hζ3
  have hζ_not : ∀ s ∈ Set.Icc (0 : ℝ) lam, ζ ≠ p s := by
    intro s hs hzeq
    have hle := titsAngle_le_of_isTitsGeodesic hinputs hcat hp_geod hs ⟨ht1.1.le, ht1.2.le⟩
    rw [← hzeq, hζ1] at hle
    have habs : |s - t₁| ≤ lam := abs_le.mpr ⟨by linarith [hs.1, ht1.2], by linarith [hs.2, ht1.1]⟩
    linarith
  have hlam_lt_pi : lam < Real.pi := by linarith [Real.pi_pos]
  have hf1 := titsDist_edge_min_formula hinputs hcat hlam_pos hlam_lt_pi hp_geod hJ_open ζ hζ_not ht1
  have hf2 := titsDist_edge_min_formula hinputs hcat hlam_pos hlam_lt_pi hp_geod hJ_open ζ hζ_not ht2
  have hf3 := titsDist_edge_min_formula hinputs hcat hlam_pos hlam_lt_pi hp_geod hJ_open ζ hζ_not ht3
  rw [hd1] at hf1; rw [hd2] at hf2; rw [hd3] at hf3
  set A := titsDist ζ (p 0)
  set B := titsDist ζ (p lam)
  have h1a : ENNReal.ofReal θ_M ≤ A + ENNReal.ofReal t₁ := by rw [hf1]; exact min_le_left _ _
  have h3b : ENNReal.ofReal θ_M ≤ B + ENNReal.ofReal (lam - t₃) := by rw [hf3]; exact min_le_right _ _
  have h2a : ENNReal.ofReal θ_M < A + ENNReal.ofReal t₂ := by
    by_cases hA : A = ⊤
    · rw [hA, top_add]; exact ENNReal.ofReal_lt_top
    · refine lt_of_le_of_lt h1a ?_
      exact (ENNReal.add_lt_add_iff_left hA).mpr ((ENNReal.ofReal_lt_ofReal_iff ht2.1).mpr h12)
  have h2b : ENNReal.ofReal θ_M < B + ENNReal.ofReal (lam - t₂) := by
    by_cases hB : B = ⊤
    · rw [hB, top_add]; exact ENNReal.ofReal_lt_top
    · refine lt_of_le_of_lt h3b ?_
      exact (ENNReal.add_lt_add_iff_left hB).mpr
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith [ht2.2])).mpr (by linarith))
  have hlt := lt_min h2a h2b
  rw [← hf2] at hlt
  exact lt_irrefl _ hlt

/-- **Lemma 2.12 (`lem:rt_constant`)**: Let `γ : [0, L] → ∂_T X` be a Tits geodesic, `[a, b] ⊆ [0, L]`
with `a < b`, and `z ∈ ∂X`. If `∠_T(z, γ(t))` is constant on `[a, b]` with value `α < π`, then `False`. -/
theorem lemma_rt_constant {X : Type} [MetricSpace X] [ProperSpace X] {o : X}
    (hinputs : RankTwoPublishedInputs)
    (hcat : IsCAT0 X)
    (hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X)
    (hrank : HasFlatRankLE X 2)
    {p q : GeodesicRay o} {L : ℝ} {γ : ℝ → GeodesicRay o}
    (hγ : IsTitsGeodesic p q L γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (z : GeodesicRay o) (α : ℝ) (hα_lt : α < Real.pi)
    (hconst : ∀ t ∈ Set.Icc a b, titsAngle z (γ t) = α) :
    False := by
  have hα_pos : 0 < α := by
    have hnn : 0 ≤ α := by rw [← hconst a ⟨le_rfl, hab.le⟩]; exact titsAngle_nonneg _ _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
    have hza : z = γ a := (titsAngle_eq_zero_iff hinputs hcat z (γ a)).mp (by rw [hconst a ⟨le_rfl, hab.le⟩, h0])
    have hzb : z = γ b := (titsAngle_eq_zero_iff hinputs hcat z (γ b)).mp (by rw [hconst b ⟨hab.le, le_rfl⟩, h0])
    have hd := hγ.2.2.2 a ⟨ha, by linarith⟩ b ⟨by linarith, hb⟩
    rw [← hza, ← hzb, (hinputs.bh99_cat1_tits o hcat).1 z] at hd
    have hpos : (0 : ENNReal) < ENNReal.ofReal |a - b| :=
      ENNReal.ofReal_pos.mpr (abs_pos.mpr (by linarith))
    rw [← hd] at hpos; exact lt_irrefl _ hpos
  let t₀ : ℝ := (a + b) / 2
  have ht₀_in : t₀ ∈ Set.Icc a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let m : GeodesicRay o := γ t₀
  have hmz : titsAngle m z = α := by rw [titsAngle_symm]; exact hconst t₀ ht₀_in
  obtain ⟨σ, hσ, _⟩ := (hinputs.bh99_cat1_tits o hcat).2.2.2.2.2.2.2.1 m z (by linarith)
  have hσ' : IsTitsGeodesic m z α σ := hmz ▸ hσ
  let s_max : ℝ := min ((b - a) / 2) ((Real.pi - α) / 2)
  have hs_max_pos : 0 < s_max := lt_min (by linarith) (by linarith)
  have hs_max_le1 : s_max ≤ (b - a) / 2 := min_le_left _ _
  have hs_max_le2 : s_max ≤ (Real.pi - α) / 2 := min_le_right _ _
  let γ_r : ℝ → GeodesicRay o := fun s => γ (t₀ + s)
  have hγr_geod : IsTitsGeodesic m (γ (t₀ + s_max)) s_max γ_r := by
    refine ⟨hs_max_pos.le, by simp [γ_r, m], rfl, fun s₁ hs₁ s₂ hs₂ => ?_⟩
    have h1 : t₀ + s₁ ∈ Set.Icc (0 : ℝ) L := ⟨by dsimp [t₀]; linarith [hs₁.1], by dsimp [t₀]; linarith [hs₁.2]⟩
    have h2 : t₀ + s₂ ∈ Set.Icc (0 : ℝ) L := ⟨by dsimp [t₀]; linarith [hs₂.1], by dsimp [t₀]; linarith [hs₂.2]⟩
    rw [hγ.2.2.2 _ h1 _ h2]; congr 2; ring
  by_cases hshare : ∃ u ∈ Set.Ioc (0 : ℝ) α, ∃ v ∈ Set.Ioc (0 : ℝ) s_max, σ u = γ_r v
  · obtain ⟨u, hu, v, hv, heq⟩ := hshare
    have hv_in_ab : t₀ + v ∈ Set.Icc a b := ⟨by dsimp [t₀]; linarith [hv.1], by dsimp [t₀]; linarith [hv.2]⟩
    have h1 : titsAngle z (γ_r v) = α := hconst (t₀ + v) hv_in_ab
    have h2 : titsAngle z (σ u) = α - u := by
      rw [titsAngle_symm, ← hσ'.2.2.1, titsAngle_eq_of_isTitsGeodesic hinputs hcat hσ'
        ⟨hu.1.le, hu.2⟩ ⟨hα_pos.le, le_rfl⟩ (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]),
        abs_of_nonpos (by linarith [hu.2])]
      ring
    rw [heq] at h2; linarith [hu.1]
  · push Not at hshare
    have hsum_lt : α + s_max < Real.pi := by linarith
    obtain ⟨hang, -⟩ := lemma_rt_tripod_concat hinputs hcat hcoc hrank hσ' hγr_geod hsum_lt hshare
    have h1 : titsAngle z (γ (t₀ + s_max)) = α :=
      hconst (t₀ + s_max) ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    linarith

/-- **Proposition 2.13 (`prop:rt_minimal`)**: Suppose `H` contains no `F₂` (with `Γ ↷ X` geometric
and `HasFlatRankLE X 2`). Then `S = hitSupport ν` is minimal under `H` and `θ_S = π`, i.e., for
every `p ∈ S`, `∠_T(p, ζ) = π` for `ν`-almost every `ζ`. -/
theorem proposition_rt_minimal {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X]
    (hinputs : RankTwoPublishedInputs)
    (hact : IsGeometricAction Γ X) (hrank : HasFlatRankLE X 2)
    (H : Subgroup Γ) [Countable H] (hfg : Group.FG H) (o : X)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o) (ℓ : ℝ) (hℓ : 0 < ℓ) (hlin : HasLinearDrift μ o ℓ)
    (rw : RandomWalkHittingData hact.1 (fun h : H => hact.2.1 h.1) o μ ℓ)
    (hnoF : ¬ ContainsFreeSubgroup2 H) :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    (∀ M' ⊆ hitSupport rw.ν, M'.Nonempty → IsClosed M' →
      (∀ h : H, ∀ ξ ∈ M', boundaryAct hact.1 (fun h : H => hact.2.1 h.1) o h ξ ∈ M') →
      M' = hitSupport rw.ν) ∧
    (∀ p ∈ hitSupport rw.ν, ∀ᵐ ζ ∂rw.ν, titsAngle p ζ = Real.pi) := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hcat : IsCAT0 X := hact.1
  have hiso_H : ∀ h : H, Isometry (fun x : X => h • x) := fun h => hact.2.1 h.1
  have hcoc : ∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X :=
    ⟨Γ, inferInstance, inferInstance, hact.2.1, hact.2.2.2⟩
  let S := hitSupport rw.ν
  -- Pick a minimal nonempty closed `H`-invariant subset `M ⊆ S`.
  obtain ⟨M, hM_sub, hM_ne, hM_cl, hM_inv, hM_min⟩ :=
    exists_minimal_closed_invariant hcat hiso_H S (hitSupport_nonempty hcat rw.ν)
      (isClosed_hitSupport rw.ν) rw.hitSupport_invariant
  obtain ⟨θ_M, hθ_lo, hθ_hi, hconst, _, hupper⟩ :=
    rw.lemma_constancy M hM_sub hM_ne hM_cl hM_inv hM_min
  obtain ⟨hθ_gt, harcs⟩ :=
    proposition_rt_arcs hinputs hact hrank H hfg o μ hsym hgen hmom ℓ hℓ hlin rw
      hnoF M hM_sub hM_ne hM_cl hM_inv θ_M hθ_lo hθ_hi hconst hupper
  -- Pick an antipodal pair `(u, v) ∈ S × S` and a geodesic `γ` with `γ([π - θ_M, θ_M]) ⊆ M`.
  have hS_ae : ∀ᵐ x ∂rw.ν, x ∈ S := by
    rw [ae_iff]; exact measure_hitSupport_compl_eq_zero hcat rw.ν
  have hpair_ae : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.1 ∈ S ∧ p.2 ∈ S ∧ titsAngle p.1 p.2 = Real.pi := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS_ae,
      Measure.quasiMeasurePreserving_snd.ae hS_ae, rw.antipodal_ae] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨⟨u, v⟩, huS, hvS, huv_pi⟩ := hpair_ae.exists
  obtain ⟨γ, hγ, -, hγM⟩ := harcs u huS v hvS huv_pi
  -- Show `θ_M = π` using `lemma_rt_constant` on `[π - θ_M, θ_M]`.
  have hθ_eq : θ_M = Real.pi := by
    by_contra hne
    have hθ_lt : θ_M < Real.pi := lt_of_le_of_ne hθ_hi hne
    let D : Set ℝ := {t ∈ Set.Icc (Real.pi - θ_M) θ_M | ∃ q : ℚ, t = (q : ℝ)}
    have hD_cnt : D.Countable :=
      ((Set.countable_range (fun q : ℚ => (q : ℝ))).mono fun t ht => by
        rcases ht.2 with ⟨q, rfl⟩; exact ⟨q, rfl⟩)
    have hae_D : ∀ᵐ ζ ∂rw.ν, ∀ t ∈ D, titsAngle (γ t) ζ = θ_M :=
      (ae_ball_iff hD_cnt).mpr fun t ht => hconst (γ t) (hγM t ht.1)
    obtain ⟨ζ, hζD⟩ := hae_D.exists
    have hconst_all : ∀ t ∈ Set.Icc (Real.pi - θ_M) θ_M, titsAngle ζ (γ t) = θ_M := by
      intro t ht
      have hlip : ∀ s ∈ Set.Icc (Real.pi - θ_M) θ_M,
          |titsAngle ζ (γ s) - titsAngle ζ (γ t)| ≤ |s - t| := by
        intro s hs
        have h1 := titsAngle_triangle hinputs hcat ζ (γ s) (γ t)
        have h2 := titsAngle_triangle hinputs hcat ζ (γ t) (γ s)
        have h3 := titsAngle_le_of_isTitsGeodesic hinputs hcat hγ (s := s) (t := t)
          ⟨by linarith [hs.1, hθ_hi], by linarith [hs.2, hθ_hi]⟩
          ⟨by linarith [ht.1, hθ_hi], by linarith [ht.2, hθ_hi]⟩
        rw [titsAngle_symm (γ t) (γ s)] at h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine le_antisymm ?_ ?_
      all_goals
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have ha_lt_b : Real.pi - θ_M < θ_M := by linarith
        have hex_q : ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (Real.pi - θ_M) θ_M ∧ |(q : ℝ) - t| < ε := by
          by_cases hlt_b : t < θ_M
          · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt_b (show t < t + ε by linarith))
            exact ⟨q, ⟨by linarith [ht.1], (lt_of_lt_of_le hq2 (min_le_left _ _)).le⟩,
              abs_lt.mpr ⟨by linarith, by linarith [lt_of_lt_of_le hq2 (min_le_right _ _)]⟩⟩
          · have hteq : t = θ_M := le_antisymm ht.2 (not_lt.mp hlt_b)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt ha_lt_b (show θ_M - ε < θ_M by linarith))
            exact ⟨q, ⟨(lt_of_le_of_lt (le_max_left _ _) hq1).le, hq2.le⟩,
              abs_lt.mpr ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hq1], by linarith⟩⟩
        obtain ⟨q, hq_Icc, hq_dist⟩ := hex_q
        have hq_val : titsAngle ζ (γ q) = θ_M := by
          rw [titsAngle_symm]; exact hζD (q : ℝ) ⟨hq_Icc, ⟨q, rfl⟩⟩
        have hdiff := abs_le.mp (hlip (q : ℝ) hq_Icc)
        rw [hq_val] at hdiff
        linarith
    exact lemma_rt_constant hinputs hcat hcoc hrank hγ (by linarith) (by linarith) hθ_hi
      ζ θ_M hθ_lt hconst_all
  -- Deduce `M = S`!
  have hM_eq_S : M = S := by
    apply Set.Subset.antisymm hM_sub
    have hM_ae : ∀ᵐ p ∂rw.ν, p ∈ M := by
      have hae_ex : ∀ᵐ p ∂rw.ν, ∀ᵐ ζ ∂rw.ν, p ∈ S ∧ ζ ∈ S ∧ titsAngle p ζ = Real.pi :=
        Measure.ae_ae_of_ae_prod hpair_ae
      filter_upwards [hae_ex] with p hp_ex
      obtain ⟨ζ, hpS, hζS, hpζ⟩ := hp_ex.exists
      obtain ⟨γp, hγp, -, hγpM⟩ := harcs p hpS ζ hζS hpζ
      have h0 : (0 : ℝ) ∈ Set.Icc (Real.pi - θ_M) θ_M := by rw [hθ_eq]; simp [Real.pi_pos.le]
      rw [← hγp.2.1]; exact hγpM 0 h0
    have hMc0 : rw.ν Mᶜ = 0 := by
      change rw.ν {p | ¬ p ∈ M} = 0
      rw [← ae_iff]
      exact hM_ae
    intro p hpS
    by_contra hpM
    exact hpS Mᶜ hM_cl.isOpen_compl hpM hMc0
  refine ⟨fun M' hsub hne hcl hinv => ?_, fun p hp => ?_⟩
  · change M' ⊆ S at hsub
    change M' = S
    rw [← hM_eq_S] at hsub ⊢
    exact hM_min M' hsub hne hcl hinv
  · change p ∈ S at hp
    rw [← hM_eq_S] at hp
    simpa [hθ_eq] using hconst p hp

end Section23

end SubgroupsCAT0Tits
