-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Proofs.VisualBoundary
public import SubgroupsCAT0Tits.Proofs.BuildingTopology
public import SubgroupsCAT0Tits.Proofs.WalkBasics
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Order.Zorn
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Hitting Measure, Constancy Lemma, Missing-Distance Criterion, and Zero Euclidean Drift

From `RandomWalkPublishedInputs` (Kingman, Karlsson–Margulis, Kaimanovich) and the CAT(0) visual
boundary library, this module proves:
1. `isBoundaryTranslate_iff_boundaryAct`: equivalence of `IsBoundaryTranslate` and `boundaryAct`.
2. `ray_secondCountable`: second-countability (and hence separability and product Borel space)
   of `GeodesicRay o` under `[ProperSpace Y]` and `IsCAT0 Y`.
3. Topological support `hitSupport ν`: closedness, compactness, full measure, nonemptiness,
   and Zorn existence of minimal nonempty closed `H`-invariant subsets.
4. `pi_le_titsAngle_add_of_eq_pi` and `lemma_pi_conv` (Lemma `lem:pi_conv` without discreteness).
5. `RandomWalkHittingData` / `randomWalkHittingData`: hitting law `ν`, `H`-invariance of
   `hitSupport ν`, generic antipodality `(R1)`, `H`-duality of `hitSupport ν × hitSupport ν`
   `(R2)`, double and single ergodicity `(R3)`, constancy of continuous `H`-invariant maps on
   `hitSupport ν`, the Constancy Lemma (`lem:constancy`), and the Missing-Distance Criterion
   (`prop:missing_dist`).
6. `lemma_zero_drift_eucl`: symmetric generating finite-first-moment random walks on `ℝ^m`
   have zero drift (`¬ HasPositiveLinearDrift`).
-/

@[expose] public section

namespace SubgroupsCAT0Tits

open Filter Topology MeasureTheory ProbabilityTheory Function
open SubgroupsCAT0Tits.Boundary SubgroupsCAT0Tits.Building SubgroupsCAT0Tits.WalkBasics

/-! ### Section 1: Boundary Translate Equivalence & Second-Countability of `GeodesicRay o` -/

section BoundaryTopology

variable {Y H : Type*} [MetricSpace Y] [Group H] [MulAction H Y]

lemma isBoundaryTranslate_iff_boundaryAct [ProperSpace Y]
    (hcat : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    {o : Y} (h : H) (ξ η : GeodesicRay o) :
    IsBoundaryTranslate h ξ η ↔ η = boundaryAct hcat hiso o h ξ := by
  constructor
  · rintro ⟨C, hC⟩
    exact boundaryAct_unique hcat hiso o h ξ η ⟨C, fun t => by rw [dist_comm]; exact hC t⟩
  · rintro rfl
    exact ⟨dist o (h • o), fun t => by rw [dist_comm]; exact dist_boundaryAct_le hcat hiso o h ξ t⟩

lemma ray_inducing_nat (hcat : IsCAT0 Y) (o : Y) :
    Topology.IsInducing (fun ξ : GeodesicRay o => fun n : ℕ => ξ (n : NNReal)) := by
  rw [Topology.isInducing_iff_nhds]
  intro ξ
  apply le_antisymm
  · exact ((continuous_pi fun n : ℕ => ray_continuous_eval o (n : NNReal)).continuousAt (x := ξ)).le_comap
  · intro U hU
    rw [(ray_inducing_toFun o).nhds_eq_comap, Filter.mem_comap] at hU
    rcases hU with ⟨W, hW, hWU⟩
    rw [nhds_pi, Filter.mem_pi'] at hW
    rcases hW with ⟨I, tW, htW, hsub⟩
    have hε : ∀ s ∈ I, ∃ ε > 0, Metric.ball (ξ s) ε ⊆ tW s :=
      fun s _ => Metric.mem_nhds_iff.mp (htW s)
    choose ε hεpos hεsub using hε
    let N : ℕ := I.sup (fun s : NNReal => Nat.ceil (s : ℝ))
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
    let V : Set (ℕ → Y) := {f | dist (f N) (ξ (N : NNReal)) < δ}
    have hV_open : IsOpen V :=
      isOpen_lt ((continuous_apply N).dist continuous_const) continuous_const
    have hV_nhds : V ∈ nhds (fun n : ℕ => ξ (n : NNReal)) :=
      hV_open.mem_nhds (by simp [V, dist_self, hδpos])
    refine Filter.mem_comap.mpr ⟨V, hV_nhds, fun η hη => hWU (hsub fun s hs => hεsub s hs ?_)⟩
    rw [Metric.mem_ball]
    have hsN : s ≤ (N : NNReal) := by
      change (s : ℝ) ≤ (N : ℝ)
      have h1 : (s : ℝ) ≤ (Nat.ceil (s : ℝ) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (s : ℝ) ≤ N := Finset.le_sup (f := fun r : NNReal => Nat.ceil (r : ℝ)) hs
      exact h1.trans (Nat.cast_le.mpr h2)
    exact (ray_dist_mono hcat η ξ hsN).trans_lt ((hη : dist (η (N : NNReal)) (ξ (N : NNReal)) < δ).trans_le (hδle s hs))

lemma ray_secondCountable [ProperSpace Y] (hcat : IsCAT0 Y) (o : Y) :
    SecondCountableTopology (GeodesicRay o) :=
  (ray_inducing_nat hcat o).secondCountableTopology

lemma isClosed_titsAngle_le (o : Y) (c : ℝ) :
    IsClosed {p : GeodesicRay o × GeodesicRay o | titsAngle p.1 p.2 ≤ c} := by
  by_cases hc0 : c < 0
  · convert isClosed_empty
    ext ⟨ξ, η⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hc0.trans_le (titsAngle_nonneg ξ η)
  · push Not at hc0
    by_cases hcpi : Real.pi ≤ c
    · convert isClosed_univ
      ext ⟨ξ, η⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (titsAngle_le_pi ξ η).trans hcpi
    · push Not at hcpi
      have hEq : {p : GeodesicRay o × GeodesicRay o | titsAngle p.1 p.2 ≤ c} =
          ⋂ t : Set.Ioi (0 : ℝ),
            {p : GeodesicRay o × GeodesicRay o |
              dist (p.1 ⟨t.1, t.2.le⟩) (p.2 ⟨t.1, t.2.le⟩) / (2 * t.1) ≤ Real.sin (c / 2)} := by
        ext ⟨ξ, η⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h t
          have hsin : Real.sin (titsAngle ξ η / 2) ≤ Real.sin (c / 2) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [titsAngle_nonneg ξ η, Real.pi_pos]) (by linarith) (by linarith)
          rw [sin_half_titsAngle] at hsin
          exact (le_ciSup (titsAngle_ratio_bddAbove ξ η) t).trans hsin
        · intro hall
          have hsup : (⨆ t : Set.Ioi (0 : ℝ),
              dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.sin (c / 2) :=
            ciSup_le hall
          unfold titsAngle
          have h1 := Real.arcsin_le_arcsin hsup
          rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at h1
          linarith
      rw [hEq]
      refine isClosed_iInter fun t => isClosed_le ?_ continuous_const
      exact (((ray_continuous_eval o ⟨t.1, t.2.le⟩).comp continuous_fst).dist
        ((ray_continuous_eval o ⟨t.1, t.2.le⟩).comp continuous_snd)).div_const _

lemma isClosed_titsAngle_right_le (o : Y) (ξ : GeodesicRay o) (c : ℝ) :
    IsClosed {η : GeodesicRay o | titsAngle ξ η ≤ c} :=
  (isClosed_titsAngle_le o c).preimage (continuous_const.prodMk continuous_id)

lemma isOpen_titsAngle_right_gt (o : Y) (ξ : GeodesicRay o) (c : ℝ) :
    IsOpen {η : GeodesicRay o | c < titsAngle ξ η} := by
  have hEq : {η : GeodesicRay o | c < titsAngle ξ η} =
      {η : GeodesicRay o | titsAngle ξ η ≤ c}ᶜ := by
    ext η; simp [not_le]
  rw [hEq]
  exact (isClosed_titsAngle_right_le o ξ c).isOpen_compl

lemma measurable_titsAngle [ProperSpace Y] (hcat : IsCAT0 Y) (o : Y) :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    Measurable (fun p : GeodesicRay o × GeodesicRay o => titsAngle p.1 p.2) := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : SecondCountableTopology (GeodesicRay o) := ray_secondCountable hcat o
  have _ : BorelSpace (GeodesicRay o × GeodesicRay o) := Prod.borelSpace
  refine measurable_of_Iic fun c => ?_
  exact (isClosed_titsAngle_le o c).measurableSet

lemma measurable_titsAngle_right [ProperSpace Y] (_hcat : IsCAT0 Y) (o : Y) (ξ : GeodesicRay o) :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    Measurable (fun η : GeodesicRay o => titsAngle ξ η) := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  refine measurable_of_Iic fun c => ?_
  exact (isClosed_titsAngle_right_le o ξ c).measurableSet

end BoundaryTopology

/-! ### Section 2: Topological Support and Minimal Closed Invariant Subsets -/

section HitSupport

variable {Y H : Type*} [MetricSpace Y] [Group H] [MulAction H Y]

/-- Topological support of a Borel measure `ν` on `GeodesicRay o`. -/
def hitSupport {o : Y} (ν : @Measure (GeodesicRay o) (borel (GeodesicRay o))) :
    Set (GeodesicRay o) :=
  {ξ | ∀ U, IsOpen U → ξ ∈ U → ν U ≠ 0}

lemma isClosed_hitSupport {o : Y}
    (ν : @Measure (GeodesicRay o) (borel (GeodesicRay o))) :
    IsClosed (hitSupport ν) := by
  rw [← isOpen_compl_iff]
  have hEq : (hitSupport ν)ᶜ =
      ⋃ (U : Set (GeodesicRay o)) (_ : IsOpen U) (_ : ν U = 0), U := by
    ext ξ
    simp only [Set.mem_compl_iff, hitSupport, Set.mem_ofPred_eq, not_forall, not_not,
      Set.mem_iUnion, exists_prop]
    tauto
  rw [hEq]
  exact isOpen_iUnion fun U => isOpen_iUnion fun hU => isOpen_iUnion fun _ => hU

lemma isCompact_hitSupport [ProperSpace Y] {o : Y}
    (ν : @Measure (GeodesicRay o) (borel (GeodesicRay o))) :
    IsCompact (hitSupport ν) := by
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  exact (isClosed_hitSupport ν).isCompact

lemma measure_hitSupport_compl_eq_zero [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    (ν : @Measure (GeodesicRay o) (borel (GeodesicRay o))) :
    ν (hitSupport ν)ᶜ = 0 := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : SecondCountableTopology (GeodesicRay o) := ray_secondCountable hcat o
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_bas⟩ := TopologicalSpace.exists_countable_basis (GeodesicRay o)
  let ℬ₀ : Set (Set (GeodesicRay o)) := {V ∈ ℬ | ν V = 0}
  have hℬ₀_cnt : ℬ₀.Countable := hℬ_cnt.mono fun _ h => h.1
  have hEq : (hitSupport ν)ᶜ = ⋃ V ∈ ℬ₀, V := by
    ext ξ
    simp only [Set.mem_compl_iff, hitSupport, Set.mem_ofPred_eq, not_forall, not_not,
      Set.mem_iUnion, exists_prop, ℬ₀]
    constructor
    · rintro ⟨U, hU_open, hξU, hνU⟩
      obtain ⟨V, hVℬ, hξV, hVU⟩ := hℬ_bas.exists_subset_of_mem_open hξU hU_open
      exact ⟨V, ⟨hVℬ, le_antisymm ((measure_mono hVU).trans hνU.le) bot_le⟩, hξV⟩
    · rintro ⟨V, ⟨hVℬ, hνV⟩, hξV⟩
      exact ⟨V, hℬ_bas.isOpen hVℬ, hξV, hνV⟩
  rw [hEq]
  exact (measure_biUnion_null_iff hℬ₀_cnt).mpr fun V hV => hV.2

lemma measure_hitSupport_eq_one [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    (ν : @Measure (GeodesicRay o) (borel (GeodesicRay o)))
    [@IsProbabilityMeasure (GeodesicRay o) (borel (GeodesicRay o)) ν] :
    ν (hitSupport ν) = 1 := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have hmeas : MeasurableSet (hitSupport ν) := (isClosed_hitSupport ν).measurableSet
  exact (prob_compl_eq_zero_iff hmeas).mp (measure_hitSupport_compl_eq_zero hcat ν)

lemma hitSupport_nonempty [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    (ν : @Measure (GeodesicRay o) (borel (GeodesicRay o)))
    [@IsProbabilityMeasure (GeodesicRay o) (borel (GeodesicRay o)) ν] :
    (hitSupport ν).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h1 := measure_hitSupport_eq_one hcat ν
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

lemma exists_minimal_closed_invariant [ProperSpace Y]
    (hcat : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    {o : Y} (S : Set (GeodesicRay o)) (hSne : S.Nonempty) (hScl : IsClosed S)
    (hSinv : ∀ h : H, ∀ ξ ∈ S, boundaryAct hcat hiso o h ξ ∈ S) :
    ∃ M ⊆ S, M.Nonempty ∧ IsClosed M ∧
      (∀ h : H, ∀ ξ ∈ M, boundaryAct hcat hiso o h ξ ∈ M) ∧
      (∀ M' ⊆ M, M'.Nonempty → IsClosed M' →
        (∀ h : H, ∀ ξ ∈ M', boundaryAct hcat hiso o h ξ ∈ M') → M' = M) := by
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  let ℱ : Set (Set (GeodesicRay o)) :=
    {K | K ⊆ S ∧ K.Nonempty ∧ IsClosed K ∧ ∀ h : H, ∀ ξ ∈ K, boundaryAct hcat hiso o h ξ ∈ K}
  have hS_mem : S ∈ ℱ := ⟨Set.Subset.rfl, hSne, hScl, hSinv⟩
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ ℱ, ∀ K ∈ c, lb ⊆ K := by
    intro c hc hch hcne
    let M₀ : Set (GeodesicRay o) := ⋂₀ c
    have hM₀_sub : ∀ K ∈ c, M₀ ⊆ K := fun K hK => Set.sInter_subset_of_mem hK
    have hM₀_S : M₀ ⊆ S := by
      rcases hcne with ⟨K₀, hK₀⟩
      exact (hM₀_sub K₀ hK₀).trans (hc hK₀).1
    have hM₀_cl : IsClosed M₀ := isClosed_sInter fun K hK => (hc hK).2.2.1
    have hM₀_inv : ∀ h : H, ∀ ξ ∈ M₀, boundaryAct hcat hiso o h ξ ∈ M₀ := by
      intro h ξ hξ K hK
      exact (hc hK).2.2.2 h ξ (hξ K hK)
    have hM₀_ne : M₀.Nonempty := by
      have _ : Nonempty c := hcne.to_subtype
      have hdir : DirectedOn (· ⊇ ·) c := fun K₁ hK₁ K₂ hK₂ => by
        by_cases heq : K₁ = K₂
        · subst heq; exact ⟨K₁, hK₁, le_rfl, le_rfl⟩
        · rcases hch hK₁ hK₂ heq with h | h
          · exact ⟨K₁, hK₁, le_rfl, h⟩
          · exact ⟨K₂, hK₂, h, le_rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun K hK => (hc hK).2.1)
        (fun K hK => (hc hK).2.2.1.isCompact) (fun K hK => (hc hK).2.2.1)
    exact ⟨M₀, ⟨hM₀_S, hM₀_ne, hM₀_cl, hM₀_inv⟩, hM₀_sub⟩
  obtain ⟨M, -, hM_mem, hM_min⟩ := zorn_superset_nonempty ℱ hchain S hS_mem
  refine ⟨M, hM_mem.1, hM_mem.2.1, hM_mem.2.2.1, hM_mem.2.2.2, fun M' hsub hne hcl hinv => ?_⟩
  have hM'_mem : M' ∈ ℱ := ⟨hsub.trans hM_mem.1, hne, hcl, hinv⟩
  exact Set.Subset.antisymm hsub (hM_min hM'_mem hsub)

end HitSupport

/-! ### Section 3: CAT(0) Antipodal Triangle Inequality and General `lem:pi_conv` -/

section PiConvergence

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]

/-- If `∠_T(ξ, η) = π` in a CAT(0) space, then `π ≤ ∠_T(ξ, p) + ∠_T(p, η)` for every ray `p`. -/
lemma pi_le_titsAngle_add_of_eq_pi (hcat : IsCAT0 X) {o : X} {ξ η p : GeodesicRay o}
    (h : titsAngle ξ η = Real.pi) :
    Real.pi ≤ titsAngle ξ p + titsAngle p η := by
  have hsup1 : (⨆ t : Set.Ioi (0 : ℝ),
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) = 1 :=
    (titsAngle_eq_pi_iff ξ η).mp h
  let α := titsAngle ξ p
  let β := titsAngle p η
  have hsin_sq : 1 ≤ Real.sin (α / 2) ^ 2 + Real.sin (β / 2) ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := min (1 / 2) (min (ε / 8) ((ε / 8) ^ 2))
    have hδpos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hex : ∃ t : Set.Ioi (0 : ℝ),
        1 - δ < dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) := by
      by_contra hall
      push Not at hall
      have hle : (⨆ t : Set.Ioi (0 : ℝ),
          dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ 1 - δ := ciSup_le hall
      linarith
    obtain ⟨t, ht⟩ := hex
    have htpos : 0 < t.1 := t.2
    let t' : NNReal := ⟨t.1, htpos.le⟩
    let c := dist (ξ t') (η t')
    let a := dist (ξ t') (p t')
    let b := dist (p t') (η t')
    let m := geoSeg hcat (ξ t') (η t') (1 / 2)
    have hcn_o : dist o m ^ 2 ≤ t.1 ^ 2 - c ^ 2 / 4 := by
      have h1 := hcat.2 (ξ t') o (η t') (geoSeg hcat (ξ t') o) (geoSeg hcat (ξ t') (η t'))
        (geoSeg_spec hcat (ξ t') o) (geoSeg_spec hcat (ξ t') (η t'))
        1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [(geoSeg_spec hcat (ξ t') o).2.1, ray_dist_zero_comm ξ t', ray_dist_zero η t'] at h1
      change dist o m ^ 2 ≤ (1 ^ 2 - 1 * (1 / 2)) * t.1 ^ 2 +
        ((1 / 2) ^ 2 - 1 * (1 / 2)) * c ^ 2 + 1 * (1 / 2) * t.1 ^ 2 at h1
      linarith
    have hcn_p : dist (p t') m ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 - c ^ 2 / 4 := by
      have h1 := hcat.2 (ξ t') (p t') (η t') (geoSeg hcat (ξ t') (p t')) (geoSeg hcat (ξ t') (η t'))
        (geoSeg_spec hcat (ξ t') (p t')) (geoSeg_spec hcat (ξ t') (η t'))
        1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [(geoSeg_spec hcat (ξ t') (p t')).2.1] at h1
      change dist (p t') m ^ 2 ≤ _ at h1
      linarith
    have hc_ratio : 1 - δ < c / (2 * t.1) := ht
    have hc_le1 : c / (2 * t.1) ≤ 1 := titsAngle_ratio_le_one ξ η t
    have hdm_div : (dist o m / t.1) ^ 2 ≤ 2 * δ := by
      have h1 : (dist o m / t.1) ^ 2 ≤ 1 - (c / (2 * t.1)) ^ 2 := by
        have hEq : (t.1 ^ 2 - c ^ 2 / 4) / t.1 ^ 2 = 1 - (c / (2 * t.1)) ^ 2 := by
          field_simp [htpos.ne']; ring
        rw [div_pow, ← hEq]
        exact div_le_div_of_nonneg_right hcn_o (sq_nonneg t.1)
      have h2 : (1 - δ) ^ 2 ≤ (c / (2 * t.1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [min_le_left (1 / 2 : ℝ) (min (ε / 8) ((ε / 8) ^ 2))]) hc_ratio.le 2
      have h3 : 1 - (1 - δ) ^ 2 = 2 * δ - δ ^ 2 := by ring
      nlinarith [sq_nonneg δ]
    have hdm_le : dist o m / t.1 ≤ ε / 4 := by
      have hsq : (dist o m / t.1) ^ 2 ≤ (ε / 4) ^ 2 := by
        have hδ2 : δ ≤ (ε / 8) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        nlinarith [sq_nonneg ε]
      nlinarith [div_nonneg (dist_nonneg (x := o) (y := m)) htpos.le, hε]
    have hpm_ge : (1 - ε / 4) * t.1 ≤ dist (p t') m := by
      have htri : t.1 ≤ dist o m + dist (p t') m := by
        have := dist_triangle o m (p t')
        rw [ray_dist_zero p t', dist_comm m (p t')] at this
        exact this
      have hdm' : dist o m ≤ (ε / 4) * t.1 := (div_le_iff₀ htpos).mp hdm_le
      linarith
    have hpm_div_lb : 1 - ε / 2 ≤ (dist (p t') m / t.1) ^ 2 := by
      by_cases hε4 : ε / 4 ≤ 1
      · have h1 : 1 - ε / 4 ≤ dist (p t') m / t.1 := (le_div_iff₀ htpos).mpr hpm_ge
        have h2 : (1 - ε / 4) ^ 2 ≤ (dist (p t') m / t.1) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
        nlinarith [sq_nonneg (ε / 4)]
      · nlinarith [sq_nonneg (dist (p t') m / t.1)]
    have ha_le : a / (2 * t.1) ≤ Real.sin (α / 2) := by
      rw [sin_half_titsAngle]
      exact le_ciSup (titsAngle_ratio_bddAbove ξ p) t
    have hb_le : b / (2 * t.1) ≤ Real.sin (β / 2) := by
      rw [sin_half_titsAngle]
      exact le_ciSup (titsAngle_ratio_bddAbove p η) t
    have ha_sq : (a / (2 * t.1)) ^ 2 ≤ Real.sin (α / 2) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg dist_nonneg (by positivity)) ha_le 2
    have hb_sq : (b / (2 * t.1)) ^ 2 ≤ Real.sin (β / 2) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg dist_nonneg (by positivity)) hb_le 2
    have hpm_div_ub : (dist (p t') m / t.1) ^ 2 ≤
        2 * Real.sin (α / 2) ^ 2 + 2 * Real.sin (β / 2) ^ 2 - (c / (2 * t.1)) ^ 2 := by
      have hEq : ((a ^ 2 + b ^ 2) / 2 - c ^ 2 / 4) / t.1 ^ 2 =
          2 * (a / (2 * t.1)) ^ 2 + 2 * (b / (2 * t.1)) ^ 2 - (c / (2 * t.1)) ^ 2 := by
        field_simp [htpos.ne']; ring
      rw [div_pow]
      calc dist (p t') m ^ 2 / t.1 ^ 2
          ≤ ((a ^ 2 + b ^ 2) / 2 - c ^ 2 / 4) / t.1 ^ 2 :=
            div_le_div_of_nonneg_right hcn_p (sq_nonneg t.1)
        _ = 2 * (a / (2 * t.1)) ^ 2 + 2 * (b / (2 * t.1)) ^ 2 - (c / (2 * t.1)) ^ 2 := hEq
        _ ≤ 2 * Real.sin (α / 2) ^ 2 + 2 * Real.sin (β / 2) ^ 2 - (c / (2 * t.1)) ^ 2 := by
            linarith
    have hc_sq : 1 - 2 * δ ≤ (c / (2 * t.1)) ^ 2 := by
      have h2 : (1 - δ) ^ 2 ≤ (c / (2 * t.1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [min_le_left (1 / 2 : ℝ) (min (ε / 8) ((ε / 8) ^ 2))]) hc_ratio.le 2
      nlinarith [sq_nonneg δ]
    have hδ8 : δ ≤ ε / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hcos_sq : Real.cos (β / 2) ^ 2 ≤ Real.sin (α / 2) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (β / 2)
    linarith
  have hα0 : 0 ≤ α := titsAngle_nonneg ξ p
  have hαpi : α ≤ Real.pi := titsAngle_le_pi ξ p
  have hβ0 : 0 ≤ β := titsAngle_nonneg p η
  have hβpi : β ≤ Real.pi := titsAngle_le_pi p η
  have hcos_nn : 0 ≤ Real.cos (β / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_nn : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_le : Real.cos (β / 2) ≤ Real.sin (α / 2) := by
    nlinarith [sq_nonneg (Real.sin (α / 2) - Real.cos (β / 2))]
  rw [← Real.sin_pi_div_two_sub] at hcos_le
  have harcsin := Real.arcsin_le_arcsin hcos_le
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith),
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at harcsin
  linarith

/-- **Lemma `lem:pi_conv`** (Papasoglu–Swenson, without discreteness):
If `a_n • o → ξ`, `a_n⁻¹ • o → ζ`, `p_n → p₀`, and `a_n • p_n → p'` in `∂X`, then
`∠_T(ξ, p') + ∠_T(ζ, p₀) ≤ π`. -/
theorem lemma_pi_conv [ProperSpace X]
    (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x)) {o : X}
    {a : ℕ → G} {ξ ζ : GeodesicRay o}
    (ha : TendstoRay o (fun n => a n • o) ξ)
    (hainv : TendstoRay o (fun n => (a n)⁻¹ • o) ζ)
    {p : ℕ → GeodesicRay o} {p₀ p' : GeodesicRay o}
    (hp : Tendsto p atTop (nhds p₀))
    (hap : Tendsto (fun n => boundaryAct hcat hiso o (a n) (p n)) atTop (nhds p')) :
    titsAngle ξ p' + titsAngle ζ p₀ ≤ Real.pi := by
  have hkey : ∀ (R s : Set.Ioi (0 : ℝ)),
      (dist (ξ ⟨R.1, R.2.le⟩) (p' ⟨R.1, R.2.le⟩) / (2 * R.1)) ^ 2 +
      (dist (ζ ⟨s.1, s.2.le⟩) (p₀ ⟨s.1, s.2.le⟩) / (2 * s.1)) ^ 2 ≤ 1 := by
    intro R s
    have hRpos : 0 < R.1 := R.2
    have hspos : 0 < s.1 := s.2
    let R' : NNReal := ⟨R.1, hRpos.le⟩
    let s' : NNReal := ⟨s.1, hspos.le⟩
    rw [tendstoRay_iff_rayProj hcat] at ha hainv
    have hlim_lhs : Tendsto (fun n =>
        (dist (rayProj hcat o (a n • o) R') (boundaryAct hcat hiso o (a n) (p n) R') / (2 * R.1)) ^ 2 +
        (dist (rayProj hcat o ((a n)⁻¹ • o) s') (p n s') / (2 * s.1)) ^ 2)
        atTop (nhds ((dist (ξ R') (p' R') / (2 * R.1)) ^ 2 + (dist (ζ s') (p₀ s') / (2 * s.1)) ^ 2)) := by
      have h1 := ((ha.2 R').dist ((ray_tendsto_iff_pointwise.mp hap) R')).div_const (2 * R.1)
      have h2 := ((hainv.2 s').dist ((ray_tendsto_iff_pointwise.mp hp) s')).div_const (2 * s.1)
      exact (h1.pow 2).add (h2.pow 2)
    refine le_of_tendsto hlim_lhs ?_
    filter_upwards [hainv.1.eventually (eventually_ge_atTop (max (s.1 + 1) (R.1 + 1)))] with n hn_d
    let x := (a n)⁻¹ • o
    let d := dist o x
    let D := dist (rayProj hcat o x s') (p n s')
    have hd_eq : dist o (a n • o) = d := by
      have h1 := (hiso (a n)).dist_eq x o
      rw [smul_inv_smul, dist_comm x o] at h1
      exact h1
    have hd_s : s.1 ≤ d := by linarith [le_max_left (s.1 + 1) (R.1 + 1)]
    have hd_R : R.1 ≤ d := by linarith [le_max_right (s.1 + 1) (R.1 + 1)]
    have hd_pos : 0 < d := lt_of_lt_of_le hRpos hd_R
    let b : ℕ → ℝ := fun r => dist x (p n r)
    have hbr_bounds : ∀ r : ℕ, (r : ℝ) - d ≤ b r ∧ b r ≤ (r : ℝ) + d := fun r => by
      have hpr : dist o (p n r) = (r : ℝ) := by simpa using ray_dist_zero (p n) r
      have h1 : b r ≤ (r : ℝ) + d := by
        have := dist_triangle x o (p n r)
        rw [dist_comm x o, hpr] at this; linarith
      have h2 : (r : ℝ) - d ≤ b r := by
        have := dist_triangle o x (p n r)
        rw [hpr] at this; linarith
      exact ⟨h2, h1⟩
    have hdiv_one : Tendsto (fun r : ℕ => (r : ℝ) / b r) atTop (nhds 1) := by
      have hinv : Tendsto (fun r : ℕ => b r / (r : ℝ)) atTop (nhds 1) := by
        have hlo : Tendsto (fun r : ℕ => (1 : ℝ) - d / (r : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := d)).div_atTop tendsto_natCast_atTop_atTop)
        have hhi : Tendsto (fun r : ℕ => (1 : ℝ) + d / (r : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := d)).div_atTop tendsto_natCast_atTop_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with r hr
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          have h1 : (1 : ℝ) - d / (r : ℝ) = ((r : ℝ) - d) / (r : ℝ) := by field_simp [hrpos.ne']
          rw [h1]; exact div_le_div_of_nonneg_right (hbr_bounds r).1 hrpos.le
        · filter_upwards [eventually_ge_atTop 1] with r hr
          have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          have h1 : (1 : ℝ) + d / (r : ℝ) = ((r : ℝ) + d) / (r : ℝ) := by field_simp [hrpos.ne']
          rw [h1]; exact div_le_div_of_nonneg_right (hbr_bounds r).2 hrpos.le
      simpa [inv_div] using hinv.inv₀ one_ne_zero
    have hproj_lim : Tendsto (fun r : ℕ => rayProj hcat o (a n • p n r) R')
        atTop (nhds (boundaryAct hcat hiso o (a n) (p n) R')) := by
      rw [Metric.tendsto_nhds]
      intro τ hτ
      obtain ⟨M, hM⟩ := exists_nat_gt (max (R.1 + 2 * d + 1) (2 * R.1 * d / τ + 1))
      filter_upwards [eventually_ge_atTop M] with r hr
      have hrM : (M : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have hrpos : (0 : ℝ) < (r : ℝ) :=
        lt_of_lt_of_le (by linarith [hRpos, hd_pos]) ((le_trans (le_max_left _ _) hM.le).trans hrM)
      have hbr_eq : dist o (a n • p n r) = b r := by
        have h1 := (hiso (a n)).dist_eq x (p n r)
        rw [smul_inv_smul] at h1; exact h1
      have hbr_ge : R.1 + d ≤ b r := by
        have := (hbr_bounds r).1; linarith [le_trans (le_max_left _ _) hM.le]
      have hbr_pos : 0 < b r := by linarith [hRpos, hd_pos]
      have hR_le_r : R.1 ≤ (r : ℝ) := by linarith [le_trans (le_max_left _ _) hM.le, hd_pos]
      have hR_le_br : R.1 ≤ b r := by linarith [hd_pos]
      have hmin_br : min 1 (R.1 / dist o (a n • p n r)) = R.1 / b r := by
        rw [hbr_eq]; exact min_eq_right ((div_le_one hbr_pos).mpr hR_le_br)
      have h1 : dist (geoSeg hcat o (a n • p n r) (R.1 / r))
          (boundaryAct hcat hiso o (a n) (p n) R') ≤ (R.1 / r) * d := by
        have hle := cat0_dist_le_mul hcat (geoSeg_spec hcat o (a n • p n r))
          (seg_of_ray (boundaryAct hcat hiso o (a n) (p n)) (r : NNReal))
          ⟨div_nonneg hRpos.le hrpos.le, (div_le_one hrpos).mpr hR_le_r⟩
        have hsub : Real.toNNReal ((R.1 / (r : ℝ)) * ((r : NNReal) : ℝ)) = R' := by
          ext; simp [R', div_mul_cancel₀ _ hrpos.ne', hRpos.le]; rfl
        rw [hsub, dist_comm (a n • p n r)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left
          ((dist_boundaryAct_le hcat hiso o (a n) (p n) r).trans_eq hd_eq)
          (div_nonneg hRpos.le hrpos.le))
      have h2 : dist (rayProj hcat o (a n • p n r) R')
          (geoSeg hcat o (a n • p n r) (R.1 / r)) ≤ (R.1 / r) * d := by
        have hR' : (R' : ℝ) = R.1 := rfl
        rw [rayProj, hR', hmin_br, (geoSeg_spec hcat o (a n • p n r)).2.2 _
          ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hR_le_br⟩ _
          ⟨div_nonneg hRpos.le hrpos.le, (div_le_one hrpos).mpr hR_le_r⟩, hbr_eq]
        have hdiff_br : |(r : ℝ) - b r| ≤ d :=
          abs_sub_le_iff.mpr ⟨by linarith [(hbr_bounds r).1], by linarith [(hbr_bounds r).2]⟩
        have halg : |R.1 / b r - R.1 / r| * b r = (R.1 / r) * |(r : ℝ) - b r| := by
          have heq : R.1 / b r - R.1 / r = (R.1 / r) * ((r : ℝ) - b r) / b r := by
            field_simp [hbr_pos.ne', hrpos.ne']
          rw [heq, abs_div, abs_mul, abs_of_nonneg (div_nonneg hRpos.le hrpos.le),
            abs_of_pos hbr_pos, div_mul_cancel₀ _ hbr_pos.ne']
        rw [halg]
        exact mul_le_mul_of_nonneg_left hdiff_br (div_nonneg hRpos.le hrpos.le)
      have hlt : 2 * ((R.1 / r) * d) < τ := by
        have hgt : 2 * R.1 * d / τ < (r : ℝ) :=
          lt_of_lt_of_le (by linarith [le_max_right (R.1 + 2 * d + 1) (2 * R.1 * d / τ + 1)])
            (hM.le.trans hrM)
        have hmul := (div_lt_iff₀ hτ).mp hgt
        have hEq : 2 * ((R.1 / r) * d) * (r : ℝ) = 2 * R.1 * d := by field_simp [hrpos.ne']
        exact lt_of_mul_lt_mul_right (by rw [hEq]; linarith) hrpos.le
      exact (dist_triangle _ _ _).trans_lt ((add_le_add h2 h1).trans_lt (by linarith))
    have hE_sq : dist (rayProj hcat o (a n • o) R') (boundaryAct hcat hiso o (a n) (p n) R') ^ 2 ≤
        R.1 ^ 2 * (4 - (D / s.1) ^ 2) := by
      have hlhs : Tendsto (fun r : ℕ =>
          dist (rayProj hcat o (a n • o) R') (rayProj hcat o (a n • p n r) R') ^ 2)
          atTop (nhds (dist (rayProj hcat o (a n • o) R') (boundaryAct hcat hiso o (a n) (p n) R') ^ 2)) :=
        (tendsto_const_nhds.dist hproj_lim).pow 2
      have hrhs : Tendsto (fun r : ℕ => R.1 ^ 2 * (4 - (D / s.1) ^ 2) * ((r : ℝ) / b r))
          atTop (nhds (R.1 ^ 2 * (4 - (D / s.1) ^ 2))) := by
        simpa using tendsto_const_nhds.mul hdiv_one
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (max (s.1 + 1) (2 * d + R.1 + 1))
      filter_upwards [eventually_ge_atTop M] with r hr
      have hrM : (M : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have hr_s : s.1 ≤ (r : ℝ) := by linarith [le_max_left (s.1 + 1) (2 * d + R.1 + 1)]
      have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hspos hr_s
      have hbr_ge : R.1 ≤ b r := by
        have := (hbr_bounds r).1
        linarith [le_max_right (s.1 + 1) (2 * d + R.1 + 1), hd_pos]
      have hbr_pos : 0 < b r := lt_of_lt_of_le hRpos hbr_ge
      have hcat1 := hcat.2 o x (p n r) (geoSeg hcat o x)
        (fun t => (p n) (Real.toNNReal (t * ((r : NNReal) : ℝ))))
        (geoSeg_spec hcat o x) (seg_of_ray (p n) (r : NNReal))
        (s.1 / d) ⟨div_nonneg hspos.le hd_pos.le, (div_le_one hd_pos).mpr hd_s⟩
        (s.1 / r) ⟨div_nonneg hspos.le hr_pos.le, (div_le_one hr_pos).mpr hr_s⟩
      have hmin_s : min 1 (s.1 / d) = s.1 / d := min_eq_right ((div_le_one hd_pos).mpr hd_s)
      have hsub_s : Real.toNNReal ((s.1 / (r : ℝ)) * ((r : NNReal) : ℝ)) = s' := by
        ext; simp [s', div_mul_cancel₀ _ hr_pos.ne', hspos.le]; rfl
      have hpr_eq : dist o (p n r) = (r : ℝ) := by simpa using ray_dist_zero (p n) r
      rw [hsub_s, hpr_eq] at hcat1
      have hD_eq : dist (geoSeg hcat o x (s.1 / d)) (p n s') = D := by
        have hs' : (s' : ℝ) = s.1 := rfl
        dsimp [D]; rw [rayProj, hs', hmin_s]
      rw [hD_eq] at hcat1
      have hcat1_alg : ((s.1 / d) ^ 2 - (s.1 / d) * (s.1 / r)) * d ^ 2 +
          ((s.1 / r) ^ 2 - (s.1 / d) * (s.1 / r)) * (r : ℝ) ^ 2 +
          (s.1 / d) * (s.1 / r) * (b r) ^ 2 =
          (s.1 ^ 2 / (d * r)) * ((b r) ^ 2 - (d - r) ^ 2) := by
        field_simp [hd_pos.ne', hr_pos.ne']; ring
      have hb_gap : (d + (r : ℝ)) ^ 2 - (b r) ^ 2 ≤ (4 - (D / s.1) ^ 2) * d * (r : ℝ) := by
        have h1 : D ^ 2 ≤ (s.1 ^ 2 / (d * r)) * ((b r) ^ 2 - (d - r) ^ 2) :=
          hcat1.trans_eq hcat1_alg
        have h2 : (D / s.1) ^ 2 * (d * r) ≤ (b r) ^ 2 - (d - r) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (mul_nonneg hd_pos.le hr_pos.le) (sq_nonneg s.1))
          have hL : D ^ 2 * (d * (r : ℝ) / s.1 ^ 2) = (D / s.1) ^ 2 * (d * r) := by
            field_simp [hspos.ne']
          have hR : s.1 ^ 2 / (d * (r : ℝ)) * ((b r) ^ 2 - (d - (r : ℝ)) ^ 2) * (d * (r : ℝ) / s.1 ^ 2) =
              (b r) ^ 2 - (d - r) ^ 2 := by
            field_simp [hd_pos.ne', hr_pos.ne', hspos.ne']
          linarith
        linarith
      let α := fun t => geoSeg hcat o x (1 - t)
      have hα : IsGeodesicSegment x o α := seg_reverse (geoSeg_spec hcat o x)
      have hβ := geoSeg_spec hcat x (p n r)
      have hcat2 := hcat.2 x o (p n r) α (geoSeg hcat x (p n r)) hα hβ
        (R.1 / d) ⟨div_nonneg hRpos.le hd_pos.le, (div_le_one hd_pos).mpr hd_R⟩
        (R.1 / b r) ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hbr_ge⟩
      rw [dist_comm x o, hpr_eq] at hcat2
      have hcat2_alg : ((R.1 / d) ^ 2 - (R.1 / d) * (R.1 / b r)) * d ^ 2 +
          ((R.1 / b r) ^ 2 - (R.1 / d) * (R.1 / b r)) * (b r) ^ 2 +
          (R.1 / d) * (R.1 / b r) * (r : ℝ) ^ 2 =
          (R.1 ^ 2 / (d * b r)) * ((d + (r : ℝ)) ^ 2 - (b r) ^ 2 + 2 * d * (b r - d - (r : ℝ))) := by
        field_simp [hd_pos.ne', hbr_pos.ne']; ring
      have htri_neg : 2 * d * (b r - d - (r : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by linarith [(hbr_bounds r).2]))
      have hα_gn : a n • α (R.1 / d) = rayProj hcat o (a n • o) R' := by
        have hseg_g : IsGeodesicSegment o (a n • o) (fun t => a n • α t) := by
          simpa [x, smul_inv_smul] using seg_comp_isometry (hiso (a n)) hα
        have hmin : min 1 (R.1 / dist o (a n • o)) = R.1 / d := by
          rw [hd_eq]; exact min_eq_right ((div_le_one hd_pos).mpr hd_R)
        have hR' : (R' : ℝ) = R.1 := rfl
        rw [rayProj, hR', hmin]
        exact seg_unique hcat hseg_g (geoSeg_spec hcat o (a n • o))
          ⟨div_nonneg hRpos.le hd_pos.le, (div_le_one hd_pos).mpr hd_R⟩
      have hβ_gn : a n • geoSeg hcat x (p n r) (R.1 / b r) = rayProj hcat o (a n • p n r) R' := by
        have hseg_g : IsGeodesicSegment o (a n • p n r) (fun t => a n • geoSeg hcat x (p n r) t) := by
          simpa [x, smul_inv_smul] using seg_comp_isometry (hiso (a n)) hβ
        have hbr_eq : dist o (a n • p n r) = b r := by
          have h1 := (hiso (a n)).dist_eq x (p n r)
          rw [smul_inv_smul] at h1; exact h1
        have hmin : min 1 (R.1 / dist o (a n • p n r)) = R.1 / b r := by
          rw [hbr_eq]; exact min_eq_right ((div_le_one hbr_pos).mpr hbr_ge)
        have hR' : (R' : ℝ) = R.1 := rfl
        rw [rayProj, hR', hmin]
        exact seg_unique hcat hseg_g (geoSeg_spec hcat o (a n • p n r))
          ⟨div_nonneg hRpos.le hbr_pos.le, (div_le_one hbr_pos).mpr hbr_ge⟩
      rw [← hα_gn, ← hβ_gn, (hiso (a n)).dist_eq]
      have hsum_le : (d + (r : ℝ)) ^ 2 - (b r) ^ 2 + 2 * d * (b r - d - (r : ℝ)) ≤
          (4 - (D / s.1) ^ 2) * d * (r : ℝ) := by linarith
      have hstep : (R.1 ^ 2 / (d * b r)) *
          ((d + (r : ℝ)) ^ 2 - (b r) ^ 2 + 2 * d * (b r - d - (r : ℝ))) ≤
          (R.1 ^ 2 / (d * b r)) * ((4 - (D / s.1) ^ 2) * d * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have hrhs_eq : (R.1 ^ 2 / (d * b r)) * ((4 - (D / s.1) ^ 2) * d * (r : ℝ)) =
          R.1 ^ 2 * (4 - (D / s.1) ^ 2) * ((r : ℝ) / b r) := by
        field_simp [hd_pos.ne', hbr_pos.ne']
      exact (hcat2.trans_eq hcat2_alg).trans (hstep.trans_eq hrhs_eq)
    have hdiv : dist (rayProj hcat o (a n • o) R') (boundaryAct hcat hiso o (a n) (p n) R') ^ 2 /
        (4 * R.1 ^ 2) ≤ 1 - (D / (2 * s.1)) ^ 2 := by
      have h1 := div_le_div_of_nonneg_right hE_sq (show (0 : ℝ) ≤ 4 * R.1 ^ 2 by positivity)
      have h2 : R.1 ^ 2 * (4 - (D / s.1) ^ 2) / (4 * R.1 ^ 2) = 1 - (D / (2 * s.1)) ^ 2 := by
        field_simp [hRpos.ne', hspos.ne']; ring
      linarith
    have hpow : (dist (rayProj hcat o (a n • o) R') (boundaryAct hcat hiso o (a n) (p n) R') /
        (2 * R.1)) ^ 2 =
        dist (rayProj hcat o (a n • o) R') (boundaryAct hcat hiso o (a n) (p n) R') ^ 2 /
        (4 * R.1 ^ 2) := by ring
    linarith
  have hsin_sq : Real.sin (titsAngle ξ p' / 2) ^ 2 + Real.sin (titsAngle ζ p₀ / 2) ^ 2 ≤ 1 := by
    have hfor_s : ∀ s : Set.Ioi (0 : ℝ),
        Real.sin (titsAngle ξ p' / 2) ^ 2 + (dist (ζ ⟨s.1, s.2.le⟩) (p₀ ⟨s.1, s.2.le⟩) / (2 * s.1)) ^ 2 ≤ 1 := by
      intro s
      have hvs_le : (dist (ζ ⟨s.1, s.2.le⟩) (p₀ ⟨s.1, s.2.le⟩) / (2 * s.1)) ^ 2 ≤ 1 := by
        have h1 := titsAngle_ratio_le_one ζ p₀ s
        have h0 := titsAngle_ratio_nonneg ζ p₀ s
        nlinarith
      have hsup : Real.sin (titsAngle ξ p' / 2) ≤
          Real.sqrt (1 - (dist (ζ ⟨s.1, s.2.le⟩) (p₀ ⟨s.1, s.2.le⟩) / (2 * s.1)) ^ 2) := by
        rw [sin_half_titsAngle]
        refine ciSup_le fun R => ?_
        have hR := hkey R s
        rw [Real.le_sqrt (titsAngle_ratio_nonneg ξ p' R) (by linarith)]
        linarith
      have hsq := pow_le_pow_left₀
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [titsAngle_nonneg ξ p'])
          (by linarith [titsAngle_le_pi ξ p', Real.pi_pos])) hsup 2
      rw [Real.sq_sqrt (by linarith)] at hsq
      linarith
    have hcos_nn : 0 ≤ Real.cos (titsAngle ξ p' / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [titsAngle_nonneg ξ p', Real.pi_pos],
        by linarith [titsAngle_le_pi ξ p']⟩
    have hsup2 : Real.sin (titsAngle ζ p₀ / 2) ≤ Real.cos (titsAngle ξ p' / 2) := by
      rw [sin_half_titsAngle]
      refine ciSup_le fun s => ?_
      have hs := hfor_s s
      have htrig := Real.sin_sq_add_cos_sq (titsAngle ξ p' / 2)
      nlinarith [titsAngle_ratio_nonneg ζ p₀ s, sq_nonneg (dist (ζ ⟨s.1, s.2.le⟩) (p₀ ⟨s.1, s.2.le⟩) / (2 * s.1) - Real.cos (titsAngle ξ p' / 2))]
    have hsq2 := pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [titsAngle_nonneg ζ p₀])
        (by linarith [titsAngle_le_pi ζ p₀, Real.pi_pos])) hsup2 2
    linarith [Real.sin_sq_add_cos_sq (titsAngle ξ p' / 2)]
  have hcos_nn : 0 ≤ Real.cos (titsAngle ξ p' / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [titsAngle_nonneg ξ p', Real.pi_pos],
      by linarith [titsAngle_le_pi ξ p']⟩
  have hsin_nn : 0 ≤ Real.sin (titsAngle ζ p₀ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [titsAngle_nonneg ζ p₀])
      (by linarith [titsAngle_le_pi ζ p₀, Real.pi_pos])
  have hle : Real.sin (titsAngle ζ p₀ / 2) ≤ Real.cos (titsAngle ξ p' / 2) := by
    have htrig := Real.sin_sq_add_cos_sq (titsAngle ξ p' / 2)
    nlinarith [sq_nonneg (Real.sin (titsAngle ζ p₀ / 2) - Real.cos (titsAngle ξ p' / 2))]
  rw [← Real.sin_pi_div_two_sub] at hle
  have harcsin := Real.arcsin_le_arcsin hle
  rw [Real.arcsin_sin (by linarith [titsAngle_nonneg ζ p₀, Real.pi_pos])
        (by linarith [titsAngle_le_pi ζ p₀]),
      Real.arcsin_sin (by linarith [titsAngle_le_pi ξ p', Real.pi_pos])
        (by linarith [titsAngle_nonneg ξ p'])] at harcsin
  linarith

/-- Sublinear ray-tracking plus positive linear escape implies cone convergence `TendstoRay`. -/
lemma tendstoRay_of_sublinear_tracking (hcat : IsCAT0 X) {o : X} {x : ℕ → X} {ξ : GeodesicRay o}
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hdrift : Tendsto (fun n : ℕ => dist o (x n) / (n : ℝ)) atTop (nhds ℓ))
    (htrack : Tendsto (fun n : ℕ => dist (x n)
      (ξ ⟨(n : ℝ) * ℓ, mul_nonneg (Nat.cast_nonneg n) hℓ.le⟩) / (n : ℝ)) atTop (nhds 0)) :
    TendstoRay o x ξ := by
  rw [tendstoRay_iff_rayProj hcat]
  have hinf : Tendsto (fun n : ℕ => dist o (x n)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdrift.eventually (lt_mem_nhds (half_lt_self hℓ)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (2 * B / ℓ))
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (hN₂.trans_le (Nat.cast_le.mpr hn2))
      linarith
    have hdiv : ℓ / 2 < dist o (x n) / (n : ℝ) := hN₁ n hn1
    have hmul : (ℓ / 2) * (n : ℝ) < dist o (x n) := (lt_div_iff₀ hn_pos).mp hdiv
    have hBn : 2 * B / ℓ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) (hN₂.trans_le (Nat.cast_le.mpr hn2))
    have hBn' : 2 * B < ℓ * (n : ℝ) := by
      have := (div_lt_iff₀ hℓ).mp hBn; linarith
    linarith
  refine ⟨hinf, fun r => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbound_lim : Tendsto (fun n : ℕ =>
      (2 * (r : ℝ) / ℓ) * (dist (x n) (ξ ⟨(n : ℝ) * ℓ, mul_nonneg (Nat.cast_nonneg n) hℓ.le⟩) / (n : ℝ)))
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul htrack
  have hev_small := hbound_lim.eventually (gt_mem_nhds hε)
  have hev_big := hinf.eventually (eventually_ge_atTop ((r : ℝ) + 1))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((r : ℝ) + 1) / ℓ)
  filter_upwards [hev_small, hev_big, eventually_ge_atTop (max 1 N₀)] with n hn_sm hn_d hn_N
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans (le_max_left 1 N₀) hn_N
  let t_n : NNReal := ⟨(n : ℝ) * ℓ, mul_nonneg (Nat.cast_nonneg n) hℓ.le⟩
  have htn_gt : (r : ℝ) + 1 < (t_n : ℝ) := by
    have h1 : ((r : ℝ) + 1) / ℓ < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_right 1 N₀) hn_N))
    exact (div_lt_iff₀ hℓ).mp h1
  have htn_pos : (0 : ℝ) < (t_n : ℝ) := by linarith [r.coe_nonneg]
  have hr_tn : (r : ℝ) ≤ (t_n : ℝ) := by linarith
  let d_n := dist o (x n)
  have hdn_pos : 0 < d_n := by linarith [r.coe_nonneg]
  have hr_dn : (r : ℝ) ≤ d_n := by linarith
  have hmin : min 1 ((r : ℝ) / d_n) = (r : ℝ) / d_n := min_eq_right ((div_le_one hdn_pos).mpr hr_dn)
  have h1 : dist (rayProj hcat o (x n) r) (geoSeg hcat o (x n) ((r : ℝ) / (t_n : ℝ))) ≤
      ((r : ℝ) / (t_n : ℝ)) * dist (x n) (ξ t_n) := by
    rw [rayProj, hmin, (geoSeg_spec hcat o (x n)).2.2 _
      ⟨div_nonneg r.coe_nonneg hdn_pos.le, (div_le_one hdn_pos).mpr hr_dn⟩ _
      ⟨div_nonneg r.coe_nonneg htn_pos.le, (div_le_one htn_pos).mpr hr_tn⟩]
    have halg : |(r : ℝ) / d_n - (r : ℝ) / (t_n : ℝ)| * d_n = ((r : ℝ) / (t_n : ℝ)) * |(t_n : ℝ) - d_n| := by
      have heq : (r : ℝ) / d_n - (r : ℝ) / (t_n : ℝ) = ((r : ℝ) / (t_n : ℝ)) * ((t_n : ℝ) - d_n) / d_n := by
        field_simp [hdn_pos.ne', htn_pos.ne']
      rw [heq, abs_div, abs_mul, abs_of_nonneg (div_nonneg r.coe_nonneg htn_pos.le),
        abs_of_pos hdn_pos, div_mul_cancel₀ _ hdn_pos.ne']
    rw [halg]
    have hdiff : |(t_n : ℝ) - d_n| ≤ dist (x n) (ξ t_n) := by
      have hξ : dist o (ξ t_n) = (t_n : ℝ) := ray_dist_zero ξ t_n
      have ha : (t_n : ℝ) - d_n ≤ dist (x n) (ξ t_n) := by
        have := dist_triangle o (x n) (ξ t_n); rw [hξ] at this; linarith
      have hb : d_n - (t_n : ℝ) ≤ dist (x n) (ξ t_n) := by
        have := dist_triangle o (ξ t_n) (x n); rw [hξ, dist_comm (ξ t_n)] at this; linarith
      exact abs_sub_le_iff.mpr ⟨ha, hb⟩
    exact mul_le_mul_of_nonneg_left hdiff (div_nonneg r.coe_nonneg htn_pos.le)
  have h2 : dist (geoSeg hcat o (x n) ((r : ℝ) / (t_n : ℝ))) (ξ r) ≤
      ((r : ℝ) / (t_n : ℝ)) * dist (x n) (ξ t_n) := by
    have hle := cat0_dist_le_mul hcat (geoSeg_spec hcat o (x n)) (seg_of_ray ξ t_n)
      ⟨div_nonneg r.coe_nonneg htn_pos.le, (div_le_one htn_pos).mpr hr_tn⟩
    have hsub : Real.toNNReal (((r : ℝ) / (t_n : ℝ)) * (t_n : ℝ)) = r := by
      rw [div_mul_cancel₀ _ htn_pos.ne', Real.toNNReal_coe]
    simpa [hsub] using hle
  have hcomb : 2 * (((r : ℝ) / (t_n : ℝ)) * dist (x n) (ξ t_n)) =
      (2 * (r : ℝ) / ℓ) * (dist (x n) (ξ t_n) / (n : ℝ)) := by
    change 2 * (((r : ℝ) / ((n : ℝ) * ℓ)) * dist (x n) (ξ t_n)) = _
    field_simp [hn_pos.ne', hℓ.ne']
  calc dist (rayProj hcat o (x n) r) (ξ r)
      ≤ dist (rayProj hcat o (x n) r) (geoSeg hcat o (x n) ((r : ℝ) / (t_n : ℝ))) +
          dist (geoSeg hcat o (x n) ((r : ℝ) / (t_n : ℝ))) (ξ r) := dist_triangle _ _ _
    _ ≤ 2 * (((r : ℝ) / (t_n : ℝ)) * dist (x n) (ξ t_n)) := by linarith
    _ = (2 * (r : ℝ) / ℓ) * (dist (x n) (ξ t_n) / (n : ℝ)) := hcomb
    _ < ε := hn_sm

lemma rayProj_of_ray_eq (hcat : IsCAT0 X) {o : X} (ξ : GeodesicRay o) {r R : NNReal}
    (hrR : (r : ℝ) ≤ R) :
    rayProj hcat o (ξ R) r = ξ r := by
  by_cases hR0 : (R : ℝ) = 0
  · have hR' : R = 0 := by ext; exact hR0
    have hr' : r = 0 := by ext; exact le_antisymm (hrR.trans hR0.le) r.coe_nonneg
    subst hR'; subst hr'
    rw [rayProj_zero, ξ.map_zero']
  · have hRpos : 0 < (R : ℝ) := lt_of_le_of_ne R.coe_nonneg (Ne.symm hR0)
    have hdist : dist o (ξ R) = (R : ℝ) := ray_dist_zero ξ R
    have hmin : min 1 ((r : ℝ) / dist o (ξ R)) = (r : ℝ) / R := by
      rw [hdist]; exact min_eq_right ((div_le_one hRpos).mpr hrR)
    have h01 : (r : ℝ) / R ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg r.coe_nonneg hRpos.le, (div_le_one hRpos).mpr hrR⟩
    rw [rayProj, hmin, seg_unique hcat (geoSeg_spec hcat o (ξ R)) (seg_of_ray ξ R) h01]
    simp [div_mul_cancel₀ _ hR0]

end PiConvergence

/-! ### Section 4: Random Walk Hitting Measure, `(R1)`–`(R3)`, Constancy Lemma, and Missing-Distance Criterion -/

section RandomWalkSection31

/-- Bundle of the hitting measure `ν` on `(GeodesicRay o, borel (GeodesicRay o))` and all
Section 3.1 results (`hitSupport_invariant`, `(R1)`, `(R2)`, `(R3)`, `lem:constancy`,
and `prop:missing_dist`) derived from `RandomWalkPublishedInputs`. -/
structure RandomWalkHittingData {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    (hcat : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (o : Y) (μ : CountableProb H) (ℓ : ℝ) where
  ν : @Measure (GeodesicRay o) (borel (GeodesicRay o))
  prob : @IsProbabilityMeasure (GeodesicRay o) (borel (GeodesicRay o)) ν
  hitSupport_invariant :
    ∀ h : H, ∀ ξ ∈ hitSupport ν, boundaryAct hcat hiso o h ξ ∈ hitSupport ν
  antipodal_ae :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    ∀ᵐ p ∂(ν.prod ν), titsAngle p.1 p.2 = Real.pi
  h_duality_of_support :
    ∀ ξ ∈ hitSupport ν, ∀ ζ ∈ hitSupport ν,
      ∃ a : ℕ → H, TendstoRay o (fun n => a n • o) ξ ∧ TendstoRay o (fun n => (a n)⁻¹ • o) ζ
  double_ergodic_hitting :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    ∀ E : Set (GeodesicRay o × GeodesicRay o), MeasurableSet E →
      (∀ h : H, ∀ ξ η : GeodesicRay o,
        (ξ, η) ∈ E ↔ (boundaryAct hcat hiso o h ξ, boundaryAct hcat hiso o h η) ∈ E) →
      (ν.prod ν) E = 0 ∨ (ν.prod ν) Eᶜ = 0
  lemma_constancy :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    ∀ M : Set (GeodesicRay o), M ⊆ hitSupport ν → M.Nonempty → IsClosed M →
      (∀ h : H, ∀ ξ ∈ M, boundaryAct hcat hiso o h ξ ∈ M) →
      (∀ M' ⊆ M, M'.Nonempty → IsClosed M' →
        (∀ h : H, ∀ ξ ∈ M', boundaryAct hcat hiso o h ξ ∈ M') → M' = M) →
      ∃ θ_M : ℝ, Real.pi / 2 ≤ θ_M ∧ θ_M ≤ Real.pi ∧
        (∀ p ∈ M, ∀ᵐ ξ ∂ν, titsAngle p ξ = θ_M) ∧
        (∀ᵐ ξ ∂ν, ∀ p ∈ M, Real.pi - θ_M ≤ titsAngle ξ p ∧ titsAngle ξ p ≤ θ_M) ∧
        (∀ ξ ∈ hitSupport ν, ∀ p ∈ M, titsAngle ξ p ≤ θ_M)

/-- Single ergodicity of `(GeodesicRay o, ν)` deduced from double ergodicity `(R3)`. -/
lemma single_ergodic_hitting {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ) :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    ∀ E : Set (GeodesicRay o), MeasurableSet E →
      (∀ h : H, ∀ ξ : GeodesicRay o, ξ ∈ E ↔ boundaryAct hcat hiso o h ξ ∈ E) →
      rw.ν E = 0 ∨ rw.ν Eᶜ = 0 := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  intro E hE hEinv
  have hprod : (rw.ν.prod rw.ν) (E ×ˢ Set.univ) = 0 ∨ (rw.ν.prod rw.ν) (E ×ˢ Set.univ)ᶜ = 0 := by
    refine rw.double_ergodic_hitting (E ×ˢ Set.univ) (hE.prod MeasurableSet.univ) ?_
    intro h ξ η
    simp only [Set.mem_prod, Set.mem_univ, and_true]
    exact hEinv h ξ
  have hcompl : (E ×ˢ (Set.univ : Set (GeodesicRay o)))ᶜ = Eᶜ ×ˢ Set.univ := by
    ext ⟨ξ, η⟩; simp
  rw [hcompl, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_one] at hprod
  exact hprod

/-- Every continuous `H`-invariant map `f : GeodesicRay o → α` into a Hausdorff space is
constant on `hitSupport ν`. -/
lemma eq_const_on_hitSupport_of_continuous_invariant {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ)
    {α : Type*} [TopologicalSpace α] [T2Space α] (f : GeodesicRay o → α)
    (hf_cont : Continuous f)
    (hf_inv : ∀ h : H, ∀ ξ : GeodesicRay o, f (boundaryAct hcat hiso o h ξ) = f ξ) :
    ∃ a : α, ∀ ξ ∈ hitSupport rw.ν, f ξ = a := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  obtain ⟨ξ₀, hξ₀⟩ := hitSupport_nonempty hcat rw.ν
  refine ⟨f ξ₀, fun ξ hξ => ?_⟩
  by_contra hne
  obtain ⟨U, V, hU_open, hV_open, hξ_mem, hξ₀_mem, hdisj⟩ := t2_separation hne
  let E := f ⁻¹' U
  let F := f ⁻¹' V
  have hE_open : IsOpen E := hU_open.preimage hf_cont
  have hF_open : IsOpen F := hV_open.preimage hf_cont
  have hE_pos : rw.ν E ≠ 0 := hξ E hE_open hξ_mem
  have hF_pos : rw.ν F ≠ 0 := hξ₀ F hF_open hξ₀_mem
  have hE_inv : ∀ h : H, ∀ η : GeodesicRay o, η ∈ E ↔ boundaryAct hcat hiso o h η ∈ E := by
    intro h η; simp [E, hf_inv h η]
  rcases single_ergodic_hitting rw E hE_open.measurableSet hE_inv with h0 | hcompl0
  · exact hE_pos h0
  · have hFEc : F ⊆ Eᶜ := fun η hηF hηE => Set.disjoint_left.mp hdisj hηE hηF
    exact hF_pos (le_antisymm ((measure_mono hFEc).trans hcompl0.le) bot_le)

/-- **Proposition `prop:missing_dist` (Missing-distance criterion):**
For any nonempty closed `H`-invariant `M ⊆ hitSupport ν` with constancy angle `θ_M ∈ [π/2, π]`:
1. There is a closed symmetric subset `R ⊆ [π - θ_M, θ_M]` such that for `ν × ν`-a.e. `(ξ, ζ)`,
   `∠_T(ξ, ζ) = π` and the set of realized intermediate angles through `M` equals `R`.
2. If `π/2 < θ_M` and `R ≠ [π - θ_M, θ_M]`, then `H` contains a free subgroup `F₂`. -/
theorem proposition_missing_dist {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ)
    (M : Set (GeodesicRay o)) (hM_sub : M ⊆ hitSupport rw.ν)
    (hM_ne : M.Nonempty) (hM_cl : IsClosed M)
    (hM_inv : ∀ h : H, ∀ ξ ∈ M, boundaryAct hcat hiso o h ξ ∈ M)
    (θ_M : ℝ) (hθ_lo : Real.pi / 2 ≤ θ_M) (hθ_hi : θ_M ≤ Real.pi)
    (hconst : ∀ p ∈ M, ∀ᵐ ξ ∂rw.ν, titsAngle p ξ = θ_M) :
    letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    ∃ R : Set ℝ, IsClosed R ∧ R ⊆ Set.Icc (Real.pi - θ_M) θ_M ∧
      (∀ r, r ∈ R ↔ Real.pi - r ∈ R) ∧
      (∀ᵐ p ∂(rw.ν.prod rw.ν), titsAngle p.1 p.2 = Real.pi ∧
        {r ∈ Set.Icc (Real.pi - θ_M) θ_M |
          ∃ q ∈ M, titsAngle p.1 q = r ∧ titsAngle q p.2 = Real.pi - r} = R) ∧
      (Real.pi / 2 < θ_M → R ≠ Set.Icc (Real.pi - θ_M) θ_M → ContainsFreeSubgroup2 H) := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  have _ : SecondCountableTopology (GeodesicRay o) := ray_secondCountable hcat o
  have _ : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  have _ : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have _ : T2Space (GeodesicRay o) := ray_t2Space o
  have _ : BorelSpace (GeodesicRay o × GeodesicRay o) := Prod.borelSpace
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have _ := And.intro hM_sub (And.intro hθ_lo hθ_hi)
  have hM_comp : IsCompact M := hM_cl.isCompact
  let Rset : GeodesicRay o → GeodesicRay o → Set ℝ := fun ξ ζ =>
    {r ∈ Set.Icc (Real.pi - θ_M) θ_M |
      ∃ q ∈ M, titsAngle ξ q = r ∧ titsAngle q ζ = Real.pi - r}
  -- Step 1: For any antipodal pair `(ξ, ζ)`, `Rset ξ ζ` is closed in `ℝ`.
  have hRset_closed : ∀ ξ ζ : GeodesicRay o, titsAngle ξ ζ = Real.pi → IsClosed (Rset ξ ζ) := by
    intro ξ ζ hpi
    refine IsSeqClosed.isClosed fun u r hu hlim => ?_
    have hr_icc : r ∈ Set.Icc (Real.pi - θ_M) θ_M :=
      isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1)
    choose q hqM hq1 hq2 using fun n => (hu n).2
    obtain ⟨q₀, hq₀M, φ, hφ, hqlim⟩ := hM_comp.tendsto_subseq hqM
    have h1 : titsAngle ξ q₀ ≤ r :=
      titsAngle_le_of_tendsto_lim tendsto_const_nhds hqlim
        (by simpa [Function.comp_def, hq1] using hlim.comp hφ.tendsto_atTop)
    have h2 : titsAngle q₀ ζ ≤ Real.pi - r :=
      titsAngle_le_of_tendsto_lim hqlim tendsto_const_nhds
        (by simpa [Function.comp_def, hq2] using (tendsto_const_nhds.sub hlim).comp hφ.tendsto_atTop)
    have htri := pi_le_titsAngle_add_of_eq_pi hcat hpi (p := q₀)
    exact ⟨hr_icc, q₀, hq₀M, by linarith, by linarith⟩
  -- Step 2: For any `a, b : ℝ`, the event `E_I a b` is Borel measurable and `H`-invariant.
  let A : Set (GeodesicRay o × GeodesicRay o) := {p | titsAngle p.1 p.2 = Real.pi}
  have hA_meas : MeasurableSet A :=
    (measurable_titsAngle hcat o) (measurableSet_singleton Real.pi)
  let E_I : ℝ → ℝ → Set (GeodesicRay o × GeodesicRay o) := fun a b =>
    {p | titsAngle p.1 p.2 = Real.pi ∧
      ∃ q ∈ M, titsAngle p.1 q ∈ Set.Icc a b ∧ titsAngle q p.2 = Real.pi - titsAngle p.1 q}
  have hE_meas : ∀ a b : ℝ, MeasurableSet (E_I a b) := by
    intro a b
    let F : Set (GeodesicRay o × GeodesicRay o) :=
      {p | ∃ q ∈ M, titsAngle p.1 q ≤ b ∧ titsAngle q p.2 ≤ Real.pi - a ∧
        titsAngle p.1 q + titsAngle q p.2 ≤ Real.pi}
    have hEq : E_I a b = A ∩ F := by
      ext ⟨ξ, ζ⟩
      simp only [E_I, A, F, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hpi, q, hqM, ⟨ha, hb⟩, hq2⟩
        exact ⟨hpi, q, hqM, hb, by linarith, by linarith⟩
      · rintro ⟨hpi, q, hqM, hb, ha, hsum⟩
        have htri := pi_le_titsAngle_add_of_eq_pi hcat hpi (p := q)
        exact ⟨hpi, q, hqM, ⟨by linarith, hb⟩, by linarith⟩
    have hF_cl : IsClosed F := by
      refine IsSeqClosed.isClosed fun u p hu hlim => ?_
      choose q hqM hqb hqa hqsum using hu
      obtain ⟨q₀, hq₀M, φ, hφ, hqlim⟩ := hM_comp.tendsto_subseq hqM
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
      exact ⟨q₀, hq₀M, h1, h2, by linarith⟩
    rw [hEq]
    exact hA_meas.inter hF_cl.measurableSet
  have hE_inv : ∀ a b : ℝ, ∀ h : H, ∀ ξ η : GeodesicRay o,
      (ξ, η) ∈ E_I a b ↔ (boundaryAct hcat hiso o h ξ, boundaryAct hcat hiso o h η) ∈ E_I a b := by
    intro a b h ξ η
    simp only [E_I, Set.mem_ofPred_eq, titsAngle_boundaryAct]
    constructor
    · rintro ⟨hpi, q, hqM, hqI, hq2⟩
      refine ⟨hpi, boundaryAct hcat hiso o h q, hM_inv h q hqM, ?_, ?_⟩
      · rwa [titsAngle_boundaryAct]
      · rw [titsAngle_boundaryAct, titsAngle_boundaryAct]; exact hq2
    · rintro ⟨hpi, q, hqM, hqI, hq2⟩
      refine ⟨hpi, boundaryAct hcat hiso o h⁻¹ q, hM_inv h⁻¹ q hqM, ?_, ?_⟩
      · have := titsAngle_boundaryAct hcat hiso o h⁻¹ (boundaryAct hcat hiso o h ξ) q
        rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at this
        rwa [this]
      · have h1 := titsAngle_boundaryAct hcat hiso o h⁻¹ (boundaryAct hcat hiso o h ξ) q
        have h2 := titsAngle_boundaryAct hcat hiso o h⁻¹ q (boundaryAct hcat hiso o h η)
        rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h1 h2
        rw [h1, h2]; exact hq2
  -- Step 3: Double ergodicity on rational intervals determines a deterministic closed set `R`.
  let E_rat : ℚ × ℚ → Set (GeodesicRay o × GeodesicRay o) := fun ab =>
    E_I (max (Real.pi - θ_M) (ab.1 : ℝ)) (min θ_M (ab.2 : ℝ))
  have hE_rat_iff : ∀ (ab : ℚ × ℚ) (p : GeodesicRay o × GeodesicRay o),
      titsAngle p.1 p.2 = Real.pi →
      (p ∈ E_rat ab ↔ (Rset p.1 p.2 ∩ Set.Icc (ab.1 : ℝ) (ab.2 : ℝ)).Nonempty) := by
    intro ab p hpi
    simp only [E_rat, E_I, Rset, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨-, q, hqM, ⟨hlo, hhi⟩, hq2⟩
      exact ⟨titsAngle p.1 q, ⟨⟨(le_max_left _ _).trans hlo, hhi.trans (min_le_left _ _)⟩,
        q, hqM, rfl, hq2⟩, (le_max_right _ _).trans hlo, hhi.trans (min_le_right _ _)⟩
    · rintro ⟨r, ⟨⟨h1, h2⟩, q, hqM, rfl, hq2⟩, h3, h4⟩
      exact ⟨hpi, q, hqM, ⟨max_le h1 h3, le_min h2 h4⟩, hq2⟩
  have h01 : ∀ ab : ℚ × ℚ, (rw.ν.prod rw.ν) (E_rat ab) = 0 ∨ (rw.ν.prod rw.ν) (E_rat ab)ᶜ = 0 :=
    fun ab => rw.double_ergodic_hitting (E_rat ab) (hE_meas _ _) (hE_inv _ _)
  let R : Set ℝ :=
    {r ∈ Set.Icc (Real.pi - θ_M) θ_M |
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
  -- From a single generic pair we get closedness, containment, and symmetry of `R`.
  have h_ae_swap : ∀ᵐ p ∂(rw.ν.prod rw.ν),
      (titsAngle p.1 p.2 = Real.pi ∧ Rset p.1 p.2 = R) ∧
      (titsAngle p.2 p.1 = Real.pi ∧ Rset p.2 p.1 = R) := by
    have hsw : ∀ᵐ p ∂(rw.ν.prod rw.ν), titsAngle p.2 p.1 = Real.pi ∧ Rset p.2 p.1 = R := by
      have hmp : MeasurePreserving Prod.swap (rw.ν.prod rw.ν) (rw.ν.prod rw.ν) :=
        Measure.measurePreserving_swap
      exact hmp.quasiMeasurePreserving.ae h_ae_eq
    filter_upwards [h_ae_eq, hsw] with p h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨p_gen, ⟨hp_pi, hp_R⟩, ⟨-, hp_R'⟩⟩ := h_ae_swap.exists
  have hR_cl : IsClosed R := hp_R ▸ hRset_closed p_gen.1 p_gen.2 hp_pi
  have hR_sub : R ⊆ Set.Icc (Real.pi - θ_M) θ_M := fun _ hr => hr.1
  have hR_symm : ∀ r, r ∈ R ↔ Real.pi - r ∈ R := by
    intro r
    have hL : r ∈ R ↔ r ∈ Rset p_gen.1 p_gen.2 := by rw [hp_R]
    have hR' : Real.pi - r ∈ R ↔ Real.pi - r ∈ Rset p_gen.2 p_gen.1 := by rw [hp_R']
    rw [hL, hR']
    simp only [Rset, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, q, hqM, hq1, hq2⟩
      refine ⟨⟨by linarith, by linarith⟩, q, hqM, ?_, ?_⟩
      · rw [titsAngle_symm]; exact hq2
      · rw [titsAngle_symm, sub_sub_cancel]; exact hq1
    · rintro ⟨⟨h1, h2⟩, q, hqM, hq1, hq2⟩
      refine ⟨⟨by linarith, by linarith⟩, q, hqM, ?_, ?_⟩
      · rw [titsAngle_symm]; linarith
      · rw [titsAngle_symm]; exact hq1
  refine ⟨R, hR_cl, hR_sub, hR_symm, h_ae_eq, fun hθ_gt hR_ne => ?_⟩
  -- Step 4: Part (2) — Missing distance implies `ContainsFreeSubgroup2 H` via ping-pong.
  have h_exists_r : ∃ r : ℝ, Real.pi - θ_M < r ∧ r < θ_M ∧ r ≤ Real.pi / 2 ∧ r ∉ R := by
    have hnot_sub : ¬ Set.Icc (Real.pi - θ_M) θ_M ⊆ R := fun hsub =>
      hR_ne (Set.Subset.antisymm hR_sub hsub)
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨r₀, ⟨hr₀_lo, hr₀_hi⟩, hr₀_not⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hR_cl.isOpen_compl r₀ hr₀_not
    let step := min (δ / 2) ((θ_M - (Real.pi - θ_M)) / 4)
    have hstep_pos : 0 < step := lt_min (by positivity) (by linarith)
    have hstep_lt_δ : step < δ := (min_le_left _ _).trans_lt (by linarith)
    have hex1 : ∃ r₁ : ℝ, Real.pi - θ_M < r₁ ∧ r₁ < θ_M ∧ r₁ ∉ R := by
      by_cases h1 : r₀ = Real.pi - θ_M
      · refine ⟨r₀ + step, by linarith, by linarith [min_le_right (δ / 2) ((θ_M - (Real.pi - θ_M)) / 4)], ?_⟩
        exact hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hstep_pos, hstep_lt_δ])
      · by_cases h2 : r₀ = θ_M
        · refine ⟨r₀ - step, by linarith [min_le_right (δ / 2) ((θ_M - (Real.pi - θ_M)) / 4)], by linarith, ?_⟩
          exact hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hstep_pos, hstep_lt_δ])
        · exact ⟨r₀, lt_of_le_of_ne hr₀_lo (Ne.symm h1), lt_of_le_of_ne hr₀_hi h2, hr₀_not⟩
    rcases hex1 with ⟨r₁, hr₁_lo, hr₁_hi, hr₁_not⟩
    refine ⟨min r₁ (Real.pi - r₁), lt_min hr₁_lo (by linarith),
      (min_le_left _ _).trans_lt hr₁_hi, ?_, ?_⟩
    · rcases le_total r₁ (Real.pi / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    · rcases min_choice r₁ (Real.pi - r₁) with h | h <;> rw [h]
      · exact hr₁_not
      · exact fun hmem => hr₁_not ((hR_symm r₁).mpr hmem)
  rcases h_exists_r with ⟨r, hr_lo, hr_hi, hr_half, hr_not⟩
  -- Pick `p₀ ∈ M` and four generic points `x₀, x₁, x₂, x₃ ∈ hitSupport ν`.
  obtain ⟨p₀, hp₀M⟩ := hM_ne
  let Good : GeodesicRay o → GeodesicRay o → Prop := fun x y =>
    (titsAngle x y = Real.pi ∧ Rset x y = R) ∧ (titsAngle y x = Real.pi ∧ Rset y x = R)
  have hS_ae : ∀ᵐ x ∂rw.ν, x ∈ hitSupport rw.ν := by
    rw [ae_iff]; exact measure_hitSupport_compl_eq_zero hcat rw.ν
  have hW_ae : ∀ᵐ x ∂rw.ν,
      x ∈ hitSupport rw.ν ∧ titsAngle p₀ x = θ_M ∧ ∀ᵐ y ∂rw.ν, Good x y := by
    have hgood_ae : ∀ᵐ x ∂rw.ν, ∀ᵐ y ∂rw.ν, Good x y := Measure.ae_ae_of_ae_prod h_ae_swap
    filter_upwards [hS_ae, hconst p₀ hp₀M, hgood_ae] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  obtain ⟨x₀, hx₀S, hx₀p, hx₀g⟩ := hW_ae.exists
  obtain ⟨x₁, ⟨hx₁S, hx₁p, hx₁g⟩, h01_g⟩ := (hW_ae.and hx₀g).exists
  obtain ⟨x₂, ⟨⟨hx₂S, hx₂p, hx₂g⟩, h02_g⟩, h12_g⟩ := ((hW_ae.and hx₀g).and hx₁g).exists
  obtain ⟨x₃, ⟨⟨⟨hx₃S, hx₃p, -⟩, h03_g⟩, h13_g⟩, h23_g⟩ :=
    (((hW_ae.and hx₀g).and hx₁g).and hx₂g).exists
  let pts : Fin 4 → GeodesicRay o := ![x₀, x₁, x₂, x₃]
  have hpts_S : ∀ i : Fin 4, pts i ∈ hitSupport rw.ν := by
    intro i; fin_cases i <;> assumption
  have hpts_p0 : ∀ i : Fin 4, titsAngle p₀ (pts i) = θ_M := by
    intro i; fin_cases i <;> assumption
  have hpts_good : ∀ i j : Fin 4, i ≠ j → titsAngle (pts i) (pts j) = Real.pi ∧ Rset (pts i) (pts j) = R := by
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
  -- Define `B i` (closed) and `O i` (open), and construct pairwise disjoint open `U i ⊇ B i`.
  let B : Fin 4 → Set (GeodesicRay o) := fun i => {q ∈ M | titsAngle (pts i) q ≤ r}
  let O : Fin 4 → Set (GeodesicRay o) := fun i => {q | Real.pi - r < titsAngle (pts i) q}
  have hB_cl : ∀ i, IsClosed (B i) := fun i => hM_cl.inter (isClosed_titsAngle_right_le o (pts i) r)
  have hO_open : ∀ i, IsOpen (O i) := fun i => isOpen_titsAngle_right_gt o (pts i) (Real.pi - r)
  have hp0_not_B : ∀ i, p₀ ∉ B i := fun i h => by
    have h1 := h.2
    rw [titsAngle_symm, hpts_p0 i] at h1
    linarith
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
      ⟨⟨hr_lo.le, hr_hi.le⟩, q, hq.1, hq_eq1, hq_eq2⟩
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
      ⟨⟨hr_lo.le, hr_hi.le⟩, q, hqi.1, h1, h2⟩
    rw [hRij] at hr_mem
    exact hr_not hr_mem
  -- Separate closed sets `B i` with pairwise disjoint open neighborhoods `U i` satisfying
  -- `p₀ ∉ closure (U i)` and `closure (U i) ⊆ O j` for `j ≠ i`.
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
      -- Choose separation for `i < j` and symmetrize.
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
  rcases hU_exists with ⟨U, hU_op, hBU, hp0_not_cl, hU_disj, hclU_sub_O⟩
  -- Contraction helper via `lemma_pi_conv`.
  have hcontract : ∀ (g : ℕ → H) (i j : Fin 4) (K : Set (GeodesicRay o)),
      TendstoRay o (fun n => g n • o) (pts i) →
      TendstoRay o (fun n => (g n)⁻¹ • o) (pts j) →
      IsCompact K → K ⊆ M → K ⊆ O j →
      ∀ᶠ n in atTop, ∀ p ∈ K, boundaryAct hcat hiso o (g n) p ∈ U i := by
    intro g i j K hg hginv hK_comp hKM hKO
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, ∃ p ∈ K, boundaryAct hcat hiso o (g n) p ∉ U i := by
      simpa [Filter.Frequently, Filter.Eventually] using hnot
    obtain ⟨φ, hφ, hφ_bad⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose q hqK hq_not using hφ_bad
    obtain ⟨p, hpK, ψ, hψ, hplim⟩ := hK_comp.tendsto_subseq hqK
    have hgpM : ∀ k, boundaryAct hcat hiso o (g (φ (ψ k))) (q (ψ k)) ∈ M :=
      fun k => hM_inv _ _ (hKM (hqK (ψ k)))
    obtain ⟨p', hp'M, χ, hχ, hgp_lim⟩ := hM_comp.tendsto_subseq hgpM
    have hp'_not : p' ∉ U i := by
      have hmem : p' ∈ (U i)ᶜ :=
        (hU_op i).isClosed_compl.mem_of_tendsto hgp_lim
          (Eventually.of_forall fun k => hq_not (ψ (χ k)))
      exact hmem
    have hsub_mono : StrictMono (fun k => φ (ψ (χ k))) := hφ.comp (hψ.comp hχ)
    have hga : TendstoRay o (fun k => g (φ (ψ (χ k))) • o) (pts i) := by
      rw [tendstoRay_iff_rayProj hcat] at hg ⊢
      exact ⟨hg.1.comp hsub_mono.tendsto_atTop, fun s => (hg.2 s).comp hsub_mono.tendsto_atTop⟩
    have hgainv : TendstoRay o (fun k => (g (φ (ψ (χ k))))⁻¹ • o) (pts j) := by
      rw [tendstoRay_iff_rayProj hcat] at hginv ⊢
      exact ⟨hginv.1.comp hsub_mono.tendsto_atTop, fun s => (hginv.2 s).comp hsub_mono.tendsto_atTop⟩
    have hpi := lemma_pi_conv hcat hiso hga hgainv (hplim.comp hχ.tendsto_atTop) hgp_lim
    have hpO : Real.pi - r < titsAngle (pts j) p := hKO hpK
    have hp'_in_B : p' ∈ B i := ⟨hp'M, by linarith⟩
    exact hp'_not (hBU i hp'_in_B)
  -- Apply `(R2)` to `(x₀, x₁)` and `(x₂, x₃)`.
  obtain ⟨a_seq, ha_pos, ha_neg⟩ := rw.h_duality_of_support x₀ (hpts_S 0) x₁ (hpts_S 1)
  obtain ⟨b_seq, hb_pos, hb_neg⟩ := rw.h_duality_of_support x₂ (hpts_S 2) x₃ (hpts_S 3)
  have ha_neg_inv : TendstoRay o (fun n => ((a_seq n)⁻¹)⁻¹ • o) (pts 0) := by
    simpa [pts, inv_inv] using ha_pos
  have hb_neg_inv : TendstoRay o (fun n => ((b_seq n)⁻¹)⁻¹ • o) (pts 2) := by
    simpa [pts, inv_inv] using hb_pos
  let K0 : Set (GeodesicRay o) := ({p₀} ∪ closure (U 0) ∪ closure (U 2) ∪ closure (U 3)) ∩ M
  let K1 : Set (GeodesicRay o) := ({p₀} ∪ closure (U 1) ∪ closure (U 2) ∪ closure (U 3)) ∩ M
  let K2 : Set (GeodesicRay o) := ({p₀} ∪ closure (U 0) ∪ closure (U 1) ∪ closure (U 2)) ∩ M
  let K3 : Set (GeodesicRay o) := ({p₀} ∪ closure (U 0) ∪ closure (U 1) ∪ closure (U 3)) ∩ M
  have hK0_comp : IsCompact K0 :=
    ((((isClosed_singleton.union isClosed_closure).union isClosed_closure).union isClosed_closure).inter hM_cl).isCompact
  have hK1_comp : IsCompact K1 :=
    ((((isClosed_singleton.union isClosed_closure).union isClosed_closure).union isClosed_closure).inter hM_cl).isCompact
  have hK2_comp : IsCompact K2 :=
    ((((isClosed_singleton.union isClosed_closure).union isClosed_closure).union isClosed_closure).inter hM_cl).isCompact
  have hK3_comp : IsCompact K3 :=
    ((((isClosed_singleton.union isClosed_closure).union isClosed_closure).union isClosed_closure).inter hM_cl).isCompact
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
  obtain ⟨N, hN0, hN1, hN2, hN3⟩ :=
    (hev0.and (hev1.and (hev2.and hev3))).exists
  let a := a_seq N
  let b := b_seq N
  let V0 := U 0 ∩ M
  let V1 := U 1 ∩ M
  let V2 := U 2 ∩ M
  let V3 := U 3 ∩ M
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
      · exact ⟨hN0 x ⟨Or.inl (Or.inl (Or.inl rfl)), hp₀M⟩, hM_inv a x hp₀M⟩
      · exact ⟨hN0 x ⟨Or.inl (Or.inl (Or.inr (subset_closure hx.1))), hx.2⟩, hM_inv a x hx.2⟩
      · exact ⟨hN0 x ⟨Or.inl (Or.inr (subset_closure hx.1)), hx.2⟩, hM_inv a x hx.2⟩
      · exact ⟨hN0 x ⟨Or.inr (subset_closure hx.1), hx.2⟩, hM_inv a x hx.2⟩
    · rintro x (rfl | hx | hx | hx)
      · exact ⟨hN1 x ⟨Or.inl (Or.inl (Or.inl rfl)), hp₀M⟩, hM_inv a⁻¹ x hp₀M⟩
      · exact ⟨hN1 x ⟨Or.inl (Or.inl (Or.inr (subset_closure hx.1))), hx.2⟩, hM_inv a⁻¹ x hx.2⟩
      · exact ⟨hN1 x ⟨Or.inl (Or.inr (subset_closure hx.1)), hx.2⟩, hM_inv a⁻¹ x hx.2⟩
      · exact ⟨hN1 x ⟨Or.inr (subset_closure hx.1), hx.2⟩, hM_inv a⁻¹ x hx.2⟩
    · rintro x (rfl | hx | hx | hx)
      · exact ⟨hN2 x ⟨Or.inl (Or.inl (Or.inl rfl)), hp₀M⟩, hM_inv b x hp₀M⟩
      · exact ⟨hN2 x ⟨Or.inl (Or.inl (Or.inr (subset_closure hx.1))), hx.2⟩, hM_inv b x hx.2⟩
      · exact ⟨hN2 x ⟨Or.inl (Or.inr (subset_closure hx.1)), hx.2⟩, hM_inv b x hx.2⟩
      · exact ⟨hN2 x ⟨Or.inr (subset_closure hx.1), hx.2⟩, hM_inv b x hx.2⟩
    · rintro x (rfl | hx | hx | hx)
      · exact ⟨hN3 x ⟨Or.inl (Or.inl (Or.inl rfl)), hp₀M⟩, hM_inv b⁻¹ x hp₀M⟩
      · exact ⟨hN3 x ⟨Or.inl (Or.inl (Or.inr (subset_closure hx.1))), hx.2⟩, hM_inv b⁻¹ x hx.2⟩
      · exact ⟨hN3 x ⟨Or.inl (Or.inr (subset_closure hx.1)), hx.2⟩, hM_inv b⁻¹ x hx.2⟩
      · exact ⟨hN3 x ⟨Or.inr (subset_closure hx.1), hx.2⟩, hM_inv b⁻¹ x hx.2⟩
  exact ⟨FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b), hping⟩

/-- Construct `RandomWalkHittingData` from `RandomWalkPublishedInputs` for any proper CAT(0)
space `Y`, isometric action of a countable group `H`, and symmetric generating finite-first-moment
measure `μ` with positive linear drift `ℓ > 0`. -/
noncomputable def randomWalkHittingData
    (hrw : RandomWalkPublishedInputs)
    {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    (hcat : IsCAT0 Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (o : Y) (μ : CountableProb H) (ℓ : ℝ)
    (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating) (hmom : μ.HasFiniteFirstMoment o)
    (hℓ : 0 < ℓ) (hdrift : HasLinearDrift μ o ℓ) :
    RandomWalkHittingData hcat hiso o μ ℓ := by
  letI : ∀ _ : ℤ, MeasurableSpace H := fun _ => ⊤
  letI : MeasurableSpace H := ⊤
  letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  haveI : BorelSpace (GeodesicRay o) := ⟨rfl⟩
  haveI : SecondCountableTopology (GeodesicRay o) := ray_secondCountable hcat o
  haveI : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  haveI : CompactSpace (GeodesicRay o) := ray_compactSpace o
  haveI : T2Space (GeodesicRay o) := ray_t2Space o
  haveI : BorelSpace (GeodesicRay o × GeodesicRay o) := Prod.borelSpace
  let P := walkSpaceMeasure μ
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_walkSpaceMeasure μ
  -- Extract the cited Kingman + Karlsson–Margulis + Kaimanovich objects via `Classical.choose`.
  have hraw := hrw.kingman_km_kai Y H o μ ℓ hcat hiso hsym hgen hmom hℓ hdrift
  let ξ_pos : (ℤ → H) → GeodesicRay o := Classical.choose hraw
  have hraw1 := Classical.choose_spec hraw
  let B : Type := Classical.choose hraw1
  have hraw2 := Classical.choose_spec hraw1
  let mB : MeasurableSpace B := Classical.choose hraw2
  have hraw3 := Classical.choose_spec hraw2
  let ν_B : @Measure B mB := Classical.choose hraw3
  have hraw4 := Classical.choose_spec hraw3
  let actB : MulAction H B := Classical.choose hraw4
  have hraw5 := Classical.choose_spec hraw4
  let π_B : B → GeodesicRay o := Classical.choose hraw5
  have hspec := Classical.choose_spec hraw5
  obtain ⟨hξ_meas, hξ_dep, hkingman, hkm, hshift_tr, hνB_prob, hπ_meas, hactB_meas,
    hπ_equiv, hπ_map, hkai_erg⟩ := hspec
  let ν : @Measure (GeodesicRay o) (borel (GeodesicRay o)) := P.map ξ_pos
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hξ_meas.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure ν := hν_prob
  -- Shift equivariance in terms of `boundaryAct`, and its `n`-step iteration.
  have hshift_act : ∀ᵐ ω ∂P, ξ_pos ω = boundaryAct hcat hiso o (ω 0) (ξ_pos (walkShift ω)) := by
    filter_upwards [hshift_tr] with ω hω
    exact (isBoundaryTranslate_iff_boundaryAct hcat hiso (ω 0) _ _).mp hω
  have hshift_iter_act : ∀ n : ℕ,
      ∀ᵐ ω ∂P, ξ_pos ω = boundaryAct hcat hiso o (walkPos ω n) (ξ_pos (walkShift^[n] ω)) := by
    intro n
    induction n with
    | zero =>
      filter_upwards with ω
      simp [walkPos, boundaryAct_one]
    | succ n ih =>
      have hsh : ∀ᵐ ω ∂P,
          ξ_pos (walkShift ω) =
            boundaryAct hcat hiso o (walkPos (walkShift ω) n) (ξ_pos (walkShift^[n] (walkShift ω))) :=
        (walkShift_measurePreserving μ).quasiMeasurePreserving.ae ih
      filter_upwards [hshift_act, hsh] with ω h1 h2
      rw [walkPos_succ_shift, boundaryAct_mul, Function.iterate_succ_apply]
      rw [h1, h2]
  -- `μ`-stationarity of `ν`.
  have hstationary : ∀ (A : Set (GeodesicRay o)), MeasurableSet A →
      ν A = ∑' g : H, ENNReal.ofReal (μ.weight g) * ν ((boundaryAct hcat hiso o g)⁻¹' A) := by
    intro A hA
    have hmeas_act : Measurable (fun p : H × GeodesicRay o => boundaryAct hcat hiso o p.1 p.2) := by
      intro s hs
      have hEq : (fun p : H × GeodesicRay o => boundaryAct hcat hiso o p.1 p.2) ⁻¹' s =
          ⋃ g : H, ({g} : Set H) ×ˢ ((boundaryAct hcat hiso o g)⁻¹' s) := by
        ext ⟨g, ξ⟩; simp
      rw [hEq]
      refine MeasurableSet.iUnion fun g => (MeasurableSet.of_discrete).prod ?_
      exact (continuous_boundaryAct hcat hiso o g).measurable hs
    have hdisj : Disjoint ({(0 : ℤ)} : Set ℤ) {k : ℤ | (1 : ℤ) ≤ k} := by
      rw [Set.disjoint_left]; intro k hk1 hk2; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at hk1 hk2; omega
    have hmeas_shift : Measurable (fun ω : ℤ → H => ξ_pos (walkShift ω)) :=
      hξ_meas.comp (walkShift_measurePreserving μ).measurable
    have hprod_map : P.map (fun ω => (ω 0, ξ_pos (walkShift ω))) = μ.toMeasure.prod ν := by
      have h := map_prod_eq_prod_of_disjoint_coords μ {(0 : ℤ)} {k : ℤ | (1 : ℤ) ≤ k} hdisj
        (fun ω => ω 0) (fun ω => ξ_pos (walkShift ω))
        (measurable_pi_apply 0) hmeas_shift
        (fun ω₁ ω₂ h => h 0 rfl)
        (fun ω₁ ω₂ h => hξ_dep _ _ fun n => h ((n : ℤ) + 1) (by simp only [Set.mem_ofPred_eq]; omega))
      have hmap0 : P.map (fun ω : ℤ → H => ω 0) = μ.toMeasure := by
        dsimp [P, walkSpaceMeasure]; exact Measure.infinitePi_map_eval (fun _ : ℤ => μ.toMeasure) 0
      have hmap1 : P.map (fun ω : ℤ → H => ξ_pos (walkShift ω)) = ν := by
        rw [show (fun ω => ξ_pos (walkShift ω)) = ξ_pos ∘ walkShift from rfl,
          ← Measure.map_map hξ_meas (walkShift_measurePreserving μ).measurable,
          (walkShift_measurePreserving μ).map_eq]
      rw [hmap0, hmap1] at h
      exact h
    have h1 : ν A = P (ξ_pos ⁻¹' A) := Measure.map_apply hξ_meas hA
    have h2 : P (ξ_pos ⁻¹' A) =
        P ((fun ω => boundaryAct hcat hiso o (ω 0) (ξ_pos (walkShift ω))) ⁻¹' A) := by
      refine measure_congr ?_
      filter_upwards [hshift_act] with ω hω
      change (ξ_pos ω ∈ A) = (boundaryAct hcat hiso o (ω 0) (ξ_pos (walkShift ω)) ∈ A)
      rw [hω]
    have h3 : P ((fun ω => boundaryAct hcat hiso o (ω 0) (ξ_pos (walkShift ω))) ⁻¹' A) =
        (μ.toMeasure.prod ν) ((fun p : H × GeodesicRay o => boundaryAct hcat hiso o p.1 p.2) ⁻¹' A) := by
      rw [← hprod_map, Measure.map_apply ((measurable_pi_apply 0).prodMk hmeas_shift) (hmeas_act hA)]
      rfl
    rw [h1, h2, h3, Measure.prod_apply (hmeas_act hA), lintegral_toMeasure_eq_tsum]
    rfl
  -- 1. `H`-invariance of `hitSupport ν`.
  have hS_inv : ∀ h : H, ∀ ξ ∈ hitSupport ν, boundaryAct hcat hiso o h ξ ∈ hitSupport ν := by
    have hsupp_inv : ∀ g ∈ μ.supp, ∀ ξ ∈ hitSupport ν, boundaryAct hcat hiso o g ξ ∈ hitSupport ν := by
      intro g hg ξ hξ U hU_op hmem
      let V := (boundaryAct hcat hiso o g)⁻¹' U
      have hV_op : IsOpen V := hU_op.preimage (continuous_boundaryAct hcat hiso o g)
      have hνV : ν V ≠ 0 := hξ V hV_op hmem
      have hstat := hstationary U hU_op.measurableSet
      intro hνU0
      rw [hνU0] at hstat
      have hle : ENNReal.ofReal (μ.weight g) * ν V ≤ 0 := by
        calc ENNReal.ofReal (μ.weight g) * ν V
            ≤ ∑' h : H, ENNReal.ofReal (μ.weight h) * ν ((boundaryAct hcat hiso o h)⁻¹' U) := by
              dsimp [V]
              exact ENNReal.le_tsum
                (f := fun h : H => ENNReal.ofReal (μ.weight h) * ν ((boundaryAct hcat hiso o h)⁻¹' U)) g
          _ = 0 := hstat.symm
      have hmul0 : ENNReal.ofReal (μ.weight g) * ν V = 0 := le_antisymm hle bot_le
      rcases mul_eq_zero.mp hmul0 with hwg | hV0
      · have hpos : 0 < ENNReal.ofReal (μ.weight g) := ENNReal.ofReal_pos.mpr hg
        exact hpos.ne' hwg
      · exact hνV hV0
    let K : Subgroup H :=
      { carrier := {h : H | ∀ ξ : GeodesicRay o,
          ξ ∈ hitSupport ν ↔ boundaryAct hcat hiso o h ξ ∈ hitSupport ν}
        one_mem' := fun ξ => by simp [boundaryAct_one]
        mul_mem' := fun {a b} ha hb ξ => by
          rw [boundaryAct_mul]; exact (hb ξ).trans (ha (boundaryAct hcat hiso o b ξ))
        inv_mem' := fun {a} ha ξ => by
          have := ha (boundaryAct hcat hiso o a⁻¹ ξ)
          rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one] at this
          exact this.symm }
    have hK_top : K = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      intro g hg ξ
      constructor
      · exact hsupp_inv g hg ξ
      · intro hmem
        have hginv : g⁻¹ ∈ μ.supp := by change 0 < μ.weight g⁻¹; rw [hsym g]; exact hg
        have h1 := hsupp_inv g⁻¹ hginv _ hmem
        rwa [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h1
    intro h ξ hξ
    have hh : h ∈ K := hK_top.symm ▸ Subgroup.mem_top h
    exact (hh ξ).mp hξ
  -- 2. `(R1)` Generic antipodality.
  have hantipodal : ∀ᵐ p ∂(ν.prod ν), titsAngle p.1 p.2 = Real.pi := by
    let ξ_neg : (ℤ → H) → GeodesicRay o := fun ω => ξ_pos (walkRev ω)
    have hrev_mp := walkRev_measurePreserving μ hsym
    have hξneg_meas : Measurable ξ_neg := hξ_meas.comp hrev_mp.measurable
    have hprod_pm : P.map (fun ω => (ξ_pos ω, ξ_neg ω)) = ν.prod ν := by
      have hdisj : Disjoint {k : ℤ | 0 ≤ k} {k : ℤ | k < 0} := by
        rw [Set.disjoint_left]; intro k h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega
      have h := map_prod_eq_prod_of_disjoint_coords μ {k : ℤ | 0 ≤ k} {k : ℤ | k < 0} hdisj
        ξ_pos ξ_neg hξ_meas hξneg_meas
        (fun ω₁ ω₂ h => hξ_dep ω₁ ω₂ fun n => h (n : ℤ) (Int.natCast_nonneg n))
        (fun ω₁ ω₂ h => hξ_dep (walkRev ω₁) (walkRev ω₂) fun n => by
          dsimp [walkRev]; congr 1; exact h (-1 - (n : ℤ)) (by simp only [Set.mem_ofPred_eq]; omega))
      have hmap_neg : P.map ξ_neg = ν := by
        rw [show ξ_neg = ξ_pos ∘ walkRev from rfl,
          ← Measure.map_map hξ_meas hrev_mp.measurable, hrev_mp.map_eq]
      rw [hmap_neg] at h
      exact h
    -- Show `∀ᵐ ω ∂P, titsAngle (ξ_pos ω) (ξ_neg ω) = Real.pi`.
    have h_ae_ω : ∀ᵐ ω ∂P, titsAngle (ξ_pos ω) (ξ_neg ω) = Real.pi := by
      let X : ℕ → (ℤ → H) → ℝ := fun n ω => dist (walkNeg ω n • o) (walkPos ω n • o) / (n : ℝ)
      -- Law equality: `X n` has the same law as `2 * (dist o (walkPos ω (2n) • o) / (2n))`.
      have hX_in_prob : ∀ ε > 0, Tendsto (fun n : ℕ => P {ω | ε ≤ |X n ω - 2 * ℓ|}) atTop (nhds 0) := by
        intro ε hε
        let Y_m : ℕ → (ℤ → H) → ℝ := fun m ω => dist o (walkPos ω m • o) / (m : ℝ)
        let A_tail : ℕ → Set (ℤ → H) := fun N => ⋃ m ≥ N, {ω | ε / 2 ≤ |Y_m m ω - ℓ|}
        have hY_meas : ∀ m : ℕ, Measurable (Y_m m) := fun m =>
          ((measurable_from_top (f := fun g : H => dist o (g • o))).comp (measurable_walkPos m)).div_const _
        have hA_meas : ∀ N : ℕ, MeasurableSet (A_tail N) := fun N =>
          MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
            (continuous_abs.measurable.comp ((hY_meas m).sub measurable_const)) measurableSet_Ici
        have hA_anti : Antitone A_tail := fun M N hMN =>
          Set.biUnion_subset_biUnion_left fun m hm => le_trans hMN hm
        have hA_inter_null : P (⋂ N : ℕ, A_tail N) = 0 := by
          have hsub : (⋂ N : ℕ, A_tail N) ⊆ {ω | ¬ Tendsto (fun m => Y_m m ω) atTop (nhds ℓ)} := by
            intro ω hω hlim
            obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
            rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N) with ⟨m, hmN, hm_far⟩
            simp only [Set.mem_ofPred_eq] at hm_far
            have hlt := hN m hmN
            rw [Real.dist_eq] at hlt
            linarith
          have hnull : P {ω | ¬ Tendsto (fun m => Y_m m ω) atTop (nhds ℓ)} = 0 := by
            rw [← ae_iff]; exact hkingman
          exact le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
        have hA_tendsto : Tendsto (fun N : ℕ => P (A_tail N)) atTop (nhds 0) := by
          rw [← hA_inter_null]
          exact tendsto_measure_iInter_atTop (fun N => (hA_meas N).nullMeasurableSet) hA_anti
            ⟨0, measure_ne_top P _⟩
        have hle_tail : ∀ᶠ n : ℕ in atTop, P {ω | ε ≤ |X n ω - 2 * ℓ|} ≤ P (A_tail (2 * n)) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          let τ : (ℤ → H) → (ℤ → H) := fun ω k => ω (k - (n : ℤ))
          have hτ_mp : MeasurePreserving τ P P :=
            reindex_measurePreserving μ (Equiv.addRight (n : ℤ))
          have hX_eq : ∀ ω : ℤ → H, X n ω = 2 * Y_m (2 * n) (τ ω) := fun ω => by
            dsimp [X, Y_m, τ]
            have hd : dist (walkNeg ω n • o) (walkPos ω n • o) =
                dist o (walkPos (fun k => ω (k - (n : ℤ))) (2 * n) • o) := by
              rw [← walkNeg_inv_mul_walkPos ω n, mul_smul,
                ← (hiso (walkNeg ω n)).dist_eq o ((walkNeg ω n)⁻¹ • walkPos ω n • o),
                smul_inv_smul]
            rw [hd]; push_cast; field_simp [hn_pos.ne']
          have hpre : {ω | ε ≤ |X n ω - 2 * ℓ|} = τ ⁻¹' {ω | ε / 2 ≤ |Y_m (2 * n) ω - ℓ|} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, hX_eq]
            have habs : |2 * Y_m (2 * n) (τ ω) - 2 * ℓ| = 2 * |Y_m (2 * n) (τ ω) - ℓ| := by
              rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [habs]
            constructor <;> intro h <;> linarith
          have hmeas_ev : MeasurableSet {ω : ℤ → H | ε / 2 ≤ |Y_m (2 * n) ω - ℓ|} :=
            (continuous_abs.measurable.comp ((hY_meas (2 * n)).sub measurable_const)) measurableSet_Ici
          rw [hpre, hτ_mp.measure_preimage hmeas_ev.nullMeasurableSet]
          exact measure_mono fun ω hω => Set.mem_iUnion₂.mpr ⟨2 * n, le_rfl, hω⟩
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (show Tendsto (fun n : ℕ => P (A_tail (2 * n))) atTop (nhds 0) from
            hA_tendsto.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => show b ≤ 2 * n by omega⟩))
          (Eventually.of_forall fun _ => bot_le) hle_tail
      -- Extract a fast-converging subsequence `n_k` with `∑ P(|X_{n_k} - 2ℓ| ≥ 1/(k+1)) < ∞`.
      have hex_nk : ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ n ∧
          P {ω | 1 / ((k : ℝ) + 1) ≤ |X n ω - 2 * ℓ|} ≤ ((1 / 2 : ENNReal) ^ k) := by
        intro k
        have hpos : (0 : ENNReal) < (1 / 2 : ENNReal) ^ k :=
          ENNReal.pow_pos (by norm_num) k
        have hlim := hX_in_prob (1 / ((k : ℝ) + 1)) (by positivity)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
        exact ⟨max (k + 1) N, le_max_left _ _, (hN _ (le_max_right _ _)).le⟩
      choose nk hnk_ge hnk_prob using hex_nk
      have hX_sub_ae : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => X (nk k) ω) atTop (nhds (2 * ℓ)) := by
        let Bad : ℕ → Set (ℤ → H) := fun k => {ω | 1 / ((k : ℝ) + 1) ≤ |X (nk k) ω - 2 * ℓ|}
        have hlim_zero : P (⋂ N : ℕ, ⋃ k ≥ N, Bad k) = 0 := by
          refine le_antisymm ?_ bot_le
          refine le_of_tendsto_of_tendsto tendsto_const_nhds
            (show Tendsto (fun N : ℕ => (2 : ENNReal) * (1 / 2 : ENNReal) ^ N) atTop (nhds 0) by
              have h1 : Tendsto (fun N : ℕ => (1 / 2 : ENNReal) ^ N) atTop (nhds 0) :=
                ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofNat_ne_top)) ?_
          filter_upwards with N
          calc P (⋂ M : ℕ, ⋃ k ≥ M, Bad k)
              ≤ P (⋃ k ≥ N, Bad k) := measure_mono (Set.iInter_subset _ N)
            _ = P (⋃ j : ℕ, Bad (N + j)) := by
                congr 1; ext ω; simp only [Set.mem_iUnion, exists_prop]
                exact ⟨fun ⟨k, hk, h⟩ => ⟨k - N, by rwa [Nat.add_sub_of_le hk]⟩,
                  fun ⟨j, h⟩ => ⟨N + j, Nat.le_add_right N j, h⟩⟩
            _ ≤ ∑' j : ℕ, P (Bad (N + j)) := measure_iUnion_le _
            _ ≤ ∑' j : ℕ, (1 / 2 : ENNReal) ^ (N + j) := ENNReal.tsum_le_tsum fun j => hnk_prob (N + j)
            _ = (1 / 2 : ENNReal) ^ N * ∑' j : ℕ, (1 / 2 : ENNReal) ^ j := by
                simp_rw [pow_add]; rw [ENNReal.tsum_mul_left]
            _ = (2 : ENNReal) * (1 / 2 : ENNReal) ^ N := by
                rw [ENNReal.tsum_geometric, mul_comm]
                congr 1
                norm_num
        have hae_ev : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ k ≥ N, |X (nk k) ω - 2 * ℓ| < 1 / ((k : ℝ) + 1) := by
          rw [ae_iff]
          have hsub : {ω | ¬ ∃ N : ℕ, ∀ k ≥ N, |X (nk k) ω - 2 * ℓ| < 1 / ((k : ℝ) + 1)} ⊆
              ⋂ N : ℕ, ⋃ k ≥ N, Bad k := by
            intro ω hω
            simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_lt] at hω
            exact Set.mem_iInter.mpr fun N => let ⟨k, hkN, hk⟩ := hω N; Set.mem_iUnion₂.mpr ⟨k, hkN, hk⟩
          exact le_antisymm ((measure_mono hsub).trans hlim_zero.le) bot_le
        filter_upwards [hae_ev] with ω ⟨N₀, hN₀⟩
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
        filter_upwards [eventually_ge_atTop (max N₀ N₁)] with k hk
        rw [Real.dist_eq]
        have h1 := hN₀ k (le_trans (le_max_left _ _) hk)
        have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right _ _) hk) 1)
        exact h1.trans (h2.trans_lt hN₁)
      have hkm_neg : ∀ᵐ ω ∂P, Tendsto
          (fun n : ℕ => dist (walkNeg ω n • o)
            (ξ_neg ω ⟨(n : ℝ) * ℓ, mul_nonneg (Nat.cast_nonneg n) hℓ.le⟩) / (n : ℝ))
          atTop (nhds 0) := by
        have h := hrev_mp.quasiMeasurePreserving.ae hkm
        filter_upwards [h] with ω hω
        simpa [ξ_neg, walkNeg_eq_walkPos_rev] using hω
      filter_upwards [hX_sub_ae, hkm, hkm_neg] with ω hXlim hpos_tr hneg_tr
      rw [titsAngle_eq_pi_iff]
      apply le_antisymm (titsAngle_sup_le_one _ _)
      have hnk_atTop : Tendsto nk atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => le_trans hk (le_trans (Nat.le_succ k) (hnk_ge k))⟩
      have hratio_lim : Tendsto (fun k : ℕ =>
          (X (nk k) ω -
            dist (walkPos ω (nk k) • o) (ξ_pos ω ⟨(nk k : ℝ) * ℓ, mul_nonneg (Nat.cast_nonneg _) hℓ.le⟩) / (nk k : ℝ) -
            dist (walkNeg ω (nk k) • o) (ξ_neg ω ⟨(nk k : ℝ) * ℓ, mul_nonneg (Nat.cast_nonneg _) hℓ.le⟩) / (nk k : ℝ)) /
            (2 * ℓ)) atTop (nhds 1) := by
        have hsub := (hXlim.sub (hpos_tr.comp hnk_atTop)).sub (hneg_tr.comp hnk_atTop)
        have hdiv := hsub.div_const (2 * ℓ)
        have hval : (2 * ℓ - 0 - 0) / (2 * ℓ) = 1 := by simp [hℓ.ne']
        rwa [hval] at hdiv
      refine le_of_tendsto hratio_lim (Eventually.of_forall fun k => ?_)
      have hnk_pos : (0 : ℝ) < (nk k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos k) (hnk_ge k))
      let t_k : Set.Ioi (0 : ℝ) := ⟨(nk k : ℝ) * ℓ, mul_pos hnk_pos hℓ⟩
      let t_k' : NNReal := ⟨t_k.1, t_k.2.le⟩
      have htri : dist (walkNeg ω (nk k) • o) (walkPos ω (nk k) • o) -
          dist (walkPos ω (nk k) • o) (ξ_pos ω t_k') -
          dist (walkNeg ω (nk k) • o) (ξ_neg ω t_k') ≤
          dist (ξ_pos ω t_k') (ξ_neg ω t_k') := by
        have h1 := dist_triangle4 (walkNeg ω (nk k) • o) (ξ_neg ω t_k') (ξ_pos ω t_k') (walkPos ω (nk k) • o)
        rw [dist_comm (ξ_neg ω t_k') (ξ_pos ω t_k'), dist_comm (ξ_pos ω t_k') (walkPos ω (nk k) • o)] at h1
        linarith
      have hdiv_le : (X (nk k) ω -
          dist (walkPos ω (nk k) • o) (ξ_pos ω t_k') / (nk k : ℝ) -
          dist (walkNeg ω (nk k) • o) (ξ_neg ω t_k') / (nk k : ℝ)) / (2 * ℓ) ≤
          dist (ξ_pos ω t_k') (ξ_neg ω t_k') / (2 * t_k.1) := by
        have hEq : (X (nk k) ω -
            dist (walkPos ω (nk k) • o) (ξ_pos ω t_k') / (nk k : ℝ) -
            dist (walkNeg ω (nk k) • o) (ξ_neg ω t_k') / (nk k : ℝ)) / (2 * ℓ) =
            (dist (walkNeg ω (nk k) • o) (walkPos ω (nk k) • o) -
              dist (walkPos ω (nk k) • o) (ξ_pos ω t_k') -
              dist (walkNeg ω (nk k) • o) (ξ_neg ω t_k')) / (2 * t_k.1) := by
          dsimp [X, t_k]; field_simp [hnk_pos.ne', hℓ.ne']
        rw [hEq]
        exact div_le_div_of_nonneg_right htri (by positivity)
      exact hdiv_le.trans (le_ciSup (titsAngle_ratio_bddAbove (ξ_pos ω) (ξ_neg ω)) t_k)
    rw [← hprod_pm]
    exact ae_map_iff (hξ_meas.prodMk hξneg_meas).aemeasurable
      ((measurable_titsAngle hcat o) (measurableSet_singleton Real.pi)) |>.mpr h_ae_ω
  -- 3. `(R2)` `H`-duality of `hitSupport ν × hitSupport ν`.
  have hduality : ∀ ξ ∈ hitSupport ν, ∀ ζ ∈ hitSupport ν,
      ∃ a : ℕ → H, TendstoRay o (fun n => a n • o) ξ ∧ TendstoRay o (fun n => (a n)⁻¹ • o) ζ := by
    have h_ae_ray : ∀ᵐ ω ∂P, TendstoRay o (fun n => walkPos ω n • o) (ξ_pos ω) := by
      filter_upwards [hkingman, hkm] with ω hk1 hk2
      exact tendstoRay_of_sublinear_tracking hcat hℓ hk1 hk2
    intro ξ hξ ζ hζ
    -- For each `m : ℕ`, construct `a_m ∈ H` landing in the `(m, 1/(m+1))`-cones of `ξ` and `ζ`.
    have hex_step : ∀ m : ℕ, ∃ a : H,
        ((m : ℝ) ≤ dist o (a • o) ∧ dist (rayProj hcat o (a • o) (m : NNReal)) (ξ (m : NNReal)) < 1 / ((m : ℝ) + 1)) ∧
        ((m : ℝ) ≤ dist o (a⁻¹ • o) ∧ dist (rayProj hcat o (a⁻¹ • o) (m : NNReal)) (ζ (m : NNReal)) < 1 / ((m : ℝ) + 1)) := by
      intro m
      let R : NNReal := (m : NNReal)
      let ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let V_ξ : Set (GeodesicRay o) := {η | dist (η R) (ξ R) < ε / 4}
      let V_ζ : Set (GeodesicRay o) := {η | dist (η R) (ζ R) < ε / 4}
      have hVξ_op : IsOpen V_ξ := isOpen_lt ((ray_continuous_eval o R).dist continuous_const) continuous_const
      have hVζ_op : IsOpen V_ζ := isOpen_lt ((ray_continuous_eval o R).dist continuous_const) continuous_const
      have hνξ_pos : 0 < ν V_ξ := pos_iff_ne_zero.mpr (hξ V_ξ hVξ_op (by simp [V_ξ, dist_self]; linarith))
      have hνζ_pos : 0 < ν V_ζ := pos_iff_ne_zero.mpr (hζ V_ζ hVζ_op (by simp [V_ζ, dist_self]; linarith))
      let G : ℕ → Set (ℤ → H) := fun k =>
        ⋂ n ≥ k, {ω | (m : ℝ) ≤ dist o (walkPos ω n • o) ∧
          dist (rayProj hcat o (walkPos ω n • o) R) (ξ_pos ω R) < ε / 4}
      have hG_meas : ∀ k : ℕ, MeasurableSet (G k) := fun k => by
        refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
        have hEq : {ω : ℤ → H | (m : ℝ) ≤ dist o (walkPos ω n • o) ∧
            dist (rayProj hcat o (walkPos ω n • o) R) (ξ_pos ω R) < ε / 4} =
            ⋃ h : H, {ω | walkPos ω n = h} ∩
              {ω | (m : ℝ) ≤ dist o (h • o) ∧ dist (rayProj hcat o (h • o) R) (ξ_pos ω R) < ε / 4} := by
          ext ω; simp
        rw [hEq]
        refine MeasurableSet.iUnion fun h => ?_
        refine (measurable_walkPos n (MeasurableSet.singleton h)).inter ?_
        refine MeasurableSet.inter ?_ ?_
        · exact MeasurableSet.const _
        · have hopen : IsOpen {η : GeodesicRay o | dist (rayProj hcat o (h • o) R) (η R) < ε / 4} :=
            isOpen_lt (continuous_const.dist (ray_continuous_eval o R)) continuous_const
          exact hξ_meas hopen.measurableSet
      have hG_compl_lim : Tendsto (fun k : ℕ => P (G k)ᶜ) atTop (nhds 0) := by
        have hanti : Antitone (fun k => (G k)ᶜ) := fun j k hjk =>
          Set.compl_subset_compl.mpr (Set.biInter_subset_biInter_left fun n hn => le_trans hjk hn)
        have hinter_null : P (⋂ k : ℕ, (G k)ᶜ) = 0 := by
          have hsub : (⋂ k : ℕ, (G k)ᶜ) ⊆ {ω | ¬ TendstoRay o (fun n => walkPos ω n • o) (ξ_pos ω)} := by
            intro ω hω hray
            rw [tendstoRay_iff_rayProj hcat] at hray
            have hev1 := hray.1.eventually (eventually_ge_atTop (m : ℝ))
            have hev2 := Metric.tendsto_nhds.mp (hray.2 R) (ε / 4) (by linarith)
            obtain ⟨k, hk⟩ := eventually_atTop.mp (hev1.and hev2)
            exact Set.mem_iInter.mp hω k (Set.mem_iInter₂.mpr fun n hn => hk n hn)
          have hnull : P {ω | ¬ TendstoRay o (fun n => walkPos ω n • o) (ξ_pos ω)} = 0 := by
            rw [← ae_iff]; exact h_ae_ray
          exact le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
        rw [← hinter_null]
        exact tendsto_measure_iInter_atTop (fun k => (hG_meas k).compl.nullMeasurableSet) hanti
          ⟨0, measure_ne_top P _⟩
      let δ : ENNReal := min (ν V_ξ / 2) (min (ν V_ζ / 2) ((ν V_ξ / 2) * (ν V_ζ / 2) / 4))
      have hδ_pos : 0 < δ := by
        have h1 : 0 < ν V_ξ / 2 := ENNReal.div_pos hνξ_pos.ne' (by norm_num)
        have h2 : 0 < ν V_ζ / 2 := ENNReal.div_pos hνζ_pos.ne' (by norm_num)
        have h3 : 0 < (ν V_ξ / 2) * (ν V_ζ / 2) / 4 :=
          ENNReal.div_pos (ENNReal.mul_pos h1.ne' h2.ne').ne' (by norm_num)
        exact lt_min h1 (lt_min h2 h3)
      obtain ⟨k, hk_small⟩ := (hG_compl_lim.eventually (gt_mem_nhds hδ_pos)).exists
      let S_ξ : Set H := {g | (m : ℝ) ≤ dist o (g • o) ∧ dist (rayProj hcat o (g • o) R) (ξ R) < ε / 2}
      let S_ζ : Set H := {g | (m : ℝ) ≤ dist o (g • o) ∧ dist (rayProj hcat o (g • o) R) (ζ R) < ε / 2}
      let A_ξ : Set (ℤ → H) := {ω | walkPos ω k ∈ S_ξ}
      let A_ζ : Set (ℤ → H) := {ω | walkPos ω k ∈ S_ζ}
      let D : Set (ℤ → H) := {ω | (m : ℝ) ≤ dist o (walkPos ω (2 * k) • o) ∧
        dist (rayProj hcat o (walkPos ω (2 * k) • o) R) (rayProj hcat o (walkPos ω k • o) R) < ε / 2}
      have hAξ_lb : ν V_ξ / 2 ≤ P A_ξ := by
        have hsub : ξ_pos ⁻¹' V_ξ ⊆ A_ξ ∪ (G k)ᶜ := by
          intro ω hω
          by_cases hG : ω ∈ G k
          · left
            have hnk := Set.mem_iInter₂.mp hG k le_rfl
            refine ⟨hnk.1, ?_⟩
            calc dist (rayProj hcat o (walkPos ω k • o) R) (ξ R)
                ≤ dist (rayProj hcat o (walkPos ω k • o) R) (ξ_pos ω R) + dist (ξ_pos ω R) (ξ R) :=
                  dist_triangle _ _ _
              _ < ε / 4 + ε / 4 := add_lt_add hnk.2 hω
              _ = ε / 2 := by ring
          · exact Or.inr hG
        have h1 : ν V_ξ ≤ P A_ξ + P (G k)ᶜ := by
          rw [Measure.map_apply hξ_meas hVξ_op.measurableSet]
          exact (measure_mono hsub).trans (measure_union_le _ _)
        have h2 : P (G k)ᶜ ≤ ν V_ξ / 2 := hk_small.le.trans (min_le_left _ _)
        have h3 : ν V_ξ / 2 + ν V_ξ / 2 = ν V_ξ := ENNReal.add_halves _
        have hne : ν V_ξ / 2 ≠ ⊤ :=
          ne_top_of_le_ne_top (measure_ne_top ν V_ξ) ENNReal.half_le_self
        have h4 : ν V_ξ / 2 + P (G k)ᶜ ≤ P A_ξ + P (G k)ᶜ := by
          calc ν V_ξ / 2 + P (G k)ᶜ ≤ ν V_ξ / 2 + ν V_ξ / 2 := add_le_add le_rfl h2
            _ = ν V_ξ := h3
            _ ≤ P A_ξ + P (G k)ᶜ := h1
        exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top hne h2)).mp h4
      have hAζ_lb : ν V_ζ / 2 ≤ P A_ζ := by
        have hsub : ξ_pos ⁻¹' V_ζ ⊆ A_ζ ∪ (G k)ᶜ := by
          intro ω hω
          by_cases hG : ω ∈ G k
          · left
            have hnk := Set.mem_iInter₂.mp hG k le_rfl
            refine ⟨hnk.1, ?_⟩
            calc dist (rayProj hcat o (walkPos ω k • o) R) (ζ R)
                ≤ dist (rayProj hcat o (walkPos ω k • o) R) (ξ_pos ω R) + dist (ξ_pos ω R) (ζ R) :=
                  dist_triangle _ _ _
              _ < ε / 4 + ε / 4 := add_lt_add hnk.2 hω
              _ = ε / 2 := by ring
          · exact Or.inr hG
        have h1 : ν V_ζ ≤ P A_ζ + P (G k)ᶜ := by
          rw [Measure.map_apply hξ_meas hVζ_op.measurableSet]
          exact (measure_mono hsub).trans (measure_union_le _ _)
        have h2 : P (G k)ᶜ ≤ ν V_ζ / 2 := hk_small.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h3 : ν V_ζ / 2 + ν V_ζ / 2 = ν V_ζ := ENNReal.add_halves _
        have hne : ν V_ζ / 2 ≠ ⊤ :=
          ne_top_of_le_ne_top (measure_ne_top ν V_ζ) ENNReal.half_le_self
        have h4 : ν V_ζ / 2 + P (G k)ᶜ ≤ P A_ζ + P (G k)ᶜ := by
          calc ν V_ζ / 2 + P (G k)ᶜ ≤ ν V_ζ / 2 + ν V_ζ / 2 := add_le_add le_rfl h2
            _ = ν V_ζ := h3
            _ ≤ P A_ζ + P (G k)ᶜ := h1
        exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top hne h2)).mp h4
      have hD_compl : P Dᶜ ≤ P (G k)ᶜ := by
        refine measure_mono (Set.compl_subset_compl.mpr fun ω hG => ?_)
        have hnk := Set.mem_iInter₂.mp hG k le_rfl
        have hn2k := Set.mem_iInter₂.mp hG (2 * k) (by omega)
        refine ⟨hn2k.1, ?_⟩
        calc dist (rayProj hcat o (walkPos ω (2 * k) • o) R) (rayProj hcat o (walkPos ω k • o) R)
            ≤ dist (rayProj hcat o (walkPos ω (2 * k) • o) R) (ξ_pos ω R) +
                dist (ξ_pos ω R) (rayProj hcat o (walkPos ω k • o) R) := dist_triangle _ _ _
          _ = dist (rayProj hcat o (walkPos ω (2 * k) • o) R) (ξ_pos ω R) +
                dist (rayProj hcat o (walkPos ω k • o) R) (ξ_pos ω R) := by rw [dist_comm (ξ_pos ω R)]
          _ < ε / 4 + ε / 4 := add_lt_add hn2k.2 hnk.2
          _ = ε / 2 := by ring
      let B_ζ : Set (ℤ → H) := (finBlockRev (2 * k)) ⁻¹' A_ζ
      let D' : Set (ℤ → H) := (finBlockRev (2 * k)) ⁻¹' D
      have hrev_mp := finBlockRev_measurePreserving μ hsym (2 * k)
      have hD_meas : MeasurableSet D := by
        have hEq : D = (fun ω => (walkPos ω (2 * k), walkPos ω k)) ⁻¹'
            {p : H × H | (m : ℝ) ≤ dist o (p.1 • o) ∧
              dist (rayProj hcat o (p.1 • o) R) (rayProj hcat o (p.2 • o) R) < ε / 2} := rfl
        rw [hEq]
        refine ((measurable_walkPos (2 * k)).prodMk (measurable_walkPos k)) ?_
        exact Set.Countable.measurableSet (Set.to_countable _)
      have hD'_compl : P D'ᶜ ≤ P (G k)ᶜ := by
        change P ((finBlockRev (2 * k)) ⁻¹' Dᶜ) ≤ P (G k)ᶜ
        rw [hrev_mp.measure_preimage hD_meas.compl.nullMeasurableSet]
        exact hD_compl
      -- Independence of `walkPos ω k` (coords `[0, k)`) and `walkPos (finBlockRev (2k) ω) k` (coords `[k, 2k)`).
      have hwalkPos_dep : ∀ (n : ℕ) (ω₁ ω₂ : ℤ → H),
          (∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ω₁ i = ω₂ i) → walkPos ω₁ n = walkPos ω₂ n := by
        intro n
        induction n with
        | zero => intro _ _ _; rfl
        | succ n ih =>
          intro ω₁ ω₂ h
          rw [walkPos_succ, walkPos_succ,
            ih ω₁ ω₂ (fun i h1 h2 => h i h1 (by omega)),
            h (n : ℤ) (Int.natCast_nonneg n) (by omega)]
      have hdisj_k : Disjoint {i : ℤ | 0 ≤ i ∧ i < (k : ℤ)} {i : ℤ | (k : ℤ) ≤ i ∧ i < (2 * k : ℤ)} := by
        rw [Set.disjoint_left]; intro i h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega
      have hind_blocks : P (A_ξ ∩ B_ζ) = P A_ξ * P A_ζ := by
        let f₁ : (ℤ → H) → H := fun ω => walkPos ω k
        let f₂ : (ℤ → H) → H := fun ω => walkPos (finBlockRev (2 * k) ω) k
        have hf₁_meas : Measurable f₁ := measurable_walkPos k
        have hf₂_meas : Measurable f₂ := (measurable_walkPos k).comp hrev_mp.measurable
        have hpm := map_prod_eq_prod_of_disjoint_coords μ
          {i : ℤ | 0 ≤ i ∧ i < (k : ℤ)} {i : ℤ | (k : ℤ) ≤ i ∧ i < (2 * k : ℤ)} hdisj_k
          f₁ f₂ hf₁_meas hf₂_meas
          (fun ω₁ ω₂ h => hwalkPos_dep k ω₁ ω₂ fun i h1 h2 => h i ⟨h1, h2⟩)
          (fun ω₁ ω₂ h => by
            dsimp [f₂]
            rw [walkPos_finBlockRev_eq_inv ω₁ (by omega), walkPos_finBlockRev_eq_inv ω₂ (by omega)]
            congr 1
            have hsub : 2 * k - k = k := by omega
            rw [hsub]
            exact hwalkPos_dep k _ _ fun i h1 h2 => by
              rw [walkShift_iterate, walkShift_iterate]
              exact h (i + (k : ℤ)) ⟨by omega, by omega⟩)
        have h1 : P (A_ξ ∩ B_ζ) = (P.map (fun ω => (f₁ ω, f₂ ω))) (S_ξ ×ˢ S_ζ) := by
          rw [Measure.map_apply (hf₁_meas.prodMk hf₂_meas) (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete)]
          rfl
        have hmap2 : P.map f₂ = P.map f₁ := by
          rw [show f₂ = f₁ ∘ finBlockRev (2 * k) from rfl,
            ← Measure.map_map hf₁_meas hrev_mp.measurable, hrev_mp.map_eq]
        rw [h1, hpm, Measure.prod_prod, hmap2,
          Measure.map_apply hf₁_meas MeasurableSet.of_discrete,
          Measure.map_apply hf₁_meas MeasurableSet.of_discrete]
        rfl
      have hpos_good : 0 < P (A_ξ ∩ B_ζ ∩ D ∩ D') := by
        by_contra h0
        have hzero : P (A_ξ ∩ B_ζ ∩ D ∩ D') = 0 := le_antisymm (not_lt.mp h0) bot_le
        have hsub : A_ξ ∩ B_ζ ⊆ (A_ξ ∩ B_ζ ∩ D ∩ D') ∪ Dᶜ ∪ D'ᶜ := by
          intro ω hω
          by_cases hD : ω ∈ D
          · by_cases hD' : ω ∈ D'
            · exact Or.inl (Or.inl ⟨⟨hω, hD⟩, hD'⟩)
            · exact Or.inr hD'
          · exact Or.inl (Or.inr hD)
        have hle1 : P (A_ξ ∩ B_ζ) ≤ P Dᶜ + P D'ᶜ := by
          calc P (A_ξ ∩ B_ζ) ≤ P ((A_ξ ∩ B_ζ ∩ D ∩ D') ∪ Dᶜ ∪ D'ᶜ) := measure_mono hsub
            _ ≤ P ((A_ξ ∩ B_ζ ∩ D ∩ D') ∪ Dᶜ) + P D'ᶜ := measure_union_le _ _
            _ ≤ P (A_ξ ∩ B_ζ ∩ D ∩ D') + P Dᶜ + P D'ᶜ := add_le_add (measure_union_le _ _) le_rfl
            _ = P Dᶜ + P D'ᶜ := by rw [hzero, zero_add]
        have hprod_lb : (ν V_ξ / 2) * (ν V_ζ / 2) ≤ P (A_ξ ∩ B_ζ) := by
          rw [hind_blocks]; exact mul_le_mul' hAξ_lb hAζ_lb
        have hG_lt : P (G k)ᶜ < (ν V_ξ / 2) * (ν V_ζ / 2) / 4 :=
          hk_small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have h2G_lt : P (G k)ᶜ + P (G k)ᶜ < (ν V_ξ / 2) * (ν V_ζ / 2) := by
          have h1 : P (G k)ᶜ + P (G k)ᶜ <
              (ν V_ξ / 2) * (ν V_ζ / 2) / 4 + (ν V_ξ / 2) * (ν V_ζ / 2) / 4 :=
            ENNReal.add_lt_add hG_lt hG_lt
          have h2 : (ν V_ξ / 2) * (ν V_ζ / 2) / 4 + (ν V_ξ / 2) * (ν V_ζ / 2) / 4 ≤
              (ν V_ξ / 2) * (ν V_ζ / 2) := by
            have hq : (ν V_ξ / 2) * (ν V_ζ / 2) / 4 ≤ (ν V_ξ / 2) * (ν V_ζ / 2) / 2 :=
              ENNReal.div_le_div_left (by norm_num) _
            exact (add_le_add hq hq).trans_eq (ENNReal.add_halves _)
          exact h1.trans_le h2
        have hcontrad : (ν V_ξ / 2) * (ν V_ζ / 2) < (ν V_ξ / 2) * (ν V_ζ / 2) :=
          hprod_lb.trans_lt ((hle1.trans (add_le_add hD_compl hD'_compl)).trans_lt h2G_lt)
        exact lt_irrefl _ hcontrad
      have hne_good : (A_ξ ∩ B_ζ ∩ D ∩ D').Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, measure_empty] at hpos_good
        exact lt_irrefl _ hpos_good
      obtain ⟨ω, ⟨⟨hAξ, hBζ⟩, hD⟩, hD'⟩ := hne_good
      refine ⟨walkPos ω (2 * k), ⟨hD.1, ?_⟩, ?_⟩
      · calc dist (rayProj hcat o (walkPos ω (2 * k) • o) R) (ξ R)
            ≤ dist (rayProj hcat o (walkPos ω (2 * k) • o) R) (rayProj hcat o (walkPos ω k • o) R) +
                dist (rayProj hcat o (walkPos ω k • o) R) (ξ R) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hD.2 hAξ.2
          _ = ε := add_halves ε
      · have hrev_full := walkPos_finBlockRev_full ω (2 * k)
        refine ⟨hrev_full ▸ hD'.1, ?_⟩
        rw [← hrev_full]
        calc dist (rayProj hcat o (walkPos (finBlockRev (2 * k) ω) (2 * k) • o) R) (ζ R)
            ≤ dist (rayProj hcat o (walkPos (finBlockRev (2 * k) ω) (2 * k) • o) R)
                (rayProj hcat o (walkPos (finBlockRev (2 * k) ω) k • o) R) +
                dist (rayProj hcat o (walkPos (finBlockRev (2 * k) ω) k • o) R) (ζ R) :=
              dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hD'.2 hBζ.2
          _ = ε := add_halves ε
    choose a ha_ξ ha_ζ using hex_step
    have hlim_of : ∀ (x : ℕ → Y) (η : GeodesicRay o),
        (∀ m : ℕ, (m : ℝ) ≤ dist o (x m) ∧
          dist (rayProj hcat o (x m) (m : NNReal)) (η (m : NNReal)) < 1 / ((m : ℝ) + 1)) →
        TendstoRay o x η := by
      intro x η hx
      rw [tendstoRay_iff_rayProj hcat]
      refine ⟨tendsto_atTop_atTop.mpr fun B => ⟨Nat.ceil B, fun m hm =>
        (Nat.le_ceil B).trans ((Nat.cast_le.mpr hm).trans (hx m).1)⟩, fun r => ?_⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
      let N := max (max 1 (Nat.ceil (r : ℝ))) N₁
      filter_upwards [eventually_ge_atTop N] with m hm
      have hm1 : 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hr_m : (r : ℝ) ≤ (m : ℝ) :=
        (Nat.le_ceil (r : ℝ)).trans (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm))
      have hm_le_η : (m : ℝ) ≤ dist o (η (m : NNReal)) := by
        rw [ray_dist_zero]; simp
      have hproj_η : rayProj hcat o (η (m : NNReal)) r = η r :=
        rayProj_of_ray_eq hcat η hr_m
      have hproj_ηm : rayProj hcat o (η (m : NNReal)) (m : NNReal) = η (m : NNReal) :=
        rayProj_of_ray_eq hcat η le_rfl
      have hle := rayProj_rayProj_dist_le hcat o (x m) (η (m : NNReal)) (r := r) (R := (m : NNReal))
        (by simpa using hr_m) (by simpa using (hx m).1) (by simpa using hm_le_η) (by simpa using hm_pos)
      rw [hproj_η, hproj_ηm] at hle
      have hfrac : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hr_m
      have hN1_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right _ _) hm) 1)
      calc dist (rayProj hcat o (x m) r) (η r)
          ≤ ((r : ℝ) / (m : ℝ)) * dist (rayProj hcat o (x m) (m : NNReal)) (η (m : NNReal)) := hle
        _ ≤ 1 * dist (rayProj hcat o (x m) (m : NNReal)) (η (m : NNReal)) :=
            mul_le_mul_of_nonneg_right hfrac dist_nonneg
        _ = dist (rayProj hcat o (x m) (m : NNReal)) (η (m : NNReal)) := one_mul _
        _ < 1 / ((m : ℝ) + 1) := (hx m).2
        _ ≤ 1 / ((N₁ : ℝ) + 1) := hN1_le
        _ < ε := hN₁
    exact ⟨a, hlim_of (fun m => a m • o) ξ ha_ξ, hlim_of (fun m => (a m)⁻¹ • o) ζ ha_ζ⟩
  -- 4. `(R3)` Double ergodicity of `(GeodesicRay o × GeodesicRay o, ν × ν)`.
  have hdouble_erg : ∀ E : Set (GeodesicRay o × GeodesicRay o), MeasurableSet E →
      (∀ h : H, ∀ ξ η : GeodesicRay o,
        (ξ, η) ∈ E ↔ (boundaryAct hcat hiso o h ξ, boundaryAct hcat hiso o h η) ∈ E) →
      (ν.prod ν) E = 0 ∨ (ν.prod ν) Eᶜ = 0 := by
    let _ : MeasurableSpace B := mB
    have _ : IsProbabilityMeasure ν_B := hνB_prob
    intro E hE hEinv
    let F : Set (B × B) := (Prod.map π_B π_B) ⁻¹' E
    have hF_meas : MeasurableSet F := (hπ_meas.prodMap hπ_meas) hE
    have hF_inv : ∀ h : H, ∀ b₁ b₂ : B, (b₁, b₂) ∈ F ↔ (actB.smul h b₁, actB.smul h b₂) ∈ F := by
      intro h b₁ b₂
      have h1 : π_B (actB.smul h b₁) = boundaryAct hcat hiso o h (π_B b₁) :=
        (isBoundaryTranslate_iff_boundaryAct hcat hiso h _ _).mp (hπ_equiv h b₁)
      have h2 : π_B (actB.smul h b₂) = boundaryAct hcat hiso o h (π_B b₂) :=
        (isBoundaryTranslate_iff_boundaryAct hcat hiso h _ _).mp (hπ_equiv h b₂)
      simp only [F, Set.mem_preimage, Prod.map_apply, h1, h2]
      exact hEinv h (π_B b₁) (π_B b₂)
    have hprod_map : (ν_B.prod ν_B).map (Prod.map π_B π_B) = ν.prod ν := by
      rw [← Measure.map_prod_map ν_B ν_B hπ_meas hπ_meas, hπ_map]
    rcases hkai_erg F hF_meas hF_inv with h0 | hc0
    · left
      rw [← hprod_map, Measure.map_apply (hπ_meas.prodMap hπ_meas) hE]
      exact h0
    · right
      rw [← hprod_map, Measure.map_apply (hπ_meas.prodMap hπ_meas) hE.compl]
      exact hc0
  -- 5. Constancy Lemma (`lem:constancy`) using pure π-λ theorem (zero martingales!).
  have hconstancy : ∀ M : Set (GeodesicRay o), M ⊆ hitSupport ν → M.Nonempty → IsClosed M →
      (∀ h : H, ∀ ξ ∈ M, boundaryAct hcat hiso o h ξ ∈ M) →
      (∀ M' ⊆ M, M'.Nonempty → IsClosed M' →
        (∀ h : H, ∀ ξ ∈ M', boundaryAct hcat hiso o h ξ ∈ M') → M' = M) →
      ∃ θ_M : ℝ, Real.pi / 2 ≤ θ_M ∧ θ_M ≤ Real.pi ∧
        (∀ p ∈ M, ∀ᵐ ξ ∂ν, titsAngle p ξ = θ_M) ∧
        (∀ᵐ ξ ∂ν, ∀ p ∈ M, Real.pi - θ_M ≤ titsAngle ξ p ∧ titsAngle ξ p ≤ θ_M) ∧
        (∀ ξ ∈ hitSupport ν, ∀ p ∈ M, titsAngle ξ p ≤ θ_M) := by
    intro M hM_sub hM_ne hM_cl hM_inv hM_min
    have hM_comp : IsCompact M := hM_cl.isCompact
    -- For each `c : ℝ`, define `F c p := ν {ξ | titsAngle p ξ ≤ c}`.
    let F : ℝ → GeodesicRay o → ENNReal := fun c p => ν {ξ | titsAngle p ξ ≤ c}
    let f : ℝ → GeodesicRay o → ℝ := fun c p => (F c p).toReal
    -- Step A: For each `c : ℝ`, `f c` is constant on `M`.
    have hf_const : ∀ c : ℝ, ∀ p₁ ∈ M, ∀ p₂ ∈ M, F c p₁ = F c p₂ := by
      intro c
      -- Superlevel sets `{p | t ≤ f c p}` are closed (reverse Fatou via `tendsto_measure_iInter_atTop`).
      have hsup_cl : ∀ t : ℝ, IsClosed {p : GeodesicRay o | t ≤ f c p} := by
        intro t
        refine IsSeqClosed.isClosed fun u p hu hlim => ?_
        let A_seq : ℕ → Set (GeodesicRay o) := fun n => {ξ | titsAngle (u n) ξ ≤ c}
        let B_tail : ℕ → Set (GeodesicRay o) := fun N => ⋃ n ≥ N, A_seq n
        have hB_meas : ∀ N, MeasurableSet (B_tail N) := fun N =>
          MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
            (isClosed_titsAngle_right_le o (u n) c).measurableSet
        have hB_anti : Antitone B_tail := fun N₁ N₂ hN =>
          Set.biUnion_subset_biUnion_left fun n hn => le_trans hN hn
        have hB_inter_sub : (⋂ N : ℕ, B_tail N) ⊆ {ξ | titsAngle p ξ ≤ c} := by
          intro ξ hξ
          have hfreq : ∃ᶠ n in atTop, titsAngle (u n) ξ ≤ c := by
            rw [Filter.frequently_atTop]
            intro N
            rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hξ N) with ⟨n, hn, hle⟩
            exact ⟨n, hn, hle⟩
          obtain ⟨φ, hφ, hφ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
          exact titsAngle_le_of_tendsto (hlim.comp hφ.tendsto_atTop) tendsto_const_nhds hφ_le
        have hlim_B : Tendsto (fun N => ν (B_tail N)) atTop (nhds (ν (⋂ N, B_tail N))) :=
          tendsto_measure_iInter_atTop (fun N => (hB_meas N).nullMeasurableSet) hB_anti
            ⟨0, measure_ne_top ν _⟩
        have hlb : ∀ N, ENNReal.ofReal t ≤ ν (B_tail N) := fun N => by
          have h1 : ENNReal.ofReal t ≤ F c (u N) := by
            dsimp [F]
            rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
            exact ENNReal.ofReal_le_ofReal (hu N)
          exact h1.trans (measure_mono fun ξ hξ => Set.mem_iUnion₂.mpr ⟨N, le_rfl, hξ⟩)
        have hle_inter : ENNReal.ofReal t ≤ ν (⋂ N, B_tail N) :=
          ge_of_tendsto hlim_B (Eventually.of_forall hlb)
        have hle_F : ENNReal.ofReal t ≤ F c p := hle_inter.trans (measure_mono hB_inter_sub)
        have htoReal := ENNReal.toReal_mono (measure_ne_top ν _) hle_F
        by_cases ht0 : 0 ≤ t
        · rwa [ENNReal.toReal_ofReal ht0] at htoReal
        · exact le_trans (le_of_lt (not_le.mp ht0)) ENNReal.toReal_nonneg
      -- Maximum of `f c` on compact nonempty `M` is attained on a nonempty closed subset `M_c`.
      let s : ℝ := sSup (f c '' M)
      have hne_im : (f c '' M).Nonempty := hM_ne.image (f c)
      have hbdd_im : BddAbove (f c '' M) := ⟨1, by
        rintro _ ⟨p, -, rfl⟩
        have h1 : F c p ≤ 1 := by
          calc F c p ≤ ν Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one⟩
      have hle_s : ∀ p ∈ M, f c p ≤ s := fun p hp => le_csSup hbdd_im ⟨p, hp, rfl⟩
      let M_c : Set (GeodesicRay o) := {p ∈ M | s ≤ f c p}
      have hMc_cl : IsClosed M_c := hM_cl.inter (hsup_cl s)
      have hMc_ne : M_c.Nonempty := by
        let K_n : ℕ → Set (GeodesicRay o) := fun n => {p ∈ M | s - 1 / ((n : ℝ) + 1) ≤ f c p}
        have hKn_cl : ∀ n, IsClosed (K_n n) := fun n => hM_cl.inter (hsup_cl _)
        have hKn_comp : ∀ n, IsCompact (K_n n) := fun n => (hKn_cl n).isCompact
        have hKn_anti : Antitone K_n := fun n₁ n₂ h12 p hp => by
          refine ⟨hp.1, le_trans ?_ hp.2⟩
          have h1 : 1 / ((n₂ : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h12 1)
          linarith
        have hKn_ne : ∀ n, (K_n n).Nonempty := fun n => by
          obtain ⟨y, ⟨p, hpM, rfl⟩, hy⟩ :=
            exists_lt_of_lt_csSup hne_im (show s - 1 / ((n : ℝ) + 1) < s by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith)
          exact ⟨p, hpM, hy.le⟩
        obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          K_n (fun n => hKn_anti (Nat.le_succ n)) hKn_ne (hKn_comp 0) hKn_cl
        refine ⟨p, (Set.mem_iInter.mp hp 0).1, ?_⟩
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        have h1 := (Set.mem_iInter.mp hp N).2
        linarith
      -- `μ`-harmonicity of `f c` shows `M_c` is `H`-invariant, hence `M_c = M` by minimality!
      have hharm : ∀ p : GeodesicRay o,
          f c p = ∑' g : H, μ.weight g * f c (boundaryAct hcat hiso o g⁻¹ p) := by
        intro p
        have hstat := hstationary {ξ | titsAngle p ξ ≤ c} (isClosed_titsAngle_right_le o p c).measurableSet
        have hpre : ∀ g : H, (boundaryAct hcat hiso o g)⁻¹' {ξ | titsAngle p ξ ≤ c} =
            {ξ | titsAngle (boundaryAct hcat hiso o g⁻¹ p) ξ ≤ c} := fun g => by
          ext ξ
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          have h1 := titsAngle_boundaryAct hcat hiso o g (boundaryAct hcat hiso o g⁻¹ p) ξ
          rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one] at h1
          rw [h1]
        simp_rw [hpre] at hstat
        change F c p = ∑' g : H, ENNReal.ofReal (μ.weight g) * F c (boundaryAct hcat hiso o g⁻¹ p) at hstat
        have hterm : ∀ g : H, ENNReal.ofReal (μ.weight g) * F c (boundaryAct hcat hiso o g⁻¹ p) =
            ENNReal.ofReal (μ.weight g * f c (boundaryAct hcat hiso o g⁻¹ p)) := fun g => by
          rw [ENNReal.ofReal_mul (μ.nonneg g), ENNReal.ofReal_toReal (measure_ne_top ν _)]
        simp_rw [hterm] at hstat
        have hsum : Summable (fun g : H => μ.weight g * f c (boundaryAct hcat hiso o g⁻¹ p)) := by
          refine Summable.of_nonneg_of_le (fun g => mul_nonneg (μ.nonneg g) ENNReal.toReal_nonneg)
            (fun g => ?_) μ.summable
          have hle1 : f c (boundaryAct hcat hiso o g⁻¹ p) ≤ 1 := by
            have h1 : F c (boundaryAct hcat hiso o g⁻¹ p) ≤ 1 :=
              (measure_mono (Set.subset_univ _)).trans_eq measure_univ
            exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
          exact mul_le_of_le_one_right (μ.nonneg g) hle1
        have hofReal : F c p = ENNReal.ofReal (∑' g : H, μ.weight g * f c (boundaryAct hcat hiso o g⁻¹ p)) := by
          rw [hstat, ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (μ.nonneg g) ENNReal.toReal_nonneg) hsum]
        dsimp [f]
        rw [hofReal, ENNReal.toReal_ofReal (tsum_nonneg fun g => mul_nonneg (μ.nonneg g) ENNReal.toReal_nonneg)]
      have hMc_inv : ∀ h : H, ∀ p ∈ M_c, boundaryAct hcat hiso o h p ∈ M_c := by
        have hsupp_step : ∀ g ∈ μ.supp, ∀ p ∈ M_c, boundaryAct hcat hiso o g⁻¹ p ∈ M_c := by
          intro g hg p hp
          have hfp_eq : f c p = s := le_antisymm (hle_s p hp.1) hp.2
          have hsum_s : Summable (fun h : H => μ.weight h * s) := μ.summable.mul_right s
          have hsum_f : Summable (fun h : H => μ.weight h * f c (boundaryAct hcat hiso o h⁻¹ p)) := by
            refine Summable.of_nonneg_of_le (fun h => mul_nonneg (μ.nonneg h) ENNReal.toReal_nonneg)
              (fun h => ?_) μ.summable
            have h1 : F c (boundaryAct hcat hiso o h⁻¹ p) ≤ 1 :=
              (measure_mono (Set.subset_univ _)).trans_eq measure_univ
            exact mul_le_of_le_one_right (μ.nonneg h)
              ((ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one)
          have hdiff_zero : ∑' h : H, μ.weight h * (s - f c (boundaryAct hcat hiso o h⁻¹ p)) = 0 := by
            have h1 : (fun h : H => μ.weight h * (s - f c (boundaryAct hcat hiso o h⁻¹ p))) =
                (fun h : H => μ.weight h * s - μ.weight h * f c (boundaryAct hcat hiso o h⁻¹ p)) := by
              ext h; ring
            rw [h1, hsum_s.tsum_sub hsum_f, tsum_mul_right, μ.tsum_eq_one, one_mul, ← hharm p, hfp_eq, sub_self]
          have hnn : ∀ h : H, 0 ≤ μ.weight h * (s - f c (boundaryAct hcat hiso o h⁻¹ p)) := fun h =>
            mul_nonneg (μ.nonneg h) (sub_nonneg.mpr (hle_s _ (hM_inv h⁻¹ p hp.1)))
          have hsum_diff : Summable (fun h : H => μ.weight h * (s - f c (boundaryAct hcat hiso o h⁻¹ p))) := by
            have h1 : (fun h : H => μ.weight h * (s - f c (boundaryAct hcat hiso o h⁻¹ p))) =
                (fun h : H => μ.weight h * s - μ.weight h * f c (boundaryAct hcat hiso o h⁻¹ p)) := by
              ext h; ring
            rw [h1]; exact hsum_s.sub hsum_f
          have hterm0 : μ.weight g * (s - f c (boundaryAct hcat hiso o g⁻¹ p)) = 0 :=
            le_antisymm ((hsum_diff.le_tsum g fun h _ => hnn h).trans_eq hdiff_zero) (hnn g)
          have hsub0 : s - f c (boundaryAct hcat hiso o g⁻¹ p) = 0 :=
            (mul_eq_zero.mp hterm0).resolve_left hg.ne'
          exact ⟨hM_inv g⁻¹ p hp.1, by linarith⟩
        let K : Subgroup H :=
          { carrier := {h : H | ∀ p : GeodesicRay o,
              p ∈ M_c ↔ boundaryAct hcat hiso o h p ∈ M_c}
            one_mem' := fun p => by simp [boundaryAct_one]
            mul_mem' := fun {a b} ha hb p => by
              rw [boundaryAct_mul]; exact (hb p).trans (ha (boundaryAct hcat hiso o b p))
            inv_mem' := fun {a} ha p => by
              have := ha (boundaryAct hcat hiso o a⁻¹ p)
              rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one] at this
              exact this.symm }
        have hK_top : K = ⊤ := by
          rw [eq_top_iff, ← hgen, Subgroup.closure_le]
          intro g hg p
          have hginv : g⁻¹ ∈ μ.supp := by change 0 < μ.weight g⁻¹; rw [hsym g]; exact hg
          constructor
          · intro hp
            have h1 := hsupp_step g⁻¹ hginv p hp
            rwa [inv_inv] at h1
          · intro hp
            have h1 := hsupp_step g hg _ hp
            rwa [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h1
        intro h p hp
        have hh : h ∈ K := hK_top.symm ▸ Subgroup.mem_top h
        exact (hh p).mp hp
      have hMc_eq : M_c = M := hM_min M_c (fun _ h => h.1) hMc_ne hMc_cl hMc_inv
      intro p₁ hp₁ p₂ hp₂
      have hf1 : f c p₁ = s := le_antisymm (hle_s p₁ hp₁) (hMc_eq.symm ▸ hp₁).2
      have hf2 : f c p₂ = s := le_antisymm (hle_s p₂ hp₂) (hMc_eq.symm ▸ hp₂).2
      have h1 : F c p₁ = ENNReal.ofReal (f c p₁) := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      have h2 : F c p₂ = ENNReal.ofReal (f c p₂) := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      rw [h1, h2, hf1, hf2]
    -- Step B: Pure π-λ theorem shows `F c p ∈ {0, 1}` for all `p ∈ M` and `c : ℝ`!
    have hF_zero_one : ∀ (c : ℝ) (p : GeodesicRay o), p ∈ M → F c p = 0 ∨ F c p = 1 := by
      intro c p hpM
      let q : ENNReal := F c p
      let E_c : Set (ℤ → H) := {ω | titsAngle p (ξ_pos ω) ≤ c}
      have hEc_meas_top : MeasurableSet E_c :=
        hξ_meas (isClosed_titsAngle_right_le o p c).measurableSet
      have hPEc : P E_c = q :=
        (Measure.map_apply hξ_meas (isClosed_titsAngle_right_le o p c).measurableSet).symm
      -- Define the positive-coordinate σ-algebra `mPos` and the cylinder π-system `𝒞`.
      let mPos : MeasurableSpace (ℤ → H) :=
        ⨆ n : ℕ, MeasurableSpace.comap (fun ω : ℤ → H => ω (n : ℤ)) ⊤
      let _ : MeasurableSpace (ℤ → H) := @MeasurableSpace.pi ℤ (fun _ => H) (fun _ => ⊤)
      have hmPos_le : mPos ≤ (@MeasurableSpace.pi ℤ (fun _ => H) (fun _ => ⊤)) :=
        iSup_le fun n => (measurable_pi_apply (n : ℤ)).comap_le
      let 𝒞 : Set (Set (ℤ → H)) :=
        {A | ∃ (n : ℕ) (S : Set (Fin n → H)), A = (fun ω : ℤ → H => fun (i : Fin n) => ω (i.1 : ℤ)) ⁻¹' S}
      have h𝒞_pi : IsPiSystem 𝒞 := by
        rintro A₁ ⟨n₁, S₁, rfl⟩ A₂ ⟨n₂, S₂, rfl⟩ -
        let n := max n₁ n₂
        let S : Set (Fin n → H) :=
          {v | (fun i : Fin n₁ => v ⟨i.1, lt_of_lt_of_le i.2 (le_max_left _ _)⟩) ∈ S₁ ∧
               (fun i : Fin n₂ => v ⟨i.1, lt_of_lt_of_le i.2 (le_max_right _ _)⟩) ∈ S₂}
        refine ⟨n, S, ?_⟩
        ext ω; simp [S]
      have hmPos_eq : mPos = MeasurableSpace.generateFrom 𝒞 := by
        apply le_antisymm
        · refine iSup_le fun n => ?_
          rintro _ ⟨T, -, rfl⟩
          refine MeasurableSpace.measurableSet_generateFrom ⟨n + 1, {v | v ⟨n, Nat.lt_succ_self n⟩ ∈ T}, ?_⟩
          ext ω; simp
        · refine MeasurableSpace.generateFrom_le ?_
          rintro A ⟨n, S, rfl⟩
          have hfin_meas : @Measurable (ℤ → H) (Fin n → H) mPos MeasurableSpace.pi
              (fun ω (i : Fin n) => ω (i.1 : ℤ)) := by
            let _ : MeasurableSpace (ℤ → H) := mPos
            refine Measurable.of_eval fun i => ?_
            exact Measurable.mono (comap_measurable (fun ω : ℤ → H => ω (i.1 : ℤ)))
              (le_iSup (fun k : ℕ => MeasurableSpace.comap (fun ω : ℤ → H => ω (k : ℤ)) ⊤) i.1) le_rfl
          have hS_meas : @MeasurableSet (Fin n → H) MeasurableSpace.pi S := by
            have hsing : ∀ v : Fin n → H, @MeasurableSet (Fin n → H) MeasurableSpace.pi ({v} : Set (Fin n → H)) := by
              intro v
              have hEq : ({v} : Set (Fin n → H)) = ⋂ i : Fin n, (fun u : Fin n → H => u i) ⁻¹' {v i} := by
                ext u; simp [funext_iff]
              rw [hEq]
              exact MeasurableSet.iInter fun i => (measurable_pi_apply i) MeasurableSet.of_discrete
            have hunion : S = ⋃ v ∈ S, ({v} : Set (Fin n → H)) := by ext u; simp
            rw [hunion]
            exact MeasurableSet.biUnion (Set.to_countable S) fun v _ => hsing v
          exact hfin_meas hS_meas
      -- `E_c` is `mPos`-measurable because `ξ_pos` depends only on `n : ℕ`.
      have hEc_mPos : @MeasurableSet (ℤ → H) mPos E_c := by
        let extPos : (ℕ → H) → (ℤ → H) := fun u k => if hk : 0 ≤ k then u k.toNat else 1
        have hext_meas : Measurable extPos := by
          refine Measurable.of_eval fun k => ?_
          dsimp [extPos]
          split_ifs
          · exact measurable_pi_apply k.toNat
          · exact measurable_const
        have hrest_meas : @Measurable (ℤ → H) (ℕ → H) mPos MeasurableSpace.pi
            (fun ω (n : ℕ) => ω (n : ℤ)) := by
          let _ : MeasurableSpace (ℤ → H) := mPos
          refine Measurable.of_eval fun n => ?_
          exact Measurable.mono (comap_measurable (fun ω : ℤ → H => ω (n : ℤ)))
            (le_iSup (fun k : ℕ => MeasurableSpace.comap (fun ω : ℤ → H => ω (k : ℤ)) ⊤) n) le_rfl
        have hfac : ξ_pos = (ξ_pos ∘ extPos) ∘ (fun ω (n : ℕ) => ω (n : ℤ)) := by
          funext ω
          exact hξ_dep ω (extPos (fun n => ω (n : ℤ))) fun n => by
            simp [extPos]
        have hξ_mPos : @Measurable (ℤ → H) (GeodesicRay o) mPos (borel (GeodesicRay o)) ξ_pos := by
          rw [hfac]
          exact (hξ_meas.comp hext_meas).comp hrest_meas
        exact hξ_mPos (isClosed_titsAngle_right_le o p c).measurableSet
      -- On every cylinder `A ∈ 𝒞`, `P (A ∩ E_c) = P A * q`!
      have hbasic : ∀ A ∈ 𝒞, P (A ∩ E_c) = P A * q := by
        rintro A ⟨n, S, rfl⟩
        have hwalkPos_dep : ∀ (m : ℕ) (ω₁ ω₂ : ℤ → H),
            (∀ i : ℤ, 0 ≤ i → i < (m : ℤ) → ω₁ i = ω₂ i) → walkPos ω₁ m = walkPos ω₂ m := by
          intro m
          induction m with
          | zero => intro _ _ _; rfl
          | succ m ih =>
            intro ω₁ ω₂ h
            rw [walkPos_succ, walkPos_succ,
              ih ω₁ ω₂ (fun i h1 h2 => h i h1 (by omega)),
              h (m : ℤ) (Int.natCast_nonneg m) (by omega)]
        let A_g : H → Set (ℤ → H) := fun g =>
          ((fun ω : ℤ → H => fun (i : Fin n) => ω (i.1 : ℤ)) ⁻¹' S) ∩ {ω | walkPos ω n = g}
        let E_g : H → Set (ℤ → H) := fun g =>
          {ω | titsAngle (boundaryAct hcat hiso o g⁻¹ p) (ξ_pos (walkShift^[n] ω)) ≤ c}
        have hAg_meas : ∀ g : H, MeasurableSet (A_g g) := fun g => by
          have hA_meas : MeasurableSet ((fun ω : ℤ → H => fun (i : Fin n) => ω (i.1 : ℤ)) ⁻¹' S) :=
            hmPos_le _ (hmPos_eq.symm ▸ MeasurableSpace.measurableSet_generateFrom ⟨n, S, rfl⟩)
          exact hA_meas.inter (measurable_walkPos n (MeasurableSet.singleton g))
        have hEg_meas : ∀ g : H, MeasurableSet (E_g g) := fun g =>
          (hξ_meas.comp (walkShift_iterate_measurePreserving μ n).measurable)
            (isClosed_titsAngle_right_le o (boundaryAct hcat hiso o g⁻¹ p) c).measurableSet
        have hcongr : P (((fun ω : ℤ → H => fun (i : Fin n) => ω (i.1 : ℤ)) ⁻¹' S) ∩ E_c) =
            P (⋃ g : H, A_g g ∩ E_g g) := by
          refine measure_congr ?_
          filter_upwards [hshift_iter_act n] with ω hω
          apply propext
          simp only [Set.mem_inter_iff, Set.mem_iUnion, A_g, E_g, E_c, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hS, hang⟩
            refine ⟨walkPos ω n, ⟨hS, rfl⟩, ?_⟩
            rw [hω] at hang
            have h1 := titsAngle_boundaryAct hcat hiso o (walkPos ω n)⁻¹ p
              (boundaryAct hcat hiso o (walkPos ω n) (ξ_pos (walkShift^[n] ω)))
            rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one] at h1
            rwa [h1]
          · rintro ⟨g, ⟨hS, rfl⟩, hang⟩
            refine ⟨hS, ?_⟩
            rw [hω]
            have h1 := titsAngle_boundaryAct hcat hiso o (walkPos ω n)
              (boundaryAct hcat hiso o (walkPos ω n)⁻¹ p) (ξ_pos (walkShift^[n] ω))
            rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one] at h1
            rwa [h1]
        have hdisj_g : Pairwise (Disjoint on fun g : H => A_g g ∩ E_g g) := by
          intro g₁ g₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h1 h2
          exact hne (h1.1.2.symm.trans h2.1.2)
        have hdisj_Ag : Pairwise (Disjoint on A_g) := by
          intro g₁ g₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h1 h2
          exact hne (h1.2.symm.trans h2.2)
        have hpart_A : ((fun ω : ℤ → H => fun (i : Fin n) => ω (i.1 : ℤ)) ⁻¹' S) = ⋃ g : H, A_g g := by
          ext ω; simp [A_g]
        have hind_g : ∀ g : H, P (A_g g ∩ E_g g) = P (A_g g) * q := by
          classical
          intro g
          have hdisj_coord : Disjoint {k : ℤ | 0 ≤ k ∧ k < (n : ℤ)} {k : ℤ | (n : ℤ) ≤ k} := by
            rw [Set.disjoint_left]; intro k h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega
          let indA : (ℤ → H) → Bool := fun ω => decide (ω ∈ A_g g)
          let indE : (ℤ → H) → Bool := fun ω => decide (ω ∈ E_g g)
          have hindA_meas : Measurable indA := by
            intro s _
            have hEq : indA ⁻¹' s = (if true ∈ s then A_g g else ∅) ∪ (if false ∈ s then (A_g g)ᶜ else ∅) := by
              ext ω; simp only [Set.mem_preimage, Set.mem_union, indA]; by_cases h : ω ∈ A_g g <;> simp [h]
            rw [hEq]
            refine MeasurableSet.union ?_ ?_ <;> split_ifs
            · exact hAg_meas g
            · exact MeasurableSet.empty
            · exact (hAg_meas g).compl
            · exact MeasurableSet.empty
          have hindE_meas : Measurable indE := by
            intro s _
            have hEq : indE ⁻¹' s = (if true ∈ s then E_g g else ∅) ∪ (if false ∈ s then (E_g g)ᶜ else ∅) := by
              ext ω; simp only [Set.mem_preimage, Set.mem_union, indE]; by_cases h : ω ∈ E_g g <;> simp [h]
            rw [hEq]
            refine MeasurableSet.union ?_ ?_ <;> split_ifs
            · exact hEg_meas g
            · exact MeasurableSet.empty
            · exact (hEg_meas g).compl
            · exact MeasurableSet.empty
          have hpm := map_prod_eq_prod_of_disjoint_coords μ
            {k : ℤ | 0 ≤ k ∧ k < (n : ℤ)} {k : ℤ | (n : ℤ) ≤ k} hdisj_coord
            indA indE hindA_meas hindE_meas
            (fun ω₁ ω₂ h => by
              have hfun : (fun i : Fin n => ω₁ (i.1 : ℤ)) = (fun i : Fin n => ω₂ (i.1 : ℤ)) := by
                ext i; exact h (i.1 : ℤ) ⟨Int.natCast_nonneg i.1, by exact_mod_cast i.2⟩
              have hwp : walkPos ω₁ n = walkPos ω₂ n :=
                hwalkPos_dep n ω₁ ω₂ fun i h1 h2 => h i ⟨h1, h2⟩
              simp [indA, A_g, hfun, hwp])
            (fun ω₁ ω₂ h => by
              have hξeq : ξ_pos (walkShift^[n] ω₁) = ξ_pos (walkShift^[n] ω₂) :=
                hξ_dep _ _ fun k => by
                  rw [walkShift_iterate, walkShift_iterate]
                  exact h ((k : ℤ) + (n : ℤ)) (by simp only [Set.mem_ofPred_eq]; omega)
              simp [indE, E_g, hξeq])
          have h1 : P (A_g g ∩ E_g g) =
              (P.map (fun ω => (indA ω, indE ω))) ({true} ×ˢ {true}) := by
            rw [Measure.map_apply (hindA_meas.prodMk hindE_meas)
              (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete)]
            congr 1; ext ω; simp [indA, indE]
          have hP_Eg : P (E_g g) = q := by
            have hmp := walkShift_iterate_measurePreserving μ n
            have hmeas_sh : Measurable (fun ω : ℤ → H => ξ_pos (walkShift^[n] ω)) :=
              hξ_meas.comp hmp.measurable
            have hmap : P.map (fun ω => ξ_pos (walkShift^[n] ω)) = ν := by
              rw [show (fun ω => ξ_pos (walkShift^[n] ω)) = ξ_pos ∘ walkShift^[n] from rfl,
                ← Measure.map_map hξ_meas hmp.measurable, hmp.map_eq]
            have hPE : P (E_g g) = F c (boundaryAct hcat hiso o g⁻¹ p) := by
              dsimp [F, E_g]
              rw [← hmap, Measure.map_apply hmeas_sh
                (isClosed_titsAngle_right_le o (boundaryAct hcat hiso o g⁻¹ p) c).measurableSet]
              rfl
            rw [hPE]
            exact hf_const c (boundaryAct hcat hiso o g⁻¹ p) (hM_inv g⁻¹ p hpM) p hpM
          rw [h1, hpm, Measure.prod_prod,
            Measure.map_apply hindA_meas MeasurableSet.of_discrete,
            Measure.map_apply hindE_meas MeasurableSet.of_discrete]
          have hpreA : indA ⁻¹' {true} = A_g g := by ext ω; simp [indA]
          have hpreE : indE ⁻¹' {true} = E_g g := by ext ω; simp [indE]
          rw [hpreA, hpreE, hP_Eg]
        rw [hcongr, measure_iUnion hdisj_g (fun g => (hAg_meas g).inter (hEg_meas g))]
        simp_rw [hind_g]
        rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj_Ag hAg_meas, ← hpart_A]
      -- Apply the π-λ theorem (`MeasurableSpace.induction_on_inter`) on `mPos`!
      have h_all : ∀ A : Set (ℤ → H), @MeasurableSet (ℤ → H) mPos A → P (A ∩ E_c) = P A * q := by
        intro A hA
        refine MeasurableSpace.induction_on_inter (m := mPos)
          (C := fun A _ => P (A ∩ E_c) = P A * q) hmPos_eq h𝒞_pi ?_ ?_ ?_ ?_ A hA
        · simp
        · exact hbasic
        · intro B hB hPB
          have hB_top : MeasurableSet B := hmPos_le B hB
          have hsum_AB : P (B ∩ E_c) + P (Bᶜ ∩ E_c) = q := by
            rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right)
              (hB_top.compl.inter hEc_meas_top), ← Set.union_inter_distrib_right,
              Set.union_compl_self, Set.univ_inter, hPEc]
          have hsum_P : P B + P Bᶜ = 1 := by
            rw [← measure_union disjoint_compl_right hB_top.compl, Set.union_compl_self, measure_univ]
          have htot : P B * q + P Bᶜ * q = q := by
            rw [← add_mul, hsum_P, one_mul]
          have hfin : P B * q ≠ ⊤ :=
            ENNReal.mul_ne_top (measure_ne_top P B) (measure_ne_top ν _)
          rw [hPB] at hsum_AB
          exact (ENNReal.add_right_inj hfin).mp (hsum_AB.trans htot.symm)
        · intro f hf_disj hf_meas hf_eq
          have hdisj_inter : Pairwise (Disjoint on fun i : ℕ => f i ∩ E_c) := fun i j hij =>
            (hf_disj hij).mono Set.inter_subset_left Set.inter_subset_left
          rw [Set.iUnion_inter,
            measure_iUnion hdisj_inter (fun i => (hmPos_le _ (hf_meas i)).inter hEc_meas_top),
            measure_iUnion hf_disj (fun i => hmPos_le _ (hf_meas i)), ← ENNReal.tsum_mul_right]
          exact tsum_congr hf_eq
      -- Evaluate at `A = E_c`!
      have hqq : q = q * q := by
        have h1 := h_all E_c hEc_mPos
        rw [Set.inter_self, hPEc] at h1
        exact h1
      have hq_le1 : q ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hq_ne_top : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq_le1
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        have hmul : q * 1 = q * q := by simpa using hqq
        exact ((ENNReal.mul_right_inj hq0 hq_ne_top).mp hmul).symm
    -- Step C: Define `θ_M` and establish all properties.
    obtain ⟨p₀, hp₀M⟩ := hM_ne
    let S_one : Set ℝ := {c : ℝ | 0 ≤ c ∧ c ≤ Real.pi ∧ F c p₀ = 1}
    have hpi_mem : Real.pi ∈ S_one := by
      refine ⟨Real.pi_pos.le, le_rfl, ?_⟩
      have hEq : {ξ : GeodesicRay o | titsAngle p₀ ξ ≤ Real.pi} = Set.univ := by
        ext ξ; simp [titsAngle_le_pi]
      simp [F, hEq]
    let θ_M : ℝ := sInf S_one
    have hθ_nonneg : 0 ≤ θ_M := Real.sInf_nonneg fun c hc => hc.1
    have hθ_hi : θ_M ≤ Real.pi := csInf_le ⟨0, fun c hc => hc.1⟩ hpi_mem
    have hF_one_gt : ∀ c : ℝ, θ_M < c → F c p₀ = 1 := by
      intro c hc
      obtain ⟨c', hc'S, hc'lt⟩ := exists_lt_of_csInf_lt ⟨Real.pi, hpi_mem⟩ hc
      have hle1 : F c p₀ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hge1 : 1 ≤ F c p₀ := by
        rw [← hc'S.2.2]
        exact measure_mono fun ξ hξ => hξ.trans hc'lt.le
      exact le_antisymm hle1 hge1
    have hF_zero_lt : ∀ c : ℝ, c < θ_M → F c p₀ = 0 := by
      intro c hc
      by_cases hc0 : c < 0
      · have hEq : {ξ : GeodesicRay o | titsAngle p₀ ξ ≤ c} = ∅ := by
          ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact hc0.trans_le (titsAngle_nonneg _ _)
        simp [F, hEq]
      · push Not at hc0
        rcases hF_zero_one c p₀ hp₀M with h0 | h1
        · exact h0
        · exfalso
          have hmem : c ∈ S_one := ⟨hc0, hc.le.trans hθ_hi, h1⟩
          exact not_le.mpr hc (csInf_le ⟨0, fun x hx => hx.1⟩ hmem)
    have hpart1 : ∀ p ∈ M, ∀ᵐ ξ ∂ν, titsAngle p ξ = θ_M := by
      intro p hpM
      have hle_ae : ∀ᵐ ξ ∂ν, titsAngle p ξ ≤ θ_M := by
        have hstep : ∀ k : ℕ, ∀ᵐ ξ ∂ν, titsAngle p ξ ≤ θ_M + 1 / ((k : ℝ) + 1) := by
          intro k
          rw [ae_iff]
          have hEq : {ξ | ¬ titsAngle p ξ ≤ θ_M + 1 / ((k : ℝ) + 1)} =
              {ξ | titsAngle p ξ ≤ θ_M + 1 / ((k : ℝ) + 1)}ᶜ := rfl
          rw [hEq, prob_compl_eq_zero_iff (isClosed_titsAngle_right_le o p _).measurableSet]
          change F (θ_M + 1 / ((k : ℝ) + 1)) p = 1
          rw [hf_const _ p hpM p₀ hp₀M]
          exact hF_one_gt _ (by
            have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            linarith)
        have hall := ae_all_iff.mpr hstep
        filter_upwards [hall] with ξ hξ
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        exact (hξ k).trans (by linarith)
      have hge_ae : ∀ᵐ ξ ∂ν, θ_M ≤ titsAngle p ξ := by
        have hstep : ∀ k : ℕ, ∀ᵐ ξ ∂ν, θ_M - 1 / ((k : ℝ) + 1) < titsAngle p ξ := by
          intro k
          rw [ae_iff]
          have hEq : {ξ | ¬ θ_M - 1 / ((k : ℝ) + 1) < titsAngle p ξ} =
              {ξ | titsAngle p ξ ≤ θ_M - 1 / ((k : ℝ) + 1)} := by
            ext ξ; simp [not_lt]
          rw [hEq]
          change F (θ_M - 1 / ((k : ℝ) + 1)) p = 0
          rw [hf_const _ p hpM p₀ hp₀M]
          exact hF_zero_lt _ (by
            have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            linarith)
        have hall := ae_all_iff.mpr hstep
        filter_upwards [hall] with ξ hξ
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        have h1 := hξ k
        linarith
      filter_upwards [hle_ae, hge_ae] with ξ h1 h2
      exact le_antisymm h1 h2
    -- `θ_M ≥ π / 2` from a generic antipodal pair.
    have hθ_lo : Real.pi / 2 ≤ θ_M := by
      have hfst : ∀ᵐ p ∂(ν.prod ν), titsAngle p₀ p.1 = θ_M :=
        Measure.quasiMeasurePreserving_fst.ae (hpart1 p₀ hp₀M)
      have hsnd : ∀ᵐ p ∂(ν.prod ν), titsAngle p₀ p.2 = θ_M :=
        Measure.quasiMeasurePreserving_snd.ae (hpart1 p₀ hp₀M)
      obtain ⟨⟨ξ, ζ⟩, hpi, h1, h2⟩ := (hantipodal.and (hfst.and hsnd)).exists
      have htri := pi_le_titsAngle_add_of_eq_pi hcat hpi (p := p₀)
      rw [titsAngle_symm ξ p₀, h1, h2] at htri
      linarith
    -- Upper bound `∀ᵐ ξ ∂ν, ∀ p ∈ M, titsAngle ξ p ≤ θ_M` via countable dense subset of `M`.
    have hupper_ae : ∀ᵐ ξ ∂ν, ∀ p ∈ M, titsAngle ξ p ≤ θ_M := by
      have _ : SecondCountableTopology M := inferInstance
      have _ : TopologicalSpace.SeparableSpace M := inferInstance
      obtain ⟨D_sub, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense M
      let D : Set (GeodesicRay o) := Subtype.val '' D_sub
      have hD_cnt' : D.Countable := hD_cnt.image Subtype.val
      have hD_sub : D ⊆ M := by rintro _ ⟨⟨p, hp⟩, -, rfl⟩; exact hp
      have hM_clD : M ⊆ closure D := by
        intro p hp
        have h1 : (⟨p, hp⟩ : M) ∈ closure D_sub := by rw [hD_dense.closure_eq]; trivial
        exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨p, hp⟩, h1, rfl⟩
      have hae_D : ∀ᵐ ξ ∂ν, ∀ d ∈ D, titsAngle d ξ = θ_M :=
        (ae_ball_iff hD_cnt').mpr fun d hd => hpart1 d (hD_sub hd)
      filter_upwards [hae_D] with ξ hξ
      have hsub : D ⊆ {p : GeodesicRay o | titsAngle ξ p ≤ θ_M} := fun d hd => by
        change titsAngle ξ d ≤ θ_M
        rw [titsAngle_symm, hξ d hd]
      have hcl : closure D ⊆ {p : GeodesicRay o | titsAngle ξ p ≤ θ_M} :=
        closure_minimal hsub (isClosed_titsAngle_right_le o ξ θ_M)
      exact fun p hp => hcl (hM_clD hp)
    -- Part (2): lower and upper bounds for `ν`-a.e. `ξ`.
    have hpart2 : ∀ᵐ ξ ∂ν, ∀ p ∈ M, Real.pi - θ_M ≤ titsAngle ξ p ∧ titsAngle ξ p ≤ θ_M := by
      have hsnd_up : ∀ᵐ p ∂(ν.prod ν), ∀ q ∈ M, titsAngle p.2 q ≤ θ_M :=
        Measure.quasiMeasurePreserving_snd.ae hupper_ae
      have hprod_good : ∀ᵐ ξ ∂ν, ∀ᵐ ζ ∂ν, titsAngle ξ ζ = Real.pi ∧ ∀ q ∈ M, titsAngle ζ q ≤ θ_M :=
        Measure.ae_ae_of_ae_prod (hantipodal.and hsnd_up)
      filter_upwards [hupper_ae, hprod_good] with ξ hξ_up hξ_ex
      obtain ⟨ζ, hpi, hζ_up⟩ := hξ_ex.exists
      intro p hp
      refine ⟨?_, hξ_up p hp⟩
      have htri := pi_le_titsAngle_add_of_eq_pi hcat hpi (p := p)
      rw [titsAngle_symm p ζ] at htri
      linarith [hζ_up p hp]
    -- Part (3): `∀ ξ ∈ hitSupport ν, ∀ p ∈ M, titsAngle ξ p ≤ θ_M`.
    have hpart3 : ∀ ξ ∈ hitSupport ν, ∀ p ∈ M, titsAngle ξ p ≤ θ_M := by
      let G_up : Set (GeodesicRay o) := ⋂ p ∈ M, {ξ | titsAngle ξ p ≤ θ_M}
      have hG_cl : IsClosed G_up := isClosed_biInter fun p _ => by
        have hEq : {ξ : GeodesicRay o | titsAngle ξ p ≤ θ_M} = {ξ | titsAngle p ξ ≤ θ_M} := by
          ext ξ; simp only [Set.mem_ofPred_eq]; rw [titsAngle_symm]
        rw [hEq]; exact isClosed_titsAngle_right_le o p θ_M
      have hG_compl0 : ν G_upᶜ = 0 := by
        change ν {ξ | ¬ ξ ∈ G_up} = 0
        rw [← ae_iff]
        filter_upwards [hupper_ae] with ξ hξ
        exact Set.mem_iInter₂.mpr hξ
      intro ξ hξ p hp
      by_contra hnot
      have hmem_c : ξ ∈ G_upᶜ := fun hG => hnot (Set.mem_iInter₂.mp hG p hp)
      exact hξ G_upᶜ hG_cl.isOpen_compl hmem_c hG_compl0
    exact ⟨θ_M, hθ_lo, hθ_hi, hpart1, hpart2, hpart3⟩
  exact
    { ν := ν
      prob := hν_prob
      hitSupport_invariant := hS_inv
      antipodal_ae := hantipodal
      h_duality_of_support := hduality
      double_ergodic_hitting := hdouble_erg
      lemma_constancy := hconstancy }

end RandomWalkSection31

/-! ### Section 5: Zero Drift on Euclidean Spaces (`lem:zero_drift_eucl`) -/

section ZeroDriftEuclidean

/-- `EuclideanSpace ℝ (Fin m)` is a CAT(0) metric space for every `m : ℕ`. -/
lemma isCAT0_euclidean (m : ℕ) : IsCAT0 (EuclideanSpace ℝ (Fin m)) := by
  have hseg_eq : ∀ {x y : EuclideanSpace ℝ (Fin m)} {γ : ℝ → EuclideanSpace ℝ (Fin m)},
      IsGeodesicSegment x y γ → ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = x + t • (y - x) := by
    intro x y γ hγ t ht
    let u : EuclideanSpace ℝ (Fin m) := γ t - x
    let v : EuclideanSpace ℝ (Fin m) := y - γ t
    have huv : u + v = y - x := by simp [u, v]
    have hu_norm : ‖u‖ = t * ‖y - x‖ := by
      have h := seg_dist_left hγ ht
      rw [dist_comm, dist_eq_norm, dist_comm x y, dist_eq_norm] at h
      exact h
    have hv_norm : ‖v‖ = (1 - t) * ‖y - x‖ := by
      have h := seg_dist_right hγ ht
      rw [dist_comm (γ t) y, dist_eq_norm, dist_comm x y, dist_eq_norm] at h
      exact h
    have hinner_uv : inner ℝ u v = ‖u‖ * ‖v‖ := by
      have h1 : ‖y - x‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
        rw [← huv, norm_add_sq_real]
      have h2 : ‖u‖ ^ 2 + 2 * (‖u‖ * ‖v‖) + ‖v‖ ^ 2 = ‖y - x‖ ^ 2 := by
        rw [hu_norm, hv_norm]; ring
      linarith
    have hinner_u : inner ℝ u (y - x) = t * ‖y - x‖ ^ 2 := by
      nth_rw 1 [← huv]
      rw [inner_add_right, real_inner_self_eq_norm_sq, hinner_uv, hu_norm, hv_norm]
      ring
    have hdiff_sq : ‖u - t • (y - x)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.1, inner_smul_right,
        hinner_u, hu_norm]
      ring
    have hdiff0 : u - t • (y - x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
    have hu_eq : u = t • (y - x) := sub_eq_zero.mp hdiff0
    have : γ t = x + u := by simp [u]
    rw [this, hu_eq]
  refine ⟨fun x y => ⟨fun t => x + t • (y - x), ?_⟩, fun x y z γ η hγ hη t ht u hu => ?_⟩
  · refine ⟨by simp, by simp, fun s _ t _ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (x + s • (y - x)) - (x + t • (y - x)) = (s - t) • (y - x) := by
      rw [sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  · rw [hseg_eq hγ t ht, hseg_eq hη u hu]
    simp only [dist_eq_norm]
    have hsub : (x + t • (y - x)) - (x + u • (z - x)) = t • (y - x) - u • (z - x) := by abel
    rw [hsub, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg hu.1, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hyz : ‖y - z‖ ^ 2 = ‖y - x‖ ^ 2 - 2 * inner ℝ (y - x) (z - x) + ‖z - x‖ ^ 2 := by
      have : y - z = (y - x) - (z - x) := by abel
      rw [this, norm_sub_sq_real]
    have hxy : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    have hxz : ‖x - z‖ = ‖z - x‖ := norm_sub_rev x z
    rw [hxy, hxz, hyz]
    exact le_of_eq (by ring)

lemma eucl_ray_eval {m : ℕ} (ξ : GeodesicRay (0 : EuclideanSpace ℝ (Fin m))) (t : NNReal) :
    ξ t = (t : ℝ) • ξ 1 := by
  let R : NNReal := max 1 t
  have hseg : IsGeodesicSegment (0 : EuclideanSpace ℝ (Fin m)) (ξ R)
      (fun s => ξ (Real.toNNReal (s * (R : ℝ)))) := seg_of_ray ξ R
  have hlin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ξ (Real.toNNReal (s * (R : ℝ))) = s • ξ R := by
    intro s hs
    have hcat := isCAT0_euclidean m
    have hseg2 : IsGeodesicSegment (0 : EuclideanSpace ℝ (Fin m)) (ξ R) (fun r => r • ξ R) := by
      refine ⟨by simp, by simp, fun a _ b _ => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, zero_sub, norm_neg, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact seg_unique hcat hseg hseg2 hs
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left (1 : NNReal) t)
  have h1 : ξ 1 = ((1 : ℝ) / (R : ℝ)) • ξ R := by
    have := hlin (1 / (R : ℝ)) ⟨div_nonneg zero_le_one hR_pos.le,
      (div_le_one hR_pos).mpr (le_max_left (1 : NNReal) t)⟩
    have harg : Real.toNNReal (1 / (R : ℝ) * (R : ℝ)) = 1 := by
      rw [one_div_mul_cancel hR_pos.ne', Real.toNNReal_one]
    rwa [harg] at this
  have ht : ξ t = ((t : ℝ) / (R : ℝ)) • ξ R := by
    have := hlin ((t : ℝ) / (R : ℝ)) ⟨div_nonneg t.coe_nonneg hR_pos.le,
      (div_le_one hR_pos).mpr (le_max_right (1 : NNReal) t)⟩
    have harg : Real.toNNReal ((t : ℝ) / (R : ℝ) * (R : ℝ)) = t := by
      rw [div_mul_cancel₀ _ hR_pos.ne', Real.toNNReal_coe]
    rwa [harg] at this
  rw [ht, h1, smul_smul, mul_one_div]

lemma eucl_titsAngle_eq_pi_iff {m : ℕ}
    (ξ η : GeodesicRay (0 : EuclideanSpace ℝ (Fin m))) :
    titsAngle ξ η = Real.pi → η 1 = -(ξ 1) := by
  intro hpi
  rw [titsAngle_eq_pi_iff] at hpi
  have hconst : ∀ t : Set.Ioi (0 : ℝ),
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) = ‖ξ 1 - η 1‖ / 2 := fun t => by
    have htpos : 0 < t.1 := t.2
    have h1 : dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) = t.1 * ‖ξ 1 - η 1‖ := by
      rw [eucl_ray_eval ξ ⟨t.1, htpos.le⟩, eucl_ray_eval η ⟨t.1, htpos.le⟩, dist_eq_norm,
        ← smul_sub, norm_smul]
      change ‖t.1‖ * ‖ξ 1 - η 1‖ = t.1 * ‖ξ 1 - η 1‖
      rw [Real.norm_of_nonneg htpos.le]
    rw [h1]
    field_simp [htpos.ne']
  simp_rw [hconst] at hpi
  rw [ciSup_const] at hpi
  have hnorm_sub : ‖ξ 1 - η 1‖ = 2 := by linarith
  have hξ1 : ‖ξ 1‖ = 1 := by
    have h := ray_dist_zero ξ 1
    rw [dist_eq_norm, zero_sub, norm_neg] at h
    simpa using h
  have hη1 : ‖η 1‖ = 1 := by
    have h := ray_dist_zero η 1
    rw [dist_eq_norm, zero_sub, norm_neg] at h
    simpa using h
  have hpar : ‖ξ 1 + η 1‖ ^ 2 + ‖ξ 1 - η 1‖ ^ 2 = 2 * ‖ξ 1‖ ^ 2 + 2 * ‖η 1‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hsum_sq : ‖ξ 1 + η 1‖ ^ 2 = 0 := by
    rw [hnorm_sub, hξ1, hη1] at hpar; linarith
  have hsum0 : ξ 1 + η 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq)
  exact eq_neg_of_add_eq_zero_right hsum0

/-- **Lemma `lem:zero_drift_eucl`**: Every symmetric generating finite-first-moment random walk
acting by isometries on Euclidean space `ℝ^m` has zero linear drift. -/
theorem lemma_zero_drift_eucl
    (hrw : RandomWalkPublishedInputs)
    (m : ℕ) (H : Type) [Group H] [Countable H]
    [MulAction H (EuclideanSpace ℝ (Fin m))]
    (hiso : ∀ h : H, Isometry (fun x : EuclideanSpace ℝ (Fin m) => h • x))
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment (0 : EuclideanSpace ℝ (Fin m))) :
    ¬ HasPositiveLinearDrift μ (0 : EuclideanSpace ℝ (Fin m)) := by
  rintro ⟨ℓ, hℓ, hdrift⟩
  let _ : MeasurableSpace (GeodesicRay (0 : EuclideanSpace ℝ (Fin m))) :=
    borel (GeodesicRay (0 : EuclideanSpace ℝ (Fin m)))
  have rw := randomWalkHittingData hrw (isCAT0_euclidean m) hiso
    (0 : EuclideanSpace ℝ (Fin m)) μ ℓ hsym hgen hmom hℓ hdrift
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  have hneg_ae : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.2 1 = -(p.1 1) := by
    filter_upwards [rw.antipodal_ae] with p hp
    exact eucl_titsAngle_eq_pi_iff p.1 p.2 hp
  have hae_ae : ∀ᵐ ξ ∂rw.ν, ∀ᵐ η ∂rw.ν, η 1 = -(ξ 1) :=
    Measure.ae_ae_of_ae_prod hneg_ae
  obtain ⟨ξ₀, hξ₀⟩ := hae_ae.exists
  have hfst : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.1 1 = -(ξ₀ 1) :=
    Measure.quasiMeasurePreserving_fst.ae hξ₀
  have hsnd : ∀ᵐ p ∂(rw.ν.prod rw.ν), p.2 1 = -(ξ₀ 1) :=
    Measure.quasiMeasurePreserving_snd.ae hξ₀
  obtain ⟨⟨η₁, η₂⟩, h1, h2, h12⟩ := (hfst.and (hsnd.and hneg_ae)).exists
  have hzero : ξ₀ 1 = 0 := by
    have heq : -(ξ₀ 1) = ξ₀ 1 := by
      calc -(ξ₀ 1) = η₂ 1 := h2.symm
        _ = -(η₁ 1) := h12
        _ = -(-(ξ₀ 1)) := by rw [h1]
        _ = ξ₀ 1 := neg_neg _
    have h2v : (2 : ℝ) • ξ₀ 1 = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp heq.symm
    exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
  have hnorm1 : ‖ξ₀ 1‖ = 1 := by
    have h := ray_dist_zero ξ₀ 1
    rw [dist_eq_norm, zero_sub, norm_neg] at h
    simpa using h
  rw [hzero, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

end ZeroDriftEuclidean

end SubgroupsCAT0Tits
