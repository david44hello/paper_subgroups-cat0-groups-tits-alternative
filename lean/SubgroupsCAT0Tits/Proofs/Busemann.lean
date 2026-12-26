-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Proofs.CAT0Basics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Busemann Functions and Midpoint Extraction in Arbitrary-Rank CAT(0) Spaces

Proves all Busemann-function foundations and Steps 3–4 of Proposition 2.3 (`prop:graph_arcs` /
`[STA26, Prop. 2.9]` + `[CM15, Lem. 2.8]`) directly from `IsCAT0 Y` and `ProperSpace Y` in
arbitrary flat rank, with zero external axioms:
- `busemannRay` (normalized Busemann function at basepoint `o`), monotonicity, `1`-Lipschitzness,
  convexity along geodesics, and the uniform CAT(0) error bound
  `0 ≤ d(x, ξ(t)) - t - b_ξ(x) ≤ d(o, x)² / (2t)`;
- `exists_ray_from_asymptotic`: construction of an asymptotic geodesic ray `ρ` from any `x : Y`
  to any `q : GeodesicRay o` with `d(ρ(t), q(t)) ≤ d(x, o)`;
- `busemann_slope_le`: asymptotic slope bound `b_u(ρ(s)) ≤ b_u(x) - s cos ∠_T(u, q)`;
- `titsAngle_le_pi_div_two_of_busemann_nonpos`: `b_q(w(s)) ≤ 0` for all `s` implies `∠_T(w, q) ≤ π/2`;
- `exists_nearest_point_in_closed` & `nearest_proj_busemann_nonpos`;
- `isClosed_compact_ball_line_locus`: closedness of `A_k` in `GeodesicRay o × GeodesicRay o`;
- `midpoint_from_empty_interior`: unified Busemann sublevel proof extracting the limit midpoint
  `w ∈ ∂Y` with `∠_T(w, p) ≤ π/2`, `∠_T(w, ζ) ≤ π/2`, and hemisphere-bounded witnesses `q_r`.
-/

@[expose] public section

namespace SubgroupsCAT0Tits

/-! ### Pointwise vs. Cone Convergence of Geodesic Rays -/

/-- `GeodesicRay o` with the induced compact-open (cone) topology is Hausdorff (`T2Space`). -/
instance geodesicRay_t2 {Y : Type*} [MetricSpace Y] {o : Y} : T2Space (GeodesicRay o) := by
  have hinj : Function.Injective (@GeodesicRay.toContinuousMap Y _ o) := fun ξ η h => by
    ext t; exact congrArg (fun f : C(NNReal, Y) => f t) h
  refine ⟨fun {ξ η} hne => ?_⟩
  obtain ⟨U, V, hU, hV, hξU, hηV, hUV⟩ := t2_separation (mt (fun h => hinj h) hne)
  exact ⟨_, _, hU.preimage continuous_induced_dom, hV.preimage continuous_induced_dom,
    hξU, hηV, hUV.preimage _⟩

/-- Distance from `ξ t` to basepoint `o` equals `t`. -/
lemma ray_dist_base {Y : Type*} [MetricSpace Y] {o : Y} (ξ : GeodesicRay o) (t : NNReal) :
    dist (ξ t) o = (t : ℝ) := by
  have h := ξ.dist_eq t 0
  rw [ξ.map_zero', NNReal.coe_zero, sub_zero] at h
  rwa [abs_of_nonneg (NNReal.coe_nonneg t)] at h

/-- Joint lower semicontinuity of `titsAngle` in the cone topology (`[BH99, Prop. II.9.5]`). -/
private lemma isClosed_titsAngle_le_busemann {Y : Type*} [MetricSpace Y] {o : Y} (c : ℝ) :
    IsClosed {pair : GeodesicRay o × GeodesicRay o | titsAngle pair.1 pair.2 ≤ c} := by
  have hratio : ∀ (ξ η : GeodesicRay o) (t : Set.Ioi (0 : ℝ)),
      dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro ξ η t
    have ht : 0 < t.1 := t.2
    have h1 : dist (ξ ⟨t.1, ht.le⟩) o = t.1 := ray_dist_base ξ ⟨t.1, ht.le⟩
    have h2 : dist o (η ⟨t.1, ht.le⟩) = t.1 := by rw [dist_comm]; exact ray_dist_base η ⟨t.1, ht.le⟩
    exact ⟨div_nonneg dist_nonneg (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [dist_triangle (ξ ⟨t.1, ht.le⟩) o (η ⟨t.1, ht.le⟩)])⟩
  by_cases hc : c < 0
  · have hempty : {pair : GeodesicRay o × GeodesicRay o | titsAngle pair.1 pair.2 ≤ c} = ∅ := by
      ext ⟨ξ, η⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
          dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) :=
        ⟨1, by rintro _ ⟨t, rfl⟩; exact (hratio ξ η t).2⟩
      have hge0 : 0 ≤ ⨆ t : Set.Ioi (0 : ℝ),
          dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1) :=
        le_ciSup_of_le hbdd ⟨1, zero_lt_one⟩ (hratio ξ η ⟨1, zero_lt_one⟩).1
      have : 0 ≤ Real.arcsin (⨆ t : Set.Ioi (0 : ℝ),
          dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
        rw [Real.arcsin_nonneg]; exact hge0
      unfold titsAngle; linarith
    rw [hempty]; exact isClosed_empty
  · push Not at hc
    have heq : {pair : GeodesicRay o × GeodesicRay o | titsAngle pair.1 pair.2 ≤ c} =
        ⋂ t : Set.Ioi (0 : ℝ), {pair : GeodesicRay o × GeodesicRay o |
          2 * Real.arcsin (dist (pair.1 ⟨t.1, t.2.le⟩) (pair.2 ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ c} := by
      ext ⟨ξ, η⟩; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
          dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) :=
        ⟨1, by rintro _ ⟨t, rfl⟩; exact (hratio ξ η t).2⟩
      constructor
      · intro h t
        have harc := Real.arcsin_le_arcsin (le_ciSup hbdd t)
        unfold titsAngle at h; linarith
      · intro hall
        unfold titsAngle
        by_cases hpi : Real.pi ≤ c
        · linarith [Real.arcsin_le_pi_div_two (⨆ t : Set.Ioi (0 : ℝ),
            dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1))]
        · push Not at hpi
          have hsin_le : (⨆ t : Set.Ioi (0 : ℝ),
              dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.sin (c / 2) := by
            refine ciSup_le fun t => ?_
            have h1 : Real.arcsin (dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ c / 2 := by
              linarith [hall t]
            have hmem := hratio ξ η t
            have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
              (Real.neg_pi_div_two_le_arcsin _) (by linarith) h1
            rwa [Real.sin_arcsin (by linarith [hmem.1]) hmem.2] at hsin
          have harc := Real.arcsin_le_arcsin hsin_le
          rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at harc
          linarith
    rw [heq]
    refine isClosed_iInter fun t => ?_
    let tnn : NNReal := ⟨t.1, t.2.le⟩
    have heval : Continuous (fun ξ : GeodesicRay o => ξ tnn) :=
      (continuous_eval_const (F := C(NNReal, Y)) tnn).comp
        (continuous_induced_dom (f := @GeodesicRay.toContinuousMap Y _ o))
    have hcont : Continuous (fun pair : GeodesicRay o × GeodesicRay o =>
        2 * Real.arcsin (dist (pair.1 tnn) (pair.2 tnn) / (2 * t.1))) :=
      continuous_const.mul (Real.continuous_arcsin.comp
        (((heval.comp continuous_fst).dist (heval.comp continuous_snd)).div_const _))
    exact isClosed_le hcont continuous_const

/-- Pointwise convergence of `GeodesicRay o` implies convergence in the cone (compact-open)
topology, because geodesic rays are uniformly `1`-Lipschitz. -/
theorem tendsto_geodesicRay_of_pointwise {Y : Type*} [MetricSpace Y] {o : Y}
    {q : ℕ → GeodesicRay o} {q₀ : GeodesicRay o}
    (hpt : ∀ t : NNReal, Filter.Tendsto (fun n => q n t) Filter.atTop (nhds (q₀ t))) :
    Filter.Tendsto q Filter.atTop (nhds q₀) := by
  rw [nhds_induced, Filter.tendsto_comap_iff]
  change Filter.Tendsto (fun n => (q n).toContinuousMap) Filter.atTop (nhds q₀.toContinuousMap)
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨pts, hpts_cov⟩ := hK.elim_finite_subcover
    (fun t : NNReal => Metric.ball t (ε / 3)) (fun _ => Metric.isOpen_ball)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self hε3⟩)
  have hN_pt : ∀ t : NNReal, ∃ N : ℕ, ∀ n ≥ N, dist (q₀ t) (q n t) < ε / 3 := by
    intro t
    have h := Metric.tendsto_atTop.mp (hpt t) (ε / 3) hε3
    rcases h with ⟨N, hN⟩
    exact ⟨N, fun n hn => by rw [dist_comm]; exact hN n hn⟩
  choose N_fn hN_fn using hN_pt
  rw [Filter.eventually_atTop]
  refine ⟨pts.sup N_fn, fun n hn s hs => ?_⟩
  rcases Set.mem_iUnion₂.mp (hpts_cov hs) with ⟨t, ht_mem, hst⟩
  rw [Metric.mem_ball, NNReal.dist_eq] at hst
  have hnt : N_fn t ≤ n := le_trans (Finset.le_sup (f := N_fn) ht_mem) hn
  have h1 : dist (q₀ s) (q₀ t) < ε / 3 := by
    rw [q₀.dist_eq]; exact hst
  have h2 : dist (q₀ t) (q n t) < ε / 3 := hN_fn t n hnt
  have h3 : dist (q n t) (q n s) < ε / 3 := by
    rw [(q n).dist_eq, abs_sub_comm]; exact hst
  have ht1 := dist_triangle (q₀ s) (q₀ t) (q n s)
  have ht2 := dist_triangle (q₀ t) (q n t) (q n s)
  change dist (q₀ s) (q n s) < ε
  linarith

/-- Lower semicontinuity of `titsAngle` along pointwise-convergent sequences of rays. -/
private lemma titsAngle_le_of_pointwise {Y : Type*} [MetricSpace Y] {o : Y}
    {u v : ℕ → GeodesicRay o} {u₀ v₀ : GeodesicRay o} {c : ℝ}
    (hu : ∀ t : NNReal, Filter.Tendsto (fun m => u m t) Filter.atTop (nhds (u₀ t)))
    (hv : ∀ t : NNReal, Filter.Tendsto (fun m => v m t) Filter.atTop (nhds (v₀ t)))
    (hle : ∀ m : ℕ, titsAngle (u m) (v m) ≤ c) :
    titsAngle u₀ v₀ ≤ c := by
  by_cases hc : Real.pi ≤ c
  · unfold titsAngle
    linarith [Real.arcsin_le_pi_div_two (⨆ t : Set.Ioi (0 : ℝ),
      dist (u₀ ⟨t.1, t.2.le⟩) (v₀ ⟨t.1, t.2.le⟩) / (2 * t.1))]
  · push Not at hc
    have hc_nn : 0 ≤ c := by
      have h0 := hle 0
      unfold titsAngle at h0
      have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
          dist (u 0 ⟨t.1, t.2.le⟩) (v 0 ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
        refine ⟨1, ?_⟩; rintro _ ⟨t, rfl⟩
        have ht : 0 < t.1 := t.2
        have h1 : dist (u 0 ⟨t.1, ht.le⟩) o = t.1 := ray_dist_base (u 0) ⟨t.1, ht.le⟩
        have h2 : dist o (v 0 ⟨t.1, ht.le⟩) = t.1 := by rw [dist_comm]; exact ray_dist_base (v 0) ⟨t.1, ht.le⟩
        exact (div_le_one (by linarith)).mpr (by linarith [dist_triangle (u 0 ⟨t.1, ht.le⟩) o (v 0 ⟨t.1, ht.le⟩)])
      have hge0 : 0 ≤ ⨆ t : Set.Ioi (0 : ℝ),
          dist (u 0 ⟨t.1, t.2.le⟩) (v 0 ⟨t.1, t.2.le⟩) / (2 * t.1) :=
        le_ciSup_of_le hbdd ⟨1, zero_lt_one⟩ (div_nonneg dist_nonneg (by norm_num))
      have : 0 ≤ Real.arcsin (⨆ t : Set.Ioi (0 : ℝ),
          dist (u 0 ⟨t.1, t.2.le⟩) (v 0 ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
        rw [Real.arcsin_nonneg]; exact hge0
      linarith
    have hsup_le : (⨆ t : Set.Ioi (0 : ℝ),
        dist (u₀ ⟨t.1, t.2.le⟩) (v₀ ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.sin (c / 2) := by
      refine ciSup_le fun t => ?_
      have ht : 0 < t.1 := t.2
      let tnn : NNReal := ⟨t.1, ht.le⟩
      have hlim : Filter.Tendsto (fun m => dist (u m tnn) (v m tnn) / (2 * t.1))
          Filter.atTop (nhds (dist (u₀ tnn) (v₀ tnn) / (2 * t.1))) :=
        ((hu tnn).dist (hv tnn)).div_const (2 * t.1)
      refine isClosed_Iic.mem_of_tendsto hlim (Filter.Eventually.of_forall fun m => ?_)
      have hbdd : BddAbove (Set.range fun s : Set.Ioi (0 : ℝ) =>
          dist (u m ⟨s.1, s.2.le⟩) (v m ⟨s.1, s.2.le⟩) / (2 * s.1)) := by
        refine ⟨1, ?_⟩; rintro _ ⟨s, rfl⟩
        have hs : 0 < s.1 := s.2
        have h1 : dist (u m ⟨s.1, hs.le⟩) o = s.1 := ray_dist_base (u m) ⟨s.1, hs.le⟩
        have h2 : dist o (v m ⟨s.1, hs.le⟩) = s.1 := by rw [dist_comm]; exact ray_dist_base (v m) ⟨s.1, hs.le⟩
        exact (div_le_one (by linarith)).mpr (by linarith [dist_triangle (u m ⟨s.1, hs.le⟩) o (v m ⟨s.1, hs.le⟩)])
      have h1 : Real.arcsin (dist (u m tnn) (v m tnn) / (2 * t.1)) ≤ c / 2 := by
        have harc := Real.arcsin_le_arcsin (le_ciSup hbdd t)
        have hm := hle m
        unfold titsAngle at hm
        linarith
      have hmem1 : 0 ≤ dist (u m tnn) (v m tnn) / (2 * t.1) := div_nonneg dist_nonneg (by linarith)
      have hmem2 : dist (u m tnn) (v m tnn) / (2 * t.1) ≤ 1 := by
        have h1' : dist (u m tnn) o = t.1 := ray_dist_base (u m) tnn
        have h2' : dist o (v m tnn) = t.1 := by rw [dist_comm]; exact ray_dist_base (v m) tnn
        exact (div_le_one (by linarith)).mpr (by linarith [dist_triangle (u m tnn) o (v m tnn)])
      have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin _) (by linarith) h1
      rwa [Real.sin_arcsin (by linarith) hmem2] at hsin
    unfold titsAngle
    have harc := Real.arcsin_le_arcsin hsup_le
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at harc
    linarith

/-- Finite-grid open neighborhood of `ξ : GeodesicRay o` enforcing `dist (η t) (ξ t) < 1 / (k + 1)`
for every `t ∈ [0, k]`. -/
lemma exists_open_ray_nbhd {Y : Type*} [MetricSpace Y] {o : Y}
    (ξ : GeodesicRay o) (k : ℕ) :
    ∃ U : Set (GeodesicRay o), IsOpen U ∧ ξ ∈ U ∧
      ∀ η ∈ U, ∀ t : NNReal, (t : ℝ) ≤ (k : ℝ) → dist (η t) (ξ t) < 1 / ((k : ℝ) + 1) := by
  let m : ℕ := 3 * (k + 1)
  let N : ℕ := k * m + 1
  let grid : Fin N → NNReal := fun i => ⟨(i.1 : ℝ) / (m : ℝ), by positivity⟩
  let δ : ℝ := 1 / (3 * ((k : ℝ) + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let U : Set (GeodesicRay o) :=
    ⋂ i : Fin N, {η : GeodesicRay o | dist (η (grid i)) (ξ (grid i)) < δ}
  refine ⟨U, ?_, ?_, ?_⟩
  · refine isOpen_iInter_of_finite fun i => ?_
    have hcont : Continuous (fun η : GeodesicRay o => dist (η (grid i)) (ξ (grid i))) :=
      ((continuous_eval_const (F := C(NNReal, Y)) (grid i)).comp
        (continuous_induced_dom (f := @GeodesicRay.toContinuousMap Y _ o))).dist continuous_const
    exact isOpen_lt hcont continuous_const
  · simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, dist_self]
    exact fun _ => hδ
  · intro η hη t ht
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hη
    let idx : ℕ := ⌊(t : ℝ) * (m : ℝ)⌋₊
    have hidx_le : idx ≤ k * m := by
      have h1 : (t : ℝ) * (m : ℝ) ≤ (k : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)
      have h2 : (t : ℝ) * (m : ℝ) ≤ ((k * m : ℕ) : ℝ) := by push_cast; exact h1
      exact Nat.floor_le_of_le h2
    have hidx_lt : idx < N := Nat.lt_succ_of_le hidx_le
    let i : Fin N := ⟨idx, hidx_lt⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
    have hlo : (idx : ℝ) ≤ (t : ℝ) * (m : ℝ) := Nat.floor_le (mul_nonneg t.2 (Nat.cast_nonneg m))
    have hhi : (t : ℝ) * (m : ℝ) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : |(t : ℝ) - (grid i : ℝ)| < δ := by
      change |(t : ℝ) - (idx : ℝ) / (m : ℝ)| < δ
      have hsub : (t : ℝ) - (idx : ℝ) / (m : ℝ) = ((t : ℝ) * (m : ℝ) - (idx : ℝ)) / (m : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hsub, abs_of_nonneg (div_nonneg (by linarith) hm_pos.le)]
      have hlt : ((t : ℝ) * (m : ℝ) - (idx : ℝ)) / (m : ℝ) < 1 / (m : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hm_pos
      have hm_eq : (m : ℝ) = 3 * ((k : ℝ) + 1) := by dsimp only [m]; push_cast; ring
      have hδ_eq : δ = 1 / (m : ℝ) := by dsimp only [δ]; rw [hm_eq]
      rwa [hδ_eq]
    have h1 : dist (η t) (η (grid i)) < δ := by rw [η.dist_eq]; exact hdiff
    have h2 : dist (η (grid i)) (ξ (grid i)) < δ := hη i
    have h3 : dist (ξ (grid i)) (ξ t) < δ := by rw [ξ.dist_eq, abs_sub_comm]; exact hdiff
    have ht1 := dist_triangle (η t) (η (grid i)) (ξ t)
    have ht2 := dist_triangle (η (grid i)) (ξ (grid i)) (ξ t)
    have h3δ : 3 * δ = 1 / ((k : ℝ) + 1) := by dsimp only [δ]; field_simp
    linarith

/-! ### Normalized Busemann Function and CAT(0) Properties -/

/-- Normalized Busemann function `b_ξ(x) = inf_{t ≥ 0} (d(x, ξ(t)) - t)` associated with
a geodesic ray `ξ : GeodesicRay o`. -/
noncomputable def busemannRay {Y : Type*} [MetricSpace Y] (o : Y)
    (ξ : GeodesicRay o) (x : Y) : ℝ :=
  ⨅ t : NNReal, dist x (ξ t) - (t : ℝ)

lemma busemann_step_antitone {Y : Type*} [MetricSpace Y] {o : Y}
    (ξ : GeodesicRay o) (x : Y) {s t : NNReal} (hst : s ≤ t) :
    dist x (ξ t) - (t : ℝ) ≤ dist x (ξ s) - (s : ℝ) := by
  have h1 : dist x (ξ t) ≤ dist x (ξ s) + dist (ξ s) (ξ t) := dist_triangle _ _ _
  have h2 : dist (ξ s) (ξ t) = (t : ℝ) - (s : ℝ) := by
    rw [ξ.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  linarith

lemma busemann_bddBelow {Y : Type*} [MetricSpace Y] {o : Y}
    (ξ : GeodesicRay o) (x : Y) :
    BddBelow (Set.range fun t : NNReal => dist x (ξ t) - (t : ℝ)) := by
  refine ⟨-dist x o, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hbase : dist o (ξ t) = (t : ℝ) := by rw [dist_comm]; exact ray_dist_base ξ t
  have htri : dist o (ξ t) ≤ dist o x + dist x (ξ t) := dist_triangle _ _ _
  rw [dist_comm o x] at htri
  linarith

lemma busemann_le {Y : Type*} [MetricSpace Y] {o : Y}
    (ξ : GeodesicRay o) (x : Y) (t : NNReal) :
    busemannRay o ξ x ≤ dist x (ξ t) - (t : ℝ) :=
  ciInf_le (busemann_bddBelow ξ x) t

lemma busemann_ge_neg_dist {Y : Type*} [MetricSpace Y] {o : Y}
    (ξ : GeodesicRay o) (x : Y) :
    -dist x o ≤ busemannRay o ξ x := by
  refine le_ciInf fun t => ?_
  have hbase : dist o (ξ t) = (t : ℝ) := by rw [dist_comm]; exact ray_dist_base ξ t
  have htri : dist o (ξ t) ≤ dist o x + dist x (ξ t) := dist_triangle _ _ _
  rw [dist_comm o x] at htri
  linarith

lemma busemann_self {Y : Type*} [MetricSpace Y] {o : Y} (ξ : GeodesicRay o) :
    busemannRay o ξ o = 0 := by
  have hconst : ∀ t : NNReal, dist o (ξ t) - (t : ℝ) = 0 := fun t => by
    have hbase : dist o (ξ t) = (t : ℝ) := by rw [dist_comm]; exact ray_dist_base ξ t
    linarith
  unfold busemannRay
  simp_rw [hconst]
  exact ciInf_const

theorem busemann_tendsto_nat {Y : Type*} [MetricSpace Y] {o : Y}
    (ξ : GeodesicRay o) (x : Y) :
    Filter.Tendsto (fun n : ℕ => dist x (ξ (n : NNReal)) - (n : ℝ))
      Filter.atTop (nhds (busemannRay o ξ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt (show busemannRay o ξ x < busemannRay o ξ x + ε by linarith)
  refine ⟨⌈(t₀ : ℝ)⌉₊, fun n hn => ?_⟩
  have hle : t₀ ≤ (n : NNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have h1 := busemann_le ξ x (n : NNReal)
  have h2 := busemann_step_antitone ξ x hle
  rw [NNReal.coe_natCast] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma busemann_lipschitz {Y : Type*} [MetricSpace Y] {o : Y}
    (ξ : GeodesicRay o) (x y : Y) :
    |busemannRay o ξ x - busemannRay o ξ y| ≤ dist x y := by
  have hsub : ∀ a b : Y, busemannRay o ξ a - busemannRay o ξ b ≤ dist a b := by
    intro a b
    have hlim : Filter.Tendsto
        (fun n : ℕ => (dist a (ξ (n : NNReal)) - (n : ℝ)) - (dist b (ξ (n : NNReal)) - (n : ℝ)))
        Filter.atTop (nhds (busemannRay o ξ a - busemannRay o ξ b)) :=
      (busemann_tendsto_nat ξ a).sub (busemann_tendsto_nat ξ b)
    exact isClosed_Iic.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => by
      change dist a (ξ (n : NNReal)) - (n : ℝ) - (dist b (ξ (n : NNReal)) - (n : ℝ)) ≤ dist a b
      linarith [dist_triangle a b (ξ (n : NNReal))])
  rw [abs_le]
  exact ⟨by have := hsub y x; rw [dist_comm] at this; linarith, hsub x y⟩

lemma continuous_busemannRay {Y : Type*} [MetricSpace Y] {o : Y} (ξ : GeodesicRay o) :
    Continuous (busemannRay o ξ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (busemann_lipschitz ξ y x) hy

lemma busemann_convex {Y : Type*} [MetricSpace Y] {o : Y}
    (hY : IsCAT0 Y) (ξ : GeodesicRay o) {x y : Y} {γ : ℝ → Y}
    (hγ : IsGeodesicSegment x y γ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    busemannRay o ξ (γ u) ≤ (1 - u) * busemannRay o ξ x + u * busemannRay o ξ y := by
  have hlim_l := busemann_tendsto_nat ξ (γ u)
  have hlim_r : Filter.Tendsto
      (fun n : ℕ => (1 - u) * (dist x (ξ (n : NNReal)) - (n : ℝ)) +
        u * (dist y (ξ (n : NNReal)) - (n : ℝ)))
      Filter.atTop (nhds ((1 - u) * busemannRay o ξ x + u * busemannRay o ξ y)) :=
    ((busemann_tendsto_nat ξ x).const_mul (1 - u)).add ((busemann_tendsto_nat ξ y).const_mul u)
  refine le_of_tendsto_of_tendsto hlim_l hlim_r (Filter.Eventually.of_forall fun n => ?_)
  have hconst : IsGeodesicSegment (ξ (n : NNReal)) (ξ (n : NNReal)) (fun _ => ξ (n : NNReal)) :=
    ⟨rfl, rfl, fun _ _ _ _ => by simp⟩
  have hc := dist_geodesic_convex hY hγ hconst hu
  linarith

/-- Uniform CAT(0) Busemann error estimate:
`0 ≤ d(x, ξ(t)) - t - b_ξ(x) ≤ d(o, x)² / (2 t)` for every `t > 0`. -/
theorem busemann_error_bound {Y : Type*} [MetricSpace Y] {o : Y}
    (hY : IsCAT0 Y) (ξ : GeodesicRay o) (x : Y) (t : NNReal) (ht : 0 < (t : ℝ)) :
    0 ≤ dist x (ξ t) - (t : ℝ) - busemannRay o ξ x ∧
    dist x (ξ t) - (t : ℝ) - busemannRay o ξ x ≤ dist o x ^ 2 / (2 * (t : ℝ)) := by
  refine ⟨by linarith [busemann_le ξ x t], ?_⟩
  obtain ⟨η, hη⟩ := hY.1 o x
  have hlim_rhs : Filter.Tendsto
      (fun n : ℕ => (1 - (t : ℝ) / (n : ℝ)) * dist o x ^ 2 +
        (t : ℝ) * ((dist x (ξ (n : NNReal)) - (n : ℝ)) *
          (2 + (dist x (ξ (n : NNReal)) - (n : ℝ)) / (n : ℝ))))
      Filter.atTop (nhds (dist o x ^ 2 + 2 * (t : ℝ) * busemannRay o ξ x)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (t : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun n : ℕ => (1 - (t : ℝ) / (n : ℝ)) * dist o x ^ 2)
        Filter.atTop (nhds ((1 - 0) * dist o x ^ 2)) :=
      (tendsto_const_nhds.sub h0).mul tendsto_const_nhds
    have hb := busemann_tendsto_nat ξ x
    have h2 : Filter.Tendsto (fun n : ℕ => (dist x (ξ (n : NNReal)) - (n : ℝ)) / (n : ℝ))
        Filter.atTop (nhds 0) :=
      hb.div_atTop tendsto_natCast_atTop_atTop
    have h3 : Filter.Tendsto (fun n : ℕ => (t : ℝ) * ((dist x (ξ (n : NNReal)) - (n : ℝ)) *
        (2 + (dist x (ξ (n : NNReal)) - (n : ℝ)) / (n : ℝ))))
        Filter.atTop (nhds ((t : ℝ) * (busemannRay o ξ x * (2 + 0)))) :=
      tendsto_const_nhds.mul (hb.mul (tendsto_const_nhds.add h2))
    convert h1.add h3 using 1; congr 1; ring
  have hsq_le : dist x (ξ t) ^ 2 - (t : ℝ) ^ 2 ≤ dist o x ^ 2 + 2 * (t : ℝ) * busemannRay o ξ x := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨⌈(t : ℝ)⌉₊ + 1, fun n hn => ?_⟩
    have hn_gt : (t : ℝ) < (n : ℝ) := by
      have h1 : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(t : ℝ)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans ht hn_gt
    let γ : ℝ → Y := fun s => ξ (Real.toNNReal (s * (n : ℝ)))
    have hdo_n : dist o (ξ (n : NNReal)) = (n : ℝ) := by
      rw [dist_comm]; simpa using ray_dist_base ξ (n : NNReal)
    have hγ : IsGeodesicSegment o (ξ (n : NNReal)) γ := by
      refine ⟨by simp [γ, ξ.map_zero'], ?_, fun a ha b hb => ?_⟩
      · change ξ (Real.toNNReal (1 * (n : ℝ))) = ξ (n : NNReal)
        congr 1; ext; simp
      · change dist (ξ (Real.toNNReal (a * (n : ℝ)))) (ξ (Real.toNNReal (b * (n : ℝ)))) =
          |a - b| * dist o (ξ (n : NNReal))
        rw [ξ.dist_eq, hdo_n, Real.coe_toNNReal _ (mul_nonneg ha.1 hn_pos.le),
          Real.coe_toNNReal _ (mul_nonneg hb.1 hn_pos.le), ← sub_mul, abs_mul, abs_of_pos hn_pos]
    have hu_mem : (t : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.le hn_pos.le, (div_le_one hn_pos).mpr hn_gt.le⟩
    have hcat := hY.2 o (ξ (n : NNReal)) x γ η hγ hη ((t : ℝ) / (n : ℝ)) hu_mem 1 ⟨zero_le_one, le_rfl⟩
    have hγt : γ ((t : ℝ) / (n : ℝ)) = ξ t := by
      change ξ (Real.toNNReal ((t : ℝ) / (n : ℝ) * (n : ℝ))) = ξ t
      rw [div_mul_cancel₀ _ hn_pos.ne', Real.toNNReal_coe]
    rw [hγt, hη.2.1, hdo_n, dist_comm (ξ t) x, dist_comm (ξ (n : NNReal)) x] at hcat
    have halg : (((t : ℝ) / (n : ℝ)) ^ 2 - (t : ℝ) / (n : ℝ) * 1) * (n : ℝ) ^ 2 +
        (1 ^ 2 - (t : ℝ) / (n : ℝ) * 1) * dist o x ^ 2 +
        (t : ℝ) / (n : ℝ) * 1 * dist x (ξ (n : NNReal)) ^ 2 - (t : ℝ) ^ 2 =
        (1 - (t : ℝ) / (n : ℝ)) * dist o x ^ 2 +
        (t : ℝ) * ((dist x (ξ (n : NNReal)) - (n : ℝ)) *
          (2 + (dist x (ξ (n : NNReal)) - (n : ℝ)) / (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hdiff_sq : 0 ≤ (dist x (ξ t) - (t : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 2 * (t : ℝ) * (dist x (ξ t) - (t : ℝ) - busemannRay o ξ x) ≤ dist o x ^ 2 := by
    nlinarith
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

/-- Joint continuity of `(ξ, x) ↦ busemannRay o ξ x` under pointwise convergence of rays and
convergence in `Y`. -/
theorem busemann_tendsto_of_pointwise {Y : Type*} [MetricSpace Y] {o : Y}
    (hY : IsCAT0 Y) {q : ℕ → GeodesicRay o} {q₀ : GeodesicRay o}
    {x : ℕ → Y} {x₀ : Y}
    (hq : ∀ t : NNReal, Filter.Tendsto (fun n => q n t) Filter.atTop (nhds (q₀ t)))
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => busemannRay o (q n) (x n)) Filter.atTop (nhds (busemannRay o q₀ x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let T : ℝ := max 1 (2 * dist o x₀ ^ 2 / ε + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let t₀ : NNReal := ⟨T, hT_pos.le⟩
  have herr_lt : dist o x₀ ^ 2 / (2 * (t₀ : ℝ)) < ε / 4 := by
    have hT_ge : 2 * dist o x₀ ^ 2 / ε + 1 ≤ T := le_max_right _ _
    have h1 : 2 * dist o x₀ ^ 2 < ε * T := by
      have := (div_le_iff₀ hε).mp (show 2 * dist o x₀ ^ 2 / ε ≤ T - 1 by linarith)
      nlinarith
    rw [div_lt_iff₀ (by change 0 < 2 * T; linarith)]
    change dist o x₀ ^ 2 < ε / 4 * (2 * T)
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hq t₀) (ε / 4) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : |busemannRay o (q n) (x n) - busemannRay o (q n) x₀| < ε / 4 :=
    lt_of_le_of_lt (busemann_lipschitz (q n) (x n) x₀) (hN₁ n (le_trans (le_max_left _ _) hn))
  have h2 := busemann_error_bound hY (q n) x₀ t₀ hT_pos
  have h4 := busemann_error_bound hY q₀ x₀ t₀ hT_pos
  have h3 : |dist x₀ (q n t₀) - dist x₀ (q₀ t₀)| < ε / 4 := by
    have htri : |dist x₀ (q n t₀) - dist x₀ (q₀ t₀)| ≤ dist (q n t₀) (q₀ t₀) := by
      rw [abs_le]
      constructor
      · have := dist_triangle x₀ (q n t₀) (q₀ t₀); linarith
      · have := dist_triangle x₀ (q₀ t₀) (q n t₀); rw [dist_comm (q₀ t₀) (q n t₀)] at this; linarith
    exact lt_of_le_of_lt htri (hN₂ n (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at h1 h3
  constructor <;> linarith

/-! ### Asymptotic Geodesic Rays, Busemann Slopes, and Nearest-Point Projection -/

/-- Existence of a geodesic ray `ρ` starting at any point `x : Y` asymptotic to `q : GeodesicRay o`,
constructed as a locally uniform limit of geodesic segments `[x, q(n)]`, with
`dist (ρ t) (q t) ≤ dist x o` for all `t`. -/
theorem exists_ray_from_asymptotic {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
    (hY : IsCAT0 Y) (x : Y) (q : GeodesicRay o) :
    ∃ (ρ : GeodesicRay x) (ψ : ℕ → ℕ) (γ : ℕ → ℝ → Y),
      StrictMono ψ ∧
      (∀ n : ℕ, IsGeodesicSegment x (q (n : NNReal)) (γ n)) ∧
      (∀ t : NNReal, dist (ρ t) (q t) ≤ dist x o) ∧
      (∀ t : NNReal, Filter.Tendsto
        (fun k => γ (ψ k) (min 1 ((t : ℝ) / max 1 (dist x (q (ψ k : NNReal))))))
        Filter.atTop (nhds (ρ t))) := by
  classical
  choose γ hγ using fun n : ℕ => hY.1 x (q (n : NNReal))
  let L : ℕ → ℝ := fun n => dist x (q (n : NNReal))
  let F : ℕ → ℝ → Y := fun n s =>
    if s ≤ 0 then x
    else if L n ≤ 0 then x
    else γ n (min 1 (s / L n))
  have hF_lip : ∀ (n : ℕ) (s₁ s₂ : ℝ), dist (F n s₁) (F n s₂) ≤ |s₁ - s₂| := by
    intro n s₁ s₂
    by_cases hLn : L n ≤ 0
    · simp [F, hLn]
    · push Not at hLn
      have hclamp : ∀ s : ℝ, F n s = γ n (max 0 (min 1 (s / L n))) := by
        intro s
        by_cases hs : s ≤ 0
        · simp only [F, hs, ↓reduceIte]
          have hdiv : s / L n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hLn.le
          have hmin : min 1 (s / L n) = s / L n := min_eq_right (by linarith)
          rw [hmin, max_eq_left hdiv, (hγ n).1]
        · push Not at hs
          simp only [F, not_le.mpr hs, not_le.mpr hLn, ↓reduceIte]
          have hdiv : 0 ≤ s / L n := div_nonneg hs.le hLn.le
          have hmin : 0 ≤ min 1 (s / L n) := le_min zero_le_one hdiv
          rw [max_eq_right hmin]
      rw [hclamp s₁, hclamp s₂]
      have hm1 : max 0 (min 1 (s₁ / L n)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hm2 : max 0 (min 1 (s₂ / L n)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [(hγ n).2.2 _ hm1 _ hm2]
      have hcl : |max 0 (min 1 (s₁ / L n)) - max 0 (min 1 (s₂ / L n))| ≤ |s₁ / L n - s₂ / L n| := by
        have h1 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
          rw [abs_le]
          rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
          · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
          · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
          · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
          · rw [max_eq_left ha, max_eq_left hb, sub_self]
            exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
        have h2 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
          rw [abs_le]
          rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
          · rw [min_eq_left ha, min_eq_left hb, sub_self]
            exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
          · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
          · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
          · rw [min_eq_right ha, min_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
        exact le_trans (h1 _ _) (h2 _ _)
      have hmul : |s₁ / L n - s₂ / L n| * L n = |s₁ - s₂| := by
        rw [← sub_div, abs_div, abs_of_pos hLn, div_mul_cancel₀ _ hLn.ne']
      calc |max 0 (min 1 (s₁ / L n)) - max 0 (min 1 (s₂ / L n))| * L n
          ≤ |s₁ / L n - s₂ / L n| * L n := mul_le_mul_of_nonneg_right hcl hLn.le
        _ = |s₁ - s₂| := hmul
  have hF_bdd : ∀ n : ℕ, dist (F n 0) x ≤ 0 := fun n => by simp [F]
  obtain ⟨ψ, σ, hψ_mono, hσ_lim, _⟩ := extract_1lip_limit x F hF_lip 0 hF_bdd
  have hL_ge : ∀ n : ℕ, (n : ℝ) - dist x o ≤ L n := fun n => by
    have hbase : dist o (q (n : NNReal)) = (n : ℝ) := by
      rw [dist_comm]; simpa using ray_dist_base q (n : NNReal)
    have htri := dist_triangle o x (q (n : NNReal))
    rw [dist_comm o x] at htri
    dsimp only [L]; linarith
  have hL_top : Filter.Tendsto (fun k => L (ψ k)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun k => ((ψ k : ℕ) : ℝ) - dist x o) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hψ_mono.tendsto_atTop)
        tendsto_const_nhds
    exact Filter.tendsto_atTop_mono (fun k => hL_ge (ψ k)) h1
  have hσ0 : σ 0 = x := by
    have h0 : Filter.Tendsto (fun k => F (ψ k) 0) Filter.atTop (nhds x) := by
      simp only [F, le_rfl, ↓reduceIte]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hσ_lim 0) h0
  have hσ_dist : ∀ s t : NNReal, dist (σ s) (σ t) = |(s : ℝ) - (t : ℝ)| := by
    intro s t
    have hd : Filter.Tendsto (fun k => dist (F (ψ k) s) (F (ψ k) t)) Filter.atTop
        (nhds (dist (σ s) (σ t))) := (hσ_lim s).dist (hσ_lim t)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hL_top (max 1 (max (s : ℝ) (t : ℝ))))
    have hev : (fun k => dist (F (ψ k) s) (F (ψ k) t)) =ᶠ[Filter.atTop]
        fun _ => |(s : ℝ) - (t : ℝ)| := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨K, fun k hk => ?_⟩
      have hLk := hK k hk
      have hLpos : 0 < L (ψ k) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hLk)
      have hsL : (s : ℝ) ≤ L (ψ k) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLk
      have htL : (t : ℝ) ≤ L (ψ k) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLk
      have hval : ∀ r : NNReal, (r : ℝ) ≤ L (ψ k) → F (ψ k) r = γ (ψ k) ((r : ℝ) / L (ψ k)) := by
        intro r hr
        by_cases hr0 : (r : ℝ) ≤ 0
        · have hr' : (r : ℝ) = 0 := le_antisymm hr0 r.2
          dsimp only [F]; simp only [hr', le_rfl, ↓reduceIte, zero_div, (hγ (ψ k)).1]
        · push Not at hr0
          dsimp only [F]; simp only [not_le.mpr hr0, not_le.mpr hLpos, ↓reduceIte]
          rw [min_eq_right ((div_le_one hLpos).mpr hr)]
      rw [hval s hsL, hval t htL]
      have hs_in : (s : ℝ) / L (ψ k) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg s.2 hLpos.le, (div_le_one hLpos).mpr hsL⟩
      have ht_in : (t : ℝ) / L (ψ k) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.2 hLpos.le, (div_le_one hLpos).mpr htL⟩
      rw [(hγ (ψ k)).2.2 _ hs_in _ ht_in, ← sub_div, abs_div, abs_of_pos hLpos,
        div_mul_cancel₀ _ hLpos.ne']
    exact tendsto_nhds_unique (hd.congr' hev) tendsto_const_nhds
  let ρ : GeodesicRay x := ⟨fun t => σ t, hσ0, hσ_dist⟩
  have hρ_asymp : ∀ t : NNReal, dist (ρ t) (q t) ≤ dist x o := by
    intro t
    have hlim_l : Filter.Tendsto (fun k => dist (F (ψ k) t) (q t)) Filter.atTop
        (nhds (dist (ρ t) (q t))) := (hσ_lim t).dist tendsto_const_nhds
    have hlim_r : Filter.Tendsto
        (fun k => dist x o + (t : ℝ) * dist x o / L (ψ k))
        Filter.atTop (nhds (dist x o)) := by
      have h0 : Filter.Tendsto (fun k => (t : ℝ) * dist x o / L (ψ k)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hL_top
      simpa using tendsto_const_nhds.add h0
    refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hL_top ((t : ℝ) + dist x o + 1))
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have hLk : (t : ℝ) + dist x o + 1 ≤ L (ψ k) := hK k hk
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := t.2
    have hLpos : 0 < L (ψ k) := by linarith [dist_nonneg (x := x) (y := o)]
    have htL : (t : ℝ) ≤ L (ψ k) := by linarith [dist_nonneg (x := x) (y := o)]
    have hnk_pos : 0 < ((ψ k : ℕ) : ℝ) := by
      have h1 : L (ψ k) ≤ ((ψ k : ℕ) : ℝ) + dist x o := by
        have hbase : dist o (q (ψ k : NNReal)) = ((ψ k : ℕ) : ℝ) := by
          rw [dist_comm]; simpa using ray_dist_base q (ψ k : NNReal)
        have := dist_triangle x o (q (ψ k : NNReal))
        dsimp only [L]; linarith
      linarith
    have hFval : F (ψ k) t = γ (ψ k) ((t : ℝ) / L (ψ k)) := by
      by_cases ht0 : (t : ℝ) ≤ 0
      · have ht' : (t : ℝ) = 0 := le_antisymm ht0 t.2
        dsimp only [F]; simp only [ht', le_rfl, ↓reduceIte, zero_div, (hγ (ψ k)).1]
      · push Not at ht0
        dsimp only [F]; simp only [not_le.mpr ht0, not_le.mpr hLpos, ↓reduceIte]
        rw [min_eq_right ((div_le_one hLpos).mpr htL)]
    rw [hFval]
    let ηk : ℝ → Y := fun s => q (Real.toNNReal (s * ((ψ k : ℕ) : ℝ)))
    have hdo_nk : dist o (q (ψ k : NNReal)) = ((ψ k : ℕ) : ℝ) := by
      rw [dist_comm]; simpa using ray_dist_base q (ψ k : NNReal)
    have hηk : IsGeodesicSegment o (q (ψ k : NNReal)) ηk := by
      refine ⟨by simp [ηk, q.map_zero'], ?_, fun a ha b hb => ?_⟩
      · change q (Real.toNNReal (1 * ((ψ k : ℕ) : ℝ))) = q (ψ k : NNReal)
        congr 1; ext; simp
      · change dist (q (Real.toNNReal (a * ((ψ k : ℕ) : ℝ)))) (q (Real.toNNReal (b * ((ψ k : ℕ) : ℝ)))) =
          |a - b| * dist o (q (ψ k : NNReal))
        rw [q.dist_eq, hdo_nk, Real.coe_toNNReal _ (mul_nonneg ha.1 hnk_pos.le),
          Real.coe_toNNReal _ (mul_nonneg hb.1 hnk_pos.le), ← sub_mul, abs_mul, abs_of_pos hnk_pos]
    have hu_in : (t : ℝ) / L (ψ k) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.2 hLpos.le, (div_le_one hLpos).mpr htL⟩
    have hconv := dist_geodesic_convex hY (hγ (ψ k)) hηk hu_in
    rw [dist_self, mul_zero, add_zero] at hconv
    have h1 : dist (γ (ψ k) ((t : ℝ) / L (ψ k))) (ηk ((t : ℝ) / L (ψ k))) ≤ dist x o :=
      le_trans hconv (mul_le_of_le_one_left dist_nonneg (by linarith [hu_in.1]))
    have h2 : dist (ηk ((t : ℝ) / L (ψ k))) (q t) ≤ (t : ℝ) * dist x o / L (ψ k) := by
      change dist (q (Real.toNNReal ((t : ℝ) / L (ψ k) * ((ψ k : ℕ) : ℝ)))) (q t) ≤ _
      rw [q.dist_eq]
      have hnn_arg : 0 ≤ (t : ℝ) / L (ψ k) * ((ψ k : ℕ) : ℝ) :=
        mul_nonneg (div_nonneg t.2 hLpos.le) hnk_pos.le
      rw [Real.coe_toNNReal _ hnn_arg]
      have hdiff_eq : (t : ℝ) / L (ψ k) * ((ψ k : ℕ) : ℝ) - (t : ℝ) =
          (t : ℝ) * (((ψ k : ℕ) : ℝ) - L (ψ k)) / L (ψ k) := by
        field_simp [hLpos.ne']
      rw [hdiff_eq, abs_div, abs_mul, abs_of_nonneg (NNReal.coe_nonneg t), abs_of_pos hLpos]
      have hdiff_L : |((ψ k : ℕ) : ℝ) - L (ψ k)| ≤ dist x o := by
        rw [abs_le]
        have htri1 := dist_triangle o x (q (ψ k : NNReal))
        have htri2 := dist_triangle x o (q (ψ k : NNReal))
        have hsym : dist o x = dist x o := dist_comm o x
        dsimp only [L]; constructor <;> linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_L t.2) hLpos.le
    linarith [dist_triangle (γ (ψ k) ((t : ℝ) / L (ψ k))) (ηk ((t : ℝ) / L (ψ k))) (q t)]
  refine ⟨ρ, ψ, γ, hψ_mono, hγ, hρ_asymp, fun t => ?_⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hL_top (max 1 (t : ℝ)))
  have hev : (fun k => γ (ψ k) (min 1 ((t : ℝ) / max 1 (L (ψ k))))) =ᶠ[Filter.atTop]
      fun k => F (ψ k) t := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have hLk := hK k hk
    have hL1 : 1 ≤ L (ψ k) := le_trans (le_max_left _ _) hLk
    have hLpos : 0 < L (ψ k) := lt_of_lt_of_le zero_lt_one hL1
    rw [max_eq_right hL1]
    by_cases ht0 : (t : ℝ) ≤ 0
    · have ht' : (t : ℝ) = 0 := le_antisymm ht0 t.2
      dsimp only [F]; simp only [ht', le_rfl, ↓reduceIte, zero_div, min_eq_right zero_le_one, (hγ (ψ k)).1]
    · push Not at ht0
      dsimp only [F]; simp only [not_le.mpr ht0, not_le.mpr hLpos, ↓reduceIte]
  exact (hσ_lim t).congr' hev.symm

lemma dist_rays_le_two_mul_sin_half_titsAngle {Y : Type*} [MetricSpace Y] {o : Y}
    (u q : GeodesicRay o) (t : NNReal) :
    dist (u t) (q t) ≤ 2 * (t : ℝ) * Real.sin (titsAngle u q / 2) := by
  by_cases ht0 : (t : ℝ) = 0
  · have ht : t = 0 := NNReal.eq ht0
    subst ht; simp [u.map_zero', q.map_zero']
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht0)
    have hbdd : BddAbove (Set.range fun s : Set.Ioi (0 : ℝ) =>
        dist (u ⟨s.1, s.2.le⟩) (q ⟨s.1, s.2.le⟩) / (2 * s.1)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, rfl⟩
      have hs : 0 < s.1 := s.2
      have h1 : dist (u ⟨s.1, hs.le⟩) o = s.1 := ray_dist_base u ⟨s.1, hs.le⟩
      have h2 : dist o (q ⟨s.1, hs.le⟩) = s.1 := by rw [dist_comm]; exact ray_dist_base q ⟨s.1, hs.le⟩
      exact (div_le_one (by linarith)).mpr (by linarith [dist_triangle (u ⟨s.1, hs.le⟩) o (q ⟨s.1, hs.le⟩)])
    have hsup_ge0 : 0 ≤ ⨆ s : Set.Ioi (0 : ℝ),
        dist (u ⟨s.1, s.2.le⟩) (q ⟨s.1, s.2.le⟩) / (2 * s.1) :=
      le_ciSup_of_le hbdd ⟨1, zero_lt_one⟩ (div_nonneg dist_nonneg (by norm_num))
    have hsup_le1 : (⨆ s : Set.Ioi (0 : ℝ),
        dist (u ⟨s.1, s.2.le⟩) (q ⟨s.1, s.2.le⟩) / (2 * s.1)) ≤ 1 := by
      refine ciSup_le fun s => ?_
      have hs : 0 < s.1 := s.2
      have h1 : dist (u ⟨s.1, hs.le⟩) o = s.1 := ray_dist_base u ⟨s.1, hs.le⟩
      have h2 : dist o (q ⟨s.1, hs.le⟩) = s.1 := by rw [dist_comm]; exact ray_dist_base q ⟨s.1, hs.le⟩
      exact (div_le_one (by linarith)).mpr (by linarith [dist_triangle (u ⟨s.1, hs.le⟩) o (q ⟨s.1, hs.le⟩)])
    have hsin : Real.sin (titsAngle u q / 2) =
        ⨆ s : Set.Ioi (0 : ℝ), dist (u ⟨s.1, s.2.le⟩) (q ⟨s.1, s.2.le⟩) / (2 * s.1) := by
      unfold titsAngle
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact Real.sin_arcsin (by linarith) hsup_le1
    rw [hsin]
    have hle := le_ciSup hbdd ⟨(t : ℝ), ht_pos⟩
    have heq : (⟨(t : ℝ), ht_pos.le⟩ : NNReal) = t := Subtype.ext rfl
    rw [heq] at hle
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (t : ℝ))).mp hle
    linarith

/-- Busemann asymptotic slope upper bound along an asymptotic ray `ρ` from `x` toward `q`:
`b_u(ρ(s)) ≤ b_u(x) - s * cos(∠_T(u, q))` for all `s ≥ 0`. -/
theorem busemann_slope_le {Y : Type*} [MetricSpace Y] {o : Y}
    (hY : IsCAT0 Y) (u q : GeodesicRay o) (x : Y) (ρ : GeodesicRay x)
    {C : ℝ} (hC : ∀ t : NNReal, dist (ρ t) (q t) ≤ C) (s : NNReal) :
    busemannRay o u (ρ s) ≤ busemannRay o u x - (s : ℝ) * Real.cos (titsAngle u q) := by
  by_cases hs0 : (s : ℝ) = 0
  · have hs : s = 0 := NNReal.eq hs0
    subst hs; simp [ρ.map_zero']
  · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2 (Ne.symm hs0)
    set S₀ : ℝ := Real.sin (titsAngle u q / 2)
    have hS₀_nn : 0 ≤ S₀ := by
      have h1 : 0 ≤ titsAngle u q / 2 := by
        unfold titsAngle
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.arcsin_nonneg]
        have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
            dist (u ⟨t.1, t.2.le⟩) (q ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
          refine ⟨1, ?_⟩; rintro _ ⟨t, rfl⟩
          have ht : 0 < t.1 := t.2
          have h1 : dist (u ⟨t.1, ht.le⟩) o = t.1 := ray_dist_base u ⟨t.1, ht.le⟩
          have h2 : dist o (q ⟨t.1, ht.le⟩) = t.1 := by rw [dist_comm]; exact ray_dist_base q ⟨t.1, ht.le⟩
          exact (div_le_one (by linarith)).mpr (by linarith [dist_triangle (u ⟨t.1, ht.le⟩) o (q ⟨t.1, ht.le⟩)])
        exact le_ciSup_of_le hbdd ⟨1, zero_lt_one⟩ (div_nonneg dist_nonneg (by norm_num))
      have h2 : titsAngle u q / 2 ≤ Real.pi / 2 := by
        unfold titsAngle
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.arcsin_le_pi_div_two _
      exact Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
    have hC_nn : 0 ≤ max C 0 := le_max_right C 0
    have hlim_l : Filter.Tendsto
        (fun n : ℕ => (dist (ρ s) (u (n : NNReal)) - (n : ℝ)) *
          ((dist (ρ s) (u (n : NNReal)) + (n : ℝ)) / (2 * (n : ℝ))))
        Filter.atTop (nhds (busemannRay o u (ρ s))) := by
      have hb := busemann_tendsto_nat u (ρ s)
      have hrat : Filter.Tendsto
          (fun n : ℕ => (dist (ρ s) (u (n : NNReal)) + (n : ℝ)) / (2 * (n : ℝ)))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => 1 + (dist (ρ s) (u (n : NNReal)) - (n : ℝ)) / (2 * (n : ℝ)))
            Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (hb.div_atTop (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop))
        have hev : (fun n : ℕ => (dist (ρ s) (u (n : NNReal)) + (n : ℝ)) / (2 * (n : ℝ))) =ᶠ[Filter.atTop]
            fun n : ℕ => 1 + (dist (ρ s) (u (n : NNReal)) - (n : ℝ)) / (2 * (n : ℝ)) := by
          rw [Filter.EventuallyEq, Filter.eventually_atTop]
          refine ⟨1, fun n hn => ?_⟩
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]; ring
        simpa using h1.congr' hev.symm
      simpa using hb.mul hrat
    have hlim_r : Filter.Tendsto
        (fun n : ℕ =>
          ((dist x (u (n : NNReal)) - (n : ℝ)) * ((dist x (u (n : NNReal)) + (n : ℝ)) / (2 * (n : ℝ)))) -
          (s : ℝ) / 2 * (dist x (u (n : NNReal)) / (n : ℝ)) ^ 2 +
          (s : ℝ) ^ 2 / (2 * (n : ℝ)) - (s : ℝ) / 2 +
          (s : ℝ) / 2 * (2 * S₀ + max C 0 / (n : ℝ)) ^ 2)
        Filter.atTop (nhds (busemannRay o u x - (s : ℝ) * Real.cos (titsAngle u q))) := by
      have hb := busemann_tendsto_nat u x
      have hrat1 : Filter.Tendsto
          (fun n : ℕ => (dist x (u (n : NNReal)) + (n : ℝ)) / (2 * (n : ℝ)))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => 1 + (dist x (u (n : NNReal)) - (n : ℝ)) / (2 * (n : ℝ)))
            Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (hb.div_atTop (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop))
        have hev : (fun n : ℕ => (dist x (u (n : NNReal)) + (n : ℝ)) / (2 * (n : ℝ))) =ᶠ[Filter.atTop]
            fun n : ℕ => 1 + (dist x (u (n : NNReal)) - (n : ℝ)) / (2 * (n : ℝ)) := by
          rw [Filter.EventuallyEq, Filter.eventually_atTop]
          refine ⟨1, fun n hn => ?_⟩
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]; ring
        simpa using h1.congr' hev.symm
      have hrat2 : Filter.Tendsto (fun n : ℕ => dist x (u (n : NNReal)) / (n : ℝ))
          Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => 1 + (dist x (u (n : NNReal)) - (n : ℝ)) / (n : ℝ))
            Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (hb.div_atTop tendsto_natCast_atTop_atTop)
        have hev : (fun n : ℕ => dist x (u (n : NNReal)) / (n : ℝ)) =ᶠ[Filter.atTop]
            fun n : ℕ => 1 + (dist x (u (n : NNReal)) - (n : ℝ)) / (n : ℝ) := by
          rw [Filter.EventuallyEq, Filter.eventually_atTop]
          refine ⟨1, fun n hn => ?_⟩
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]; ring
        simpa using h1.congr' hev.symm
      have h0a : Filter.Tendsto (fun n : ℕ => (s : ℝ) ^ 2 / (2 * (n : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
      have h0b : Filter.Tendsto (fun n : ℕ => max C 0 / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hcomb := ((((hb.mul hrat1).sub ((hrat2.pow 2).const_mul ((s : ℝ) / 2))).add h0a).sub
        (tendsto_const_nhds (x := (s : ℝ) / 2))).add
        ((((tendsto_const_nhds (x := 2 * S₀)).add h0b).pow 2).const_mul ((s : ℝ) / 2))
      have hcos : Real.cos (titsAngle u q) = 1 - 2 * S₀ ^ 2 := by
        have h2 : titsAngle u q = 2 * (titsAngle u q / 2) := by ring
        rw [h2, Real.cos_two_mul']
        have := Real.sin_sq_add_cos_sq (titsAngle u q / 2)
        dsimp only [S₀]; linarith
      convert hcomb using 1
      congr 1; rw [hcos]; ring
    refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨⌈(s : ℝ)⌉₊ + 1, fun n hn => ?_⟩
    have hn_gt : (s : ℝ) < (n : ℝ) := by
      have h1 : (s : ℝ) ≤ (⌈(s : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(s : ℝ)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hs_pos hn_gt
    obtain ⟨γ, hγ⟩ := hY.1 x (u (n : NNReal))
    let η : ℝ → Y := fun r => ρ (Real.toNNReal (r * (n : ℝ)))
    have hdx_ρn : dist x (ρ (n : NNReal)) = (n : ℝ) := by
      rw [dist_comm]; simpa using ray_dist_base ρ (n : NNReal)
    have hη : IsGeodesicSegment x (ρ (n : NNReal)) η := by
      refine ⟨by simp [η, ρ.map_zero'], ?_, fun a ha b hb => ?_⟩
      · change ρ (Real.toNNReal (1 * (n : ℝ))) = ρ (n : NNReal)
        congr 1; ext; simp
      · change dist (ρ (Real.toNNReal (a * (n : ℝ)))) (ρ (Real.toNNReal (b * (n : ℝ)))) =
          |a - b| * dist x (ρ (n : NNReal))
        rw [ρ.dist_eq, hdx_ρn, Real.coe_toNNReal _ (mul_nonneg ha.1 hn_pos.le),
          Real.coe_toNNReal _ (mul_nonneg hb.1 hn_pos.le), ← sub_mul, abs_mul, abs_of_pos hn_pos]
    have hv_in : (s : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs_pos.le hn_pos.le, (div_le_one hn_pos).mpr hn_gt.le⟩
    have hcat := hY.2 x (u (n : NNReal)) (ρ (n : NNReal)) γ η hγ hη 1 ⟨zero_le_one, le_rfl⟩ ((s : ℝ) / (n : ℝ)) hv_in
    have hηs : η ((s : ℝ) / (n : ℝ)) = ρ s := by
      change ρ (Real.toNNReal ((s : ℝ) / (n : ℝ) * (n : ℝ))) = ρ s
      rw [div_mul_cancel₀ _ hn_pos.ne', Real.toNNReal_coe]
    rw [hγ.2.1, hηs, hdx_ρn, dist_comm (u (n : NNReal)) (ρ s)] at hcat
    have hd_uρ : dist (u (n : NNReal)) (ρ (n : NNReal)) ≤ 2 * (n : ℝ) * S₀ + max C 0 := by
      have h1 := dist_rays_le_two_mul_sin_half_titsAngle u q (n : NNReal)
      rw [NNReal.coe_natCast] at h1
      have h2 : dist (q (n : NNReal)) (ρ (n : NNReal)) ≤ max C 0 := by
        rw [dist_comm]; exact le_trans (hC (n : NNReal)) (le_max_left _ _)
      linarith [dist_triangle (u (n : NNReal)) (q (n : NNReal)) (ρ (n : NNReal))]
    have hd_uρ_sq : dist (u (n : NNReal)) (ρ (n : NNReal)) ^ 2 ≤
        (2 * (n : ℝ) * S₀ + max C 0) ^ 2 := by
      nlinarith [dist_nonneg (x := u (n : NNReal)) (y := ρ (n : NNReal)),
        show 0 ≤ 2 * (n : ℝ) * S₀ + max C 0 by positivity]
    have h2n_pos : 0 < 2 * (n : ℝ) := by linarith
    have hcat2 : dist (ρ s) (u (n : NNReal)) ^ 2 - (n : ℝ) ^ 2 ≤
        (1 - (s : ℝ) / (n : ℝ)) * dist x (u (n : NNReal)) ^ 2 - (n : ℝ) ^ 2 +
        (((s : ℝ) / (n : ℝ)) ^ 2 - (s : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 +
        (s : ℝ) / (n : ℝ) * (2 * (n : ℝ) * S₀ + max C 0) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hd_uρ_sq hv_in.1
      linarith
    have hdiv := div_le_div_of_nonneg_right hcat2 h2n_pos.le
    have hlhs : (dist (ρ s) (u (n : NNReal)) ^ 2 - (n : ℝ) ^ 2) / (2 * (n : ℝ)) =
        (dist (ρ s) (u (n : NNReal)) - (n : ℝ)) *
        ((dist (ρ s) (u (n : NNReal)) + (n : ℝ)) / (2 * (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    have hrhs : ((1 - (s : ℝ) / (n : ℝ)) * dist x (u (n : NNReal)) ^ 2 - (n : ℝ) ^ 2 +
        (((s : ℝ) / (n : ℝ)) ^ 2 - (s : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 +
        (s : ℝ) / (n : ℝ) * (2 * (n : ℝ) * S₀ + max C 0) ^ 2) / (2 * (n : ℝ)) =
        ((dist x (u (n : NNReal)) - (n : ℝ)) * ((dist x (u (n : NNReal)) + (n : ℝ)) / (2 * (n : ℝ)))) -
        (s : ℝ) / 2 * (dist x (u (n : NNReal)) / (n : ℝ)) ^ 2 +
        (s : ℝ) ^ 2 / (2 * (n : ℝ)) - (s : ℝ) / 2 +
        (s : ℝ) / 2 * (2 * S₀ + max C 0 / (n : ℝ)) ^ 2 := by
      field_simp [hn_pos.ne']; ring
    rw [hlhs, hrhs] at hdiv
    exact hdiv

/-- If `b_q(w(s)) ≤ 0` along the entire geodesic ray `w : GeodesicRay o`, then `∠_T(w, q) ≤ π / 2`. -/
theorem titsAngle_le_pi_div_two_of_busemann_nonpos {Y : Type*} [MetricSpace Y] {o : Y}
    (hY : IsCAT0 Y) (w q : GeodesicRay o)
    (hbn : ∀ s : NNReal, busemannRay o q (w s) ≤ 0) :
    titsAngle w q ≤ Real.pi / 2 := by
  have hrat_le : ∀ t : Set.Ioi (0 : ℝ),
      dist (w ⟨t.1, t.2.le⟩) (q ⟨t.1, t.2.le⟩) / (2 * t.1) ≤ Real.sin (Real.pi / 4) := by
    intro t
    have ht : 0 < t.1 := t.2
    let s : NNReal := ⟨t.1, ht.le⟩
    have hds : dist o (w s) = t.1 := by rw [dist_comm]; exact ray_dist_base w s
    have hlim_r : Filter.Tendsto
        (fun n : ℕ => t.1 ^ 2 / (n : ℝ) +
          (dist (w s) (q (n : NNReal)) - (n : ℝ)) * ((dist (w s) (q (n : NNReal)) + (n : ℝ)) / (n : ℝ)))
        Filter.atTop (nhds (2 * busemannRay o q (w s))) := by
      have h0 : Filter.Tendsto (fun n : ℕ => t.1 ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hb := busemann_tendsto_nat q (w s)
      have hrat : Filter.Tendsto
          (fun n : ℕ => (dist (w s) (q (n : NNReal)) + (n : ℝ)) / (n : ℝ))
          Filter.atTop (nhds 2) := by
        have h1 : Filter.Tendsto (fun n : ℕ => 2 + (dist (w s) (q (n : NNReal)) - (n : ℝ)) / (n : ℝ))
            Filter.atTop (nhds (2 + 0)) :=
          tendsto_const_nhds.add (hb.div_atTop tendsto_natCast_atTop_atTop)
        have hev : (fun n : ℕ => (dist (w s) (q (n : NNReal)) + (n : ℝ)) / (n : ℝ)) =ᶠ[Filter.atTop]
            fun n : ℕ => 2 + (dist (w s) (q (n : NNReal)) - (n : ℝ)) / (n : ℝ) := by
          rw [Filter.EventuallyEq, Filter.eventually_atTop]
          refine ⟨1, fun n hn => ?_⟩
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]; ring
        simpa using h1.congr' hev.symm
      convert h0.add (hb.mul hrat) using 1; congr 1; ring
    have hsq_le : dist (w s) (q s) ^ 2 / t.1 - 2 * t.1 ≤ 2 * busemannRay o q (w s) := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_r ?_
      rw [Filter.EventuallyLE, Filter.eventually_atTop]
      refine ⟨⌈t.1⌉₊ + 1, fun n hn => ?_⟩
      have hn_gt : t.1 < (n : ℝ) := by
        have h1 : t.1 ≤ (⌈t.1⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈t.1⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans ht hn_gt
      obtain ⟨η, hη⟩ := hY.1 o (w s)
      let γ : ℝ → Y := fun r => q (Real.toNNReal (r * (n : ℝ)))
      have hdo_qn : dist o (q (n : NNReal)) = (n : ℝ) := by
        rw [dist_comm]; simpa using ray_dist_base q (n : NNReal)
      have hγ : IsGeodesicSegment o (q (n : NNReal)) γ := by
        refine ⟨by simp [γ, q.map_zero'], ?_, fun a ha b hb => ?_⟩
        · change q (Real.toNNReal (1 * (n : ℝ))) = q (n : NNReal)
          congr 1; ext; simp
        · change dist (q (Real.toNNReal (a * (n : ℝ)))) (q (Real.toNNReal (b * (n : ℝ)))) =
            |a - b| * dist o (q (n : NNReal))
          rw [q.dist_eq, hdo_qn, Real.coe_toNNReal _ (mul_nonneg ha.1 hn_pos.le),
            Real.coe_toNNReal _ (mul_nonneg hb.1 hn_pos.le), ← sub_mul, abs_mul, abs_of_pos hn_pos]
      have hu_in : t.1 / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.le hn_pos.le, (div_le_one hn_pos).mpr hn_gt.le⟩
      have hcat := hY.2 o (q (n : NNReal)) (w s) γ η hγ hη (t.1 / (n : ℝ)) hu_in 1 ⟨zero_le_one, le_rfl⟩
      have hγs : γ (t.1 / (n : ℝ)) = q s := by
        change q (Real.toNNReal (t.1 / (n : ℝ) * (n : ℝ))) = q s
        rw [div_mul_cancel₀ _ hn_pos.ne']
        exact congrArg q (Subtype.ext (Real.coe_toNNReal t.1 ht.le))
      rw [hγs, hη.2.1, hdo_qn, hds, dist_comm (q s) (w s), dist_comm (q (n : NNReal)) (w s)] at hcat
      have hdiv := div_le_div_of_nonneg_right hcat ht.le
      have hrewrite : ((((t.1 / (n : ℝ)) ^ 2 - t.1 / (n : ℝ) * 1) * (n : ℝ) ^ 2 +
          (1 ^ 2 - t.1 / (n : ℝ) * 1) * t.1 ^ 2 +
          t.1 / (n : ℝ) * 1 * dist (w s) (q (n : NNReal)) ^ 2) / t.1) - 2 * t.1 =
          -(t.1 ^ 2 / (n : ℝ)) +
          (dist (w s) (q (n : NNReal)) - (n : ℝ)) * ((dist (w s) (q (n : NNReal)) + (n : ℝ)) / (n : ℝ)) := by
        field_simp [ht.ne', hn_pos.ne']; ring
      have hpos_term : 0 ≤ t.1 ^ 2 / (n : ℝ) := by positivity
      linarith
    have hdist_sq : dist (w s) (q s) ^ 2 ≤ 2 * t.1 ^ 2 := by
      have h1 : dist (w s) (q s) ^ 2 / t.1 ≤ 2 * t.1 := by linarith [hbn s]
      have h2 := (div_le_iff₀ ht).mp h1
      linarith
    have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hrat_sq : (dist (w s) (q s) / (2 * t.1)) ^ 2 ≤ Real.sin (Real.pi / 4) ^ 2 := by
      rw [hsin_sq, div_pow]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    nlinarith [div_nonneg (dist_nonneg (x := w s) (y := q s)) (show (0 : ℝ) ≤ 2 * t.1 by linarith),
      show 0 ≤ Real.sin (Real.pi / 4) by rw [Real.sin_pi_div_four]; positivity]
  unfold titsAngle
  have hsup_le : (⨆ t : Set.Ioi (0 : ℝ),
      dist (w ⟨t.1, t.2.le⟩) (q ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.sin (Real.pi / 4) :=
    ciSup_le hrat_le
  have harc := Real.arcsin_le_arcsin hsup_le
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at harc
  linarith

/-- Nearest-point projection of `o` onto a nonempty closed subset `C` of a proper metric space. -/
theorem exists_nearest_point_in_closed {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (o : Y) (C : Set Y) (hC_closed : IsClosed C) (hC_ne : C.Nonempty) :
    ∃ z ∈ C, ∀ y ∈ C, dist o z ≤ dist o y := by
  obtain ⟨y₀, hy₀⟩ := hC_ne
  let K : Set Y := C ∩ Metric.closedBall o (dist o y₀)
  have hK_comp : IsCompact K := (isCompact_closedBall o (dist o y₀)).inter_left hC_closed
  have hK_ne : K.Nonempty := ⟨y₀, hy₀, Metric.mem_closedBall.mpr (by rw [dist_comm])⟩
  obtain ⟨z, hzK, hzmin⟩ := hK_comp.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
  refine ⟨z, hzK.1, fun y hy => ?_⟩
  by_cases hyK : dist o y ≤ dist o y₀
  · exact hzmin ⟨hy, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hyK)⟩
  · push Not at hyK
    have hz_le : dist o z ≤ dist o y₀ := by
      have := Metric.mem_closedBall.mp hzK.2; rwa [dist_comm] at this
    linarith

/-- CAT(0) obtuse-angle inequality for nearest-point projection onto a closed convex set:
`d(o, z)² + d(z, y)² ≤ d(o, y)²` for all `y ∈ C`. -/
theorem nearest_proj_sq_add_le {Y : Type*} [MetricSpace Y] {o : Y}
    (hY : IsCAT0 Y) {C : Set Y} (hC_conv : IsClosedConvex C)
    {z : Y} (hz : z ∈ C) (hmin : ∀ y ∈ C, dist o z ≤ dist o y)
    {y : Y} (hy : y ∈ C) :
    dist o z ^ 2 + dist z y ^ 2 ≤ dist o y ^ 2 := by
  obtain ⟨γ, hγ⟩ := hY.1 z y
  obtain ⟨η, hη⟩ := hY.1 z o
  have hlim : Filter.Tendsto
      (fun n : ℕ => dist o y ^ 2 - dist o z ^ 2 - (1 - 1 / ((n : ℝ) + 1)) * dist z y ^ 2)
      Filter.atTop (nhds (dist o y ^ 2 - dist o z ^ 2 - dist z y ^ 2)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := tendsto_const_nhds (x := dist o y ^ 2 - dist o z ^ 2) |>.sub
      ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).mul (tendsto_const_nhds (x := dist z y ^ 2)))
    convert h1 using 1; congr 1; ring
  have hge0 : 0 ≤ dist o y ^ 2 - dist o z ^ 2 - dist z y ^ 2 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall fun n => ?_)
    let u : ℝ := 1 / ((n : ℝ) + 1)
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hu_le1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hγu_C : γ u ∈ C := hC_conv.2 z hz y hy γ hγ u ⟨hu_pos.le, hu_le1⟩
    have hge : dist o z ^ 2 ≤ dist o (γ u) ^ 2 := by
      have := hmin (γ u) hγu_C; nlinarith [dist_nonneg (x := o) (y := z)]
    have hcat := hY.2 z y o γ η hγ hη u ⟨hu_pos.le, hu_le1⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [hη.2.1, dist_comm (γ u) o, dist_comm z o, dist_comm y o] at hcat
    have hdiff : 0 ≤ u * (dist o y ^ 2 - dist o z ^ 2 - (1 - u) * dist z y ^ 2) := by
      nlinarith
    exact nonneg_of_mul_nonneg_right hdiff hu_pos
  linarith

/-- If `z` is the nearest point to `o` in a closed convex set `C`, and the asymptotic ray `ρ`
from `z` toward `q` (produced by `exists_ray_from_asymptotic`) satisfies `ρ 1 ∈ C`, then
`b_q(z) ≤ 0`. -/
theorem nearest_proj_busemann_nonpos {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
    (hY : IsCAT0 Y) {C : Set Y} (hC_conv : IsClosedConvex C)
    {z : Y} (hz : z ∈ C) (hmin : ∀ y ∈ C, dist o z ≤ dist o y)
    (q : GeodesicRay o)
    (hray_in : ∀ (ρ : GeodesicRay z), (∀ t : NNReal, dist (ρ t) (q t) ≤ dist z o) → ρ 1 ∈ C) :
    busemannRay o q z ≤ 0 := by
  obtain ⟨ρ, ψ, γ, hψ_mono, hγ, hρ_asymp, hρ_lim⟩ := exists_ray_from_asymptotic hY z q
  have hρ1_C : ρ 1 ∈ C := hray_in ρ hρ_asymp
  have hobt := nearest_proj_sq_add_le hY hC_conv hz hmin hρ1_C
  have hd_zρ1 : dist z (ρ 1) = 1 := by
    rw [dist_comm]; simpa using ray_dist_base ρ 1
  rw [hd_zρ1, one_pow] at hobt
  let L : ℕ → ℝ := fun n => dist z (q (n : NNReal))
  have hL_ge : ∀ n : ℕ, (n : ℝ) - dist z o ≤ L n := fun n => by
    have hbase : dist o (q (n : NNReal)) = (n : ℝ) := by
      rw [dist_comm]; simpa using ray_dist_base q (n : NNReal)
    have htri := dist_triangle o z (q (n : NNReal))
    rw [dist_comm o z] at htri
    dsimp only [L]; linarith
  have hL_top : Filter.Tendsto (fun k => L (ψ k)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun k => ((ψ k : ℕ) : ℝ) - dist z o) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hψ_mono.tendsto_atTop)
        tendsto_const_nhds
    exact Filter.tendsto_atTop_mono (fun k => hL_ge (ψ k)) h1
  have hlim_l : Filter.Tendsto
      (fun k => dist o (γ (ψ k) (min 1 ((1 : ℝ) / max 1 (L (ψ k))))) ^ 2)
      Filter.atTop (nhds (dist o (ρ 1) ^ 2)) :=
    ((tendsto_const_nhds.dist (hρ_lim 1)).pow 2)
  have hb_sub : Filter.Tendsto (fun k => L (ψ k) - ((ψ k : ℕ) : ℝ)) Filter.atTop
      (nhds (busemannRay o q z)) :=
    (busemann_tendsto_nat q z).comp hψ_mono.tendsto_atTop
  have hlim_r : Filter.Tendsto
      (fun k => dist o z ^ 2 + 1 - dist o z ^ 2 / L (ψ k) -
        (L (ψ k) - ((ψ k : ℕ) : ℝ)) * ((((ψ k : ℕ) : ℝ) + L (ψ k)) / L (ψ k)))
      Filter.atTop (nhds (dist o z ^ 2 + 1 - 2 * busemannRay o q z)) := by
    have h0 : Filter.Tendsto (fun k => dist o z ^ 2 / L (ψ k)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hL_top
    have hrat : Filter.Tendsto (fun k => (((ψ k : ℕ) : ℝ) + L (ψ k)) / L (ψ k))
        Filter.atTop (nhds 2) := by
      have h1 : Filter.Tendsto (fun k => 2 - (L (ψ k) - ((ψ k : ℕ) : ℝ)) / L (ψ k))
          Filter.atTop (nhds (2 - 0)) :=
        tendsto_const_nhds.sub (hb_sub.div_atTop hL_top)
      have hev : (fun k => (((ψ k : ℕ) : ℝ) + L (ψ k)) / L (ψ k)) =ᶠ[Filter.atTop]
          fun k => 2 - (L (ψ k) - ((ψ k : ℕ) : ℝ)) / L (ψ k) := by
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hL_top 1)
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨K, fun k hk => ?_⟩
        have hpos : 0 < L (ψ k) := lt_of_lt_of_le zero_lt_one (hK k hk)
        field_simp [hpos.ne']; ring
      simpa using h1.congr' hev.symm
    convert ((tendsto_const_nhds.sub h0).sub (hb_sub.mul hrat)) using 1; congr 1; ring
  have hineq : dist o (ρ 1) ^ 2 ≤ dist o z ^ 2 + 1 - 2 * busemannRay o q z := by
    refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hL_top 1)
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have hL1 : 1 ≤ L (ψ k) := hK k hk
    have hLpos : 0 < L (ψ k) := lt_of_lt_of_le zero_lt_one hL1
    obtain ⟨η, hη⟩ := hY.1 z o
    have hdo_q : dist o (q (ψ k : NNReal)) = ((ψ k : ℕ) : ℝ) := by
      rw [dist_comm]; simpa using ray_dist_base q (ψ k : NNReal)
    have hv_in : 1 / L (ψ k) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hLpos).mpr hL1⟩
    have hcat := hY.2 z o (q (ψ k : NNReal)) η (γ (ψ k)) hη (hγ (ψ k))
      1 ⟨zero_le_one, le_rfl⟩ (1 / L (ψ k)) hv_in
    rw [hη.2.1, hdo_q, dist_comm z o] at hcat
    change dist o (γ (ψ k) (min 1 (1 / max 1 (L (ψ k))))) ^ 2 ≤ _
    rw [max_eq_right hL1, min_eq_right hv_in.2]
    have halg : (1 ^ 2 - 1 * (1 / L (ψ k))) * dist o z ^ 2 +
        ((1 / L (ψ k)) ^ 2 - 1 * (1 / L (ψ k))) * L (ψ k) ^ 2 +
        1 * (1 / L (ψ k)) * ((ψ k : ℕ) : ℝ) ^ 2 =
        dist o z ^ 2 + 1 - dist o z ^ 2 / L (ψ k) -
        (L (ψ k) - ((ψ k : ℕ) : ℝ)) * ((((ψ k : ℕ) : ℝ) + L (ψ k)) / L (ψ k)) := by
      field_simp [hLpos.ne']; ring
    dsimp only [L] at halg ⊢
    linarith
  linarith

/-! ### Closedness of Compact-Ball Geodesic-Line Loci `A_k` -/

/-- If a geodesic ray `ξ : GeodesicRay o` stays at bounded distance from the positive half of
a geodesic line `σ : ℝ → Y`, then in a CAT(0) space `d(ξ t, σ t) ≤ d(o, σ 0)` for all `t`. -/
lemma dist_ray_line_le_base {Y : Type*} [MetricSpace Y] {o : Y}
    (hY : IsCAT0 Y) {ξ : GeodesicRay o} {σ : ℝ → Y}
    (hσ : IsGeodesicLine σ) (hbdd : ∃ B : ℝ, ∀ t : NNReal, dist (ξ t) (σ t) ≤ B)
    (t : NNReal) :
    dist (ξ t) (σ t) ≤ dist o (σ 0) := by
  obtain ⟨B, hB⟩ := hbdd
  have hlim_r : Filter.Tendsto (fun n : ℕ => dist o (σ 0) + (t : ℝ) * max B 0 / (n : ℝ))
      Filter.atTop (nhds (dist o (σ 0))) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (t : ℝ) * max B 0 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_r ?_
  rw [Filter.EventuallyLE, Filter.eventually_atTop]
  refine ⟨⌈(t : ℝ)⌉₊ + 1, fun n hn => ?_⟩
  have hn_gt : (t : ℝ) < (n : ℝ) := by
    have h1 : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(t : ℝ)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt t.2 hn_gt
  let γ₁ : ℝ → Y := fun s => ξ (Real.toNNReal (s * (n : ℝ)))
  let γ₂ : ℝ → Y := fun s => σ (s * (n : ℝ))
  have hdo_n : dist o (ξ (n : NNReal)) = (n : ℝ) := by
    rw [dist_comm]; simpa using ray_dist_base ξ (n : NNReal)
  have hγ₁ : IsGeodesicSegment o (ξ (n : NNReal)) γ₁ := by
    refine ⟨by simp [γ₁, ξ.map_zero'], ?_, fun a ha b hb => ?_⟩
    · change ξ (Real.toNNReal (1 * (n : ℝ))) = ξ (n : NNReal)
      congr 1; ext; simp
    · change dist (ξ (Real.toNNReal (a * (n : ℝ)))) (ξ (Real.toNNReal (b * (n : ℝ)))) =
        |a - b| * dist o (ξ (n : NNReal))
      rw [ξ.dist_eq, hdo_n, Real.coe_toNNReal _ (mul_nonneg ha.1 hn_pos.le),
        Real.coe_toNNReal _ (mul_nonneg hb.1 hn_pos.le), ← sub_mul, abs_mul, abs_of_pos hn_pos]
  have hγ₂ : IsGeodesicSegment (σ 0) (σ (n : ℝ)) γ₂ := by
    refine ⟨by simp [γ₂], by simp [γ₂], fun a _ b _ => ?_⟩
    change dist (σ (a * (n : ℝ))) (σ (b * (n : ℝ))) = |a - b| * dist (σ 0) (σ (n : ℝ))
    rw [hσ, hσ, zero_sub, abs_neg, abs_of_pos hn_pos, ← sub_mul, abs_mul, abs_of_pos hn_pos]
  have hu_in : (t : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.2 hn_pos.le, (div_le_one hn_pos).mpr hn_gt.le⟩
  have hconv := dist_geodesic_convex hY hγ₁ hγ₂ hu_in
  have h1 : γ₁ ((t : ℝ) / (n : ℝ)) = ξ t := by
    change ξ (Real.toNNReal ((t : ℝ) / (n : ℝ) * (n : ℝ))) = ξ t
    rw [div_mul_cancel₀ _ hn_pos.ne', Real.toNNReal_coe]
  have h2 : γ₂ ((t : ℝ) / (n : ℝ)) = σ (t : ℝ) := by
    change σ ((t : ℝ) / (n : ℝ) * (n : ℝ)) = σ (t : ℝ)
    rw [div_mul_cancel₀ _ hn_pos.ne']
  rw [h1, h2] at hconv
  have hBn : dist (ξ (n : NNReal)) (σ (n : ℝ)) ≤ max B 0 :=
    le_trans (by simpa using hB (n : NNReal)) (le_max_left _ _)
  have hle1 : (1 - (t : ℝ) / (n : ℝ)) * dist o (σ 0) ≤ dist o (σ 0) :=
    mul_le_of_le_one_left dist_nonneg (by linarith [hu_in.1])
  have hle2 : (t : ℝ) / (n : ℝ) * dist (ξ (n : NNReal)) (σ (n : ℝ)) ≤ (t : ℝ) * max B 0 / (n : ℝ) := by
    calc (t : ℝ) / (n : ℝ) * dist (ξ (n : NNReal)) (σ (n : ℝ))
        ≤ (t : ℝ) / (n : ℝ) * max B 0 := mul_le_mul_of_nonneg_left hBn hu_in.1
      _ = (t : ℝ) * max B 0 / (n : ℝ) := by ring
  linarith

/-- In a proper CAT(0) space `Y`, the compact-ball geodesic-line locus `A_k` is closed in
`GeodesicRay o × GeodesicRay o`. -/
theorem isClosed_compact_ball_line_locus {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {o : Y} (hY : IsCAT0 Y) (k : ℕ) :
    IsClosed {pair : GeodesicRay o × GeodesicRay o |
      ∃ σ : ℝ → Y, IsGeodesicLine σ ∧ dist o (σ 0) ≤ k ∧
        (∃ B : ℝ, ∀ t : NNReal, dist (pair.1 t) (σ t) ≤ B) ∧
        (∃ B : ℝ, ∀ t : NNReal, dist (pair.2 t) (σ (-t)) ≤ B)} := by
  let A : Set (GeodesicRay o × GeodesicRay o) := {pair |
    ∃ σ : ℝ → Y, IsGeodesicLine σ ∧ dist o (σ 0) ≤ k ∧
      (∃ B : ℝ, ∀ t : NNReal, dist (pair.1 t) (σ t) ≤ B) ∧
      (∃ B : ℝ, ∀ t : NNReal, dist (pair.2 t) (σ (-t)) ≤ B)}
  rw [← closure_subset_iff_isClosed]
  intro ⟨u, v⟩ huv
  have hex : ∀ m : ℕ, ∃ p : GeodesicRay o × GeodesicRay o, p ∈ A ∧
      (∀ t : NNReal, (t : ℝ) ≤ (m : ℝ) → dist (p.1 t) (u t) < 1 / ((m : ℝ) + 1)) ∧
      (∀ t : NNReal, (t : ℝ) ≤ (m : ℝ) → dist (p.2 t) (v t) < 1 / ((m : ℝ) + 1)) := by
    intro m
    obtain ⟨U₁, hU₁_open, hu_U₁, hU₁_bd⟩ := exists_open_ray_nbhd u m
    obtain ⟨U₂, hU₂_open, hv_U₂, hU₂_bd⟩ := exists_open_ray_nbhd v m
    have hmem := mem_closure_iff.mp huv (U₁ ×ˢ U₂) (hU₁_open.prod hU₂_open) ⟨hu_U₁, hv_U₂⟩
    obtain ⟨p, ⟨hp1, hp2⟩, hpA⟩ := hmem
    exact ⟨p, hpA, hU₁_bd p.1 hp1, hU₂_bd p.2 hp2⟩
  choose p hpA hp1 hp2 using hex
  choose σ hσ_line hσ_0 hσ_pos hσ_neg using hpA
  have hσ_lip : ∀ (m : ℕ) (s₁ s₂ : ℝ), dist (σ m s₁) (σ m s₂) ≤ |s₁ - s₂| :=
    fun m s₁ s₂ => le_of_eq (hσ_line m s₁ s₂)
  have hσ_bdd : ∀ m : ℕ, dist (σ m 0) o ≤ (k : ℝ) := fun m => by
    rw [dist_comm]; exact hσ_0 m
  obtain ⟨ψ, σ₀, hψ_mono, hσ₀_lim, _⟩ := extract_1lip_limit o σ hσ_lip k hσ_bdd
  have hσ₀_line : IsGeodesicLine σ₀ := fun s₁ s₂ => by
    have hd := (hσ₀_lim s₁).dist (hσ₀_lim s₂)
    have heq : ∀ n : ℕ, dist (σ (ψ n) s₁) (σ (ψ n) s₂) = |s₁ - s₂| := fun n => hσ_line (ψ n) s₁ s₂
    simp_rw [heq] at hd
    exact tendsto_nhds_unique hd tendsto_const_nhds
  have hσ₀_0 : dist o (σ₀ 0) ≤ (k : ℝ) := by
    have hd : Filter.Tendsto (fun n => dist o (σ (ψ n) 0)) Filter.atTop (nhds (dist o (σ₀ 0))) :=
      tendsto_const_nhds.dist (hσ₀_lim 0)
    exact isClosed_Iic.mem_of_tendsto hd (Filter.Eventually.of_forall fun n => hσ_0 (ψ n))
  have hp1_tend : ∀ t : NNReal, Filter.Tendsto (fun n => (p (ψ n)).1 t) Filter.atTop (nhds (u t)) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨max N ⌈(t : ℝ)⌉₊, fun n hn => ?_⟩
    have hψ_ge : max N ⌈(t : ℝ)⌉₊ ≤ ψ n := le_trans hn (hψ_mono.id_le n)
    have ht_le : (t : ℝ) ≤ ((ψ n : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hψ_ge)
    have h1 := hp1 (ψ n) t ht_le
    have hinv : 1 / (((ψ n : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left _ _) hψ_ge) 1)
    linarith
  have hp2_tend : ∀ t : NNReal, Filter.Tendsto (fun n => (p (ψ n)).2 t) Filter.atTop (nhds (v t)) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨max N ⌈(t : ℝ)⌉₊, fun n hn => ?_⟩
    have hψ_ge : max N ⌈(t : ℝ)⌉₊ ≤ ψ n := le_trans hn (hψ_mono.id_le n)
    have ht_le : (t : ℝ) ≤ ((ψ n : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hψ_ge)
    have h1 := hp2 (ψ n) t ht_le
    have hinv : 1 / (((ψ n : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left _ _) hψ_ge) 1)
    linarith
  refine ⟨σ₀, hσ₀_line, hσ₀_0, ⟨k, fun t => ?_⟩, ⟨k, fun t => ?_⟩⟩
  · have hd := (hp1_tend t).dist (hσ₀_lim t)
    exact isClosed_Iic.mem_of_tendsto hd (Filter.Eventually.of_forall fun n =>
      le_trans (dist_ray_line_le_base hY (hσ_line (ψ n)) (hσ_pos (ψ n)) t) (hσ_0 (ψ n)))
  · have hd := (hp2_tend t).dist (hσ₀_lim (-t))
    refine isClosed_Iic.mem_of_tendsto hd (Filter.Eventually.of_forall fun n => ?_)
    have hrev : IsGeodesicLine (fun s => σ (ψ n) (-s)) := fun s₁ s₂ => by
      rw [hσ_line (ψ n) (-s₁) (-s₂)]
      have : -s₁ - -s₂ = -(s₁ - s₂) := by ring
      rw [this, abs_neg]
    have hle := dist_ray_line_le_base hY hrev (hσ_neg (ψ n)) t
    have h0 : dist o (σ (ψ n) (-0)) ≤ (k : ℝ) := by rw [neg_zero]; exact hσ_0 (ψ n)
    exact le_trans hle h0

/-! ### Unified Busemann Sublevel Midpoint Extraction (Prop. 2.3 Steps 3–4 / `[STA26, Prop. 2.9]`) -/

/-- If `z ∈ Y` is a global minimum of `f(x) = b_u(x) + b_v(x)`, then the two asymptotic rays
from `z` toward `u` and `v` concatenate into a complete geodesic line through `z` asymptotic
to `u` and `v`. -/
lemma geodesicLine_of_busemann_sum_min {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
    (hY : IsCAT0 Y) (u v : GeodesicRay o) (z : Y)
    (hmin : ∀ y : Y, busemannRay o u z + busemannRay o v z ≤ busemannRay o u y + busemannRay o v y) :
    ∃ σ : ℝ → Y, IsGeodesicLine σ ∧ σ 0 = z ∧
      (∃ B : ℝ, ∀ t : NNReal, dist (u t) (σ t) ≤ B) ∧
      (∃ B : ℝ, ∀ t : NNReal, dist (v t) (σ (-t)) ≤ B) := by
  obtain ⟨ρ₁, _, _, _, _, hρ₁, _⟩ := exists_ray_from_asymptotic hY z u
  obtain ⟨ρ₂, _, _, _, _, hρ₂, _⟩ := exists_ray_from_asymptotic hY z v
  have hu_self : titsAngle u u = 0 := by
    unfold titsAngle
    have h0 : (fun t : Set.Ioi (0 : ℝ) =>
        dist (u ⟨t.1, t.2.le⟩) (u ⟨t.1, t.2.le⟩) / (2 * t.1)) = fun _ => 0 := by
      ext t; simp
    rw [h0, ciSup_const, Real.arcsin_zero, mul_zero]
  have hv_self : titsAngle v v = 0 := by
    unfold titsAngle
    have h0 : (fun t : Set.Ioi (0 : ℝ) =>
        dist (v ⟨t.1, t.2.le⟩) (v ⟨t.1, t.2.le⟩) / (2 * t.1)) = fun _ => 0 := by
      ext t; simp
    rw [h0, ciSup_const, Real.arcsin_zero, mul_zero]
  have hbu1 : ∀ t : NNReal, busemannRay o u (ρ₁ t) ≤ busemannRay o u z - (t : ℝ) := fun t => by
    have h := busemann_slope_le hY u u z ρ₁ hρ₁ t
    rwa [hu_self, Real.cos_zero, mul_one] at h
  have hbv2 : ∀ t : NNReal, busemannRay o v (ρ₂ t) ≤ busemannRay o v z - (t : ℝ) := fun t => by
    have h := busemann_slope_le hY v v z ρ₂ hρ₂ t
    rwa [hv_self, Real.cos_zero, mul_one] at h
  have hbv1 : ∀ t : NNReal, busemannRay o v z + (t : ℝ) ≤ busemannRay o v (ρ₁ t) := fun t => by
    have hm := hmin (ρ₁ t)
    linarith [hbu1 t]
  have hdist12 : ∀ s t : NNReal, dist (ρ₁ s) (ρ₂ t) = (s : ℝ) + (t : ℝ) := fun s t => by
    have hup : dist (ρ₁ s) (ρ₂ t) ≤ (s : ℝ) + (t : ℝ) := by
      have h1 : dist (ρ₁ s) z = (s : ℝ) := ray_dist_base ρ₁ s
      have h2 : dist z (ρ₂ t) = (t : ℝ) := by rw [dist_comm]; exact ray_dist_base ρ₂ t
      linarith [dist_triangle (ρ₁ s) z (ρ₂ t)]
    have hlo : (s : ℝ) + (t : ℝ) ≤ dist (ρ₁ s) (ρ₂ t) := by
      have hlip := (abs_le.mp (busemann_lipschitz v (ρ₁ s) (ρ₂ t))).2
      linarith [hbv1 s, hbv2 t]
    exact le_antisymm hup hlo
  let σ : ℝ → Y := fun s => if h : 0 ≤ s then ρ₁ (⟨s, h⟩ : NNReal) else ρ₂ (⟨-s, by linarith⟩ : NNReal)
  refine ⟨σ, fun s₁ s₂ => ?_, ?_, ⟨dist z o, fun t => ?_⟩, ⟨dist z o, fun t => ?_⟩⟩
  · by_cases h1 : 0 ≤ s₁ <;> by_cases h2 : 0 ≤ s₂
    · simp only [σ, h1, h2, ↓reduceDIte]; exact ρ₁.dist_eq ⟨s₁, h1⟩ ⟨s₂, h2⟩
    · simp only [σ, h1, h2, ↓reduceDIte]
      rw [hdist12 ⟨s₁, h1⟩ ⟨-s₂, by linarith⟩]
      change s₁ + (-s₂) = |s₁ - s₂|
      rw [abs_of_nonneg (by linarith)]; ring
    · simp only [σ, h1, h2, ↓reduceDIte]
      rw [dist_comm, hdist12 ⟨s₂, h2⟩ ⟨-s₁, by linarith⟩]
      change s₂ + (-s₁) = |s₁ - s₂|
      rw [abs_of_nonpos (by linarith)]; ring
    · simp only [σ, h1, h2, ↓reduceDIte]
      rw [ρ₂.dist_eq ⟨-s₁, by linarith⟩ ⟨-s₂, by linarith⟩]
      change |-s₁ - (-s₂)| = |s₁ - s₂|
      rw [show -s₁ - -s₂ = -(s₁ - s₂) by ring, abs_neg]
  · dsimp only [σ]; simp only [le_rfl, ↓reduceDIte]; exact ρ₁.map_zero'
  · dsimp only [σ]
    have htnn : (0 : ℝ) ≤ (t : ℝ) := t.2
    simp only [htnn, ↓reduceDIte]
    rw [dist_comm]
    have heq : (⟨(t : ℝ), htnn⟩ : NNReal) = t := Subtype.ext rfl
    rw [heq]; exact hρ₁ t
  · by_cases ht0 : (t : ℝ) = 0
    · have ht : t = 0 := NNReal.eq ht0
      subst ht
      have hσ0 : σ 0 = z := by dsimp only [σ]; simp only [le_rfl, ↓reduceDIte]; exact ρ₁.map_zero'
      change dist (v 0) (σ (-0)) ≤ dist z o
      rw [neg_zero, hσ0, v.map_zero', dist_comm]
    · have hneg : ¬ (0 : ℝ) ≤ -(t : ℝ) := by
        have : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht0); linarith
      dsimp only [σ]
      simp only [hneg, ↓reduceDIte]
      rw [dist_comm]
      have heq : (⟨-(-(t : ℝ)), by linarith⟩ : NNReal) = t := Subtype.ext (neg_neg _)
      rw [heq]; exact hρ₂ t

/-- Subsequence extraction for a sequence of geodesic rays starting at `o` in a proper space. -/
private lemma extract_ray_subseq {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
    (qn : ℕ → GeodesicRay o) :
    ∃ (φ : ℕ → ℕ) (q : GeodesicRay o),
      StrictMono φ ∧
      (∀ t : NNReal, Filter.Tendsto (fun m => qn (φ m) t) Filter.atTop (nhds (q t))) ∧
      Filter.Tendsto (fun m => qn (φ m)) Filter.atTop (nhds q) := by
  let Qfn : ℕ → ℝ → Y := fun n s => qn n (Real.toNNReal s)
  have hQ_lip : ∀ (n : ℕ) (s₁ s₂ : ℝ), dist (Qfn n s₁) (Qfn n s₂) ≤ |s₁ - s₂| := fun n s₁ s₂ => by
    dsimp only [Qfn]
    rw [(qn n).dist_eq]
    rcases le_total 0 s₁ with h1 | h1 <;> rcases le_total 0 s₂ with h2 | h2
    · rw [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
    · rw [Real.coe_toNNReal _ h1, Real.toNNReal_of_nonpos h2, NNReal.coe_zero, sub_zero,
        abs_of_nonneg h1, abs_of_nonneg (by linarith)]; linarith
    · rw [Real.toNNReal_of_nonpos h1, Real.coe_toNNReal _ h2, NNReal.coe_zero, zero_sub,
        abs_neg, abs_of_nonneg h2, abs_of_nonpos (by linarith)]; linarith
    · rw [Real.toNNReal_of_nonpos h1, Real.toNNReal_of_nonpos h2, sub_self, abs_zero]
      exact abs_nonneg _
  have hQ_bdd : ∀ n : ℕ, dist (Qfn n 0) o ≤ 0 := fun n => by
    dsimp only [Qfn]; rw [Real.toNNReal_zero, (qn n).map_zero', dist_self]
  obtain ⟨φ, q_fn, hφ_mono, hq_lim, _⟩ := extract_1lip_limit o Qfn hQ_lip 0 hQ_bdd
  have hq0 : q_fn 0 = o := by
    have h0 : Filter.Tendsto (fun m => Qfn (φ m) 0) Filter.atTop (nhds o) := by
      simp only [Qfn, Real.toNNReal_zero, (qn _).map_zero']; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hq_lim 0) h0
  have hq_dist : ∀ s t : NNReal, dist (q_fn s) (q_fn t) = |(s : ℝ) - (t : ℝ)| := fun s t => by
    have hd := (hq_lim s).dist (hq_lim t)
    have heq : ∀ m : ℕ, dist (Qfn (φ m) s) (Qfn (φ m) t) = |(s : ℝ) - (t : ℝ)| := fun m => by
      dsimp only [Qfn]; rw [Real.toNNReal_coe, Real.toNNReal_coe, (qn (φ m)).dist_eq]
    simp_rw [heq] at hd
    exact tendsto_nhds_unique hd tendsto_const_nhds
  let q : GeodesicRay o := ⟨fun t => q_fn t, hq0, hq_dist⟩
  have hq_pt : ∀ t : NNReal, Filter.Tendsto (fun m => qn (φ m) t) Filter.atTop (nhds (q t)) := fun t => by
    have h := hq_lim (t : ℝ)
    simpa only [Qfn, Real.toNNReal_coe] using h
  exact ⟨φ, q, hφ_mono, hq_pt, tendsto_geodesicRay_of_pointwise hq_pt⟩

/-- Proved Proposition 2.3 Steps 3–4 (`[STA26, Prop. 2.9]` + `[CM15, Lem. 2.8]`) in arbitrary
flat rank: given compact `M ⊆ S ⊆ ∂Y` where antipodal pairs are dense in `S × S`, every pair
realizes all angles via `S` and `M`, `titsAngle` satisfies the triangle inequality on `S`,
and every compact-ball line locus `A_k` has empty interior in `S × S`, every antipodal pair
`(p, ζ) ∈ S × S` admits a limit midpoint `w : GeodesicRay o` with `∠_T(w, p) ≤ π/2`,
`∠_T(w, ζ) ≤ π/2`, and hemisphere-bounded angle witnesses `q_r` for all `r ∈ [0, π]` (in `S`)
and `r ∈ [π - θ_M, θ_M]` (in `M`). -/
theorem midpoint_from_empty_interior {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}
    (hY : IsCAT0 Y) (S M : Set (GeodesicRay o)) (thetaM : ℝ)
    (hS_comp : IsCompact S) (hM_comp : IsCompact M)
    (hM_sub_S : M ⊆ S)
    (htri_S : ∀ u ∈ S, ∀ v ∈ S, ∀ q ∈ S, titsAngle u v ≤ titsAngle u q + titsAngle q v)
    (hdense_ant : S ×ˢ S ⊆ closure {p : GeodesicRay o × GeodesicRay o |
      p.1 ∈ S ∧ p.2 ∈ S ∧ titsAngle p.1 p.2 = Real.pi})
    (hreal_M : ∀ u ∈ S, ∀ v ∈ S, ∀ r ∈ Set.Icc (Real.pi - thetaM) thetaM,
      ∃ q ∈ M, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r)
    (hreal_S : ∀ u ∈ S, ∀ v ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
      ∃ q ∈ S, titsAngle u q ≤ r ∧ titsAngle q v ≤ Real.pi - r)
    (hAk_empty : ∀ (k : ℕ), interior ({pair : S ×ˢ S |
      ∃ σ : ℝ → Y, IsGeodesicLine σ ∧ dist o (σ 0) ≤ k ∧
        (∃ B : ℝ, ∀ t : NNReal, dist (pair.1.1 t) (σ t) ≤ B) ∧
        (∃ B : ℝ, ∀ t : NNReal, dist (pair.1.2 t) (σ (-t)) ≤ B)}) = ∅)
    (p ζ : GeodesicRay o) (hp : p ∈ S) (hζ : ζ ∈ S) (hant : titsAngle p ζ = Real.pi) :
    ∃ w : GeodesicRay o,
      titsAngle w p ≤ Real.pi / 2 ∧
      titsAngle w ζ ≤ Real.pi / 2 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) Real.pi,
        ∃ q ∈ S, titsAngle p q = r ∧ titsAngle q ζ = Real.pi - r ∧
          titsAngle w q ≤ Real.pi / 2) ∧
      (∀ r ∈ Set.Icc (Real.pi - thetaM) thetaM,
        ∃ q ∈ M, titsAngle p q = r ∧ titsAngle q ζ = Real.pi - r ∧
          titsAngle w q ≤ Real.pi / 2) := by
  classical
  -- Step A: For each `k : ℕ`, choose an antipodal pair `(u k, v k) ∈ (S × S) \ A_k` inside
  -- the `k`-th finite-grid neighborhood of `(p, ζ)`.
  let A_amb : ℕ → Set (GeodesicRay o × GeodesicRay o) := fun k =>
    {pair | ∃ σ : ℝ → Y, IsGeodesicLine σ ∧ dist o (σ 0) ≤ k ∧
      (∃ B : ℝ, ∀ t : NNReal, dist (pair.1 t) (σ t) ≤ B) ∧
      (∃ B : ℝ, ∀ t : NNReal, dist (pair.2 t) (σ (-t)) ≤ B)}
  have hex_pair : ∀ k : ℕ, ∃ uv : GeodesicRay o × GeodesicRay o,
      uv.1 ∈ S ∧ uv.2 ∈ S ∧ titsAngle uv.1 uv.2 = Real.pi ∧ uv ∉ A_amb k ∧
      (∀ t : NNReal, (t : ℝ) ≤ (k : ℝ) → dist (uv.1 t) (p t) < 1 / ((k : ℝ) + 1)) ∧
      (∀ t : NNReal, (t : ℝ) ≤ (k : ℝ) → dist (uv.2 t) (ζ t) < 1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨U₁, hU₁_open, hp_U₁, hU₁_bd⟩ := exists_open_ray_nbhd p k
    obtain ⟨U₂, hU₂_open, hζ_U₂, hU₂_bd⟩ := exists_open_ray_nbhd ζ k
    -- `(U₁ ×ˢ U₂) \ A_amb k` is open in `GeodesicRay o × GeodesicRay o` and meets `S ×ˢ S`
    -- (otherwise `(p, ζ)` would lie in `interior (A_k in S ×ˢ S)`, contradicting `hAk_empty k`).
    have hmeets : ∃ x ∈ S ×ˢ S, x ∈ (U₁ ×ˢ U₂) \ A_amb k := by
      by_contra hnone
      push Not at hnone
      have hsub : Subtype.val ⁻¹' (U₁ ×ˢ U₂) ⊆ {pair : S ×ˢ S | pair.1 ∈ A_amb k} := by
        intro pair hpair
        by_contra hnotA
        exact hnone pair.1 pair.2 ⟨hpair, hnotA⟩
      have hopen : IsOpen (Subtype.val ⁻¹' (U₁ ×ˢ U₂) : Set (S ×ˢ S)) :=
        (hU₁_open.prod hU₂_open).preimage continuous_subtype_val
      have hpζ_int : (⟨(p, ζ), ⟨hp, hζ⟩⟩ : S ×ˢ S) ∈
          interior {pair : S ×ˢ S | pair.1 ∈ A_amb k} :=
        mem_interior.mpr ⟨_, hsub, hopen, ⟨hp_U₁, hζ_U₂⟩⟩
      have hAk_eq : interior {pair : S ×ˢ S | pair.1 ∈ A_amb k} = ∅ := hAk_empty k
      rw [hAk_eq] at hpζ_int
      exact hpζ_int
    obtain ⟨x, hxSS, hxU⟩ := hmeets
    have hopen_diff : IsOpen ((U₁ ×ˢ U₂) \ A_amb k) :=
      (hU₁_open.prod hU₂_open).sdiff (isClosed_compact_ball_line_locus hY k)
    obtain ⟨uv, huvU, huv1, huv2, huv_pi⟩ :=
      mem_closure_iff.mp (hdense_ant hxSS) _ hopen_diff hxU
    exact ⟨uv, huv1, huv2, huv_pi, huvU.2, hU₁_bd uv.1 huvU.1.1, hU₂_bd uv.2 huvU.1.2⟩
  choose uv huS hvS huv_pi huv_notA hu_bd hv_bd using hex_pair
  have hu_tend : ∀ t : NNReal, Filter.Tendsto (fun k => (uv k).1 t) Filter.atTop (nhds (p t)) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨max N ⌈(t : ℝ)⌉₊, fun k hk => ?_⟩
    have ht_le : (t : ℝ) ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hk)
    have h1 := hu_bd k t ht_le
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left _ _) hk) 1)
    linarith
  have hv_tend : ∀ t : NNReal, Filter.Tendsto (fun k => (uv k).2 t) Filter.atTop (nhds (ζ t)) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨max N ⌈(t : ℝ)⌉₊, fun k hk => ?_⟩
    have ht_le : (t : ℝ) ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hk)
    have h1 := hv_bd k t ht_le
    have hinv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left _ _) hk) 1)
    linarith
  -- Step B: For each `k : ℕ`, produce `z_k ∈ Y` with `dist o z_k > k` such that every `q` with
  -- `∠_T(u_k, q) + ∠_T(q, v_k) = π` has `b_q(z_k) ≤ 0`.
  have hex_z : ∀ k : ℕ, ∃ z : Y, (k : ℝ) < dist o z ∧
      ∀ q : GeodesicRay o, titsAngle (uv k).1 q + titsAngle q (uv k).2 = Real.pi →
        busemannRay o q z ≤ 0 := by
    intro k
    let f : Y → ℝ := fun x => busemannRay o (uv k).1 x + busemannRay o (uv k).2 x
    have hf_cont : Continuous f := (continuous_busemannRay _).add (continuous_busemannRay _)
    have hball_ne : (Metric.closedBall o (k : ℝ)).Nonempty :=
      ⟨o, Metric.mem_closedBall_self (Nat.cast_nonneg k)⟩
    obtain ⟨x₀, hx₀_ball, hx₀_min⟩ :=
      (isCompact_closedBall o (k : ℝ)).exists_isMinOn hball_ne hf_cont.continuousOn
    -- `x₀` cannot be a global minimum of `f`, else `(uv k) ∈ A_amb k`!
    have hex_lt : ∃ y : Y, f y < f x₀ := by
      by_contra hno
      push Not at hno
      obtain ⟨σ, hσ_line, hσ0, h1, h2⟩ :=
        geodesicLine_of_busemann_sum_min hY (uv k).1 (uv k).2 x₀ hno
      have hdist0 : dist o (σ 0) ≤ (k : ℝ) := by
        rw [hσ0, dist_comm]; exact Metric.mem_closedBall.mp hx₀_ball
      exact huv_notA k ⟨σ, hσ_line, hdist0, h1, h2⟩
    obtain ⟨y₀, hy₀_lt⟩ := hex_lt
    let Ck : Set Y := {x : Y | f x ≤ f y₀}
    have hCk_conv : IsClosedConvex Ck := by
      refine ⟨isClosed_le hf_cont continuous_const, fun a ha b hb γ hγ t ht => ?_⟩
      change f (γ t) ≤ f y₀
      change f a ≤ f y₀ at ha
      change f b ≤ f y₀ at hb
      have h1 := busemann_convex hY (uv k).1 hγ ht
      have h2 := busemann_convex hY (uv k).2 hγ ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      dsimp only [f] at ha hb ⊢
      nlinarith
    have hCk_ne : Ck.Nonempty := ⟨y₀, show f y₀ ≤ f y₀ from le_rfl⟩
    obtain ⟨z, hzC, hz_min⟩ := exists_nearest_point_in_closed o Ck hCk_conv.1 hCk_ne
    have hz_gt : (k : ℝ) < dist o z := by
      by_contra hle; push Not at hle
      have hz_ball : z ∈ Metric.closedBall o (k : ℝ) := by
        rw [Metric.mem_closedBall, dist_comm]; exact hle
      have h1 : f x₀ ≤ f z := hx₀_min hz_ball
      have h2 : f z ≤ f y₀ := hzC
      linarith
    refine ⟨z, hz_gt, fun q hq_sum => ?_⟩
    refine nearest_proj_busemann_nonpos hY hCk_conv hzC hz_min q fun ρ hρ => ?_
    have h1 := busemann_slope_le hY (uv k).1 q z ρ hρ 1
    have h2 := busemann_slope_le hY (uv k).2 q z ρ hρ 1
    have hsymm : titsAngle (uv k).2 q = titsAngle q (uv k).2 := by
      unfold titsAngle
      have heq : (fun t : Set.Ioi (0 : ℝ) => dist ((uv k).2 ⟨t.1, t.2.le⟩) (q ⟨t.1, t.2.le⟩) / (2 * t.1)) =
          fun t : Set.Ioi (0 : ℝ) => dist (q ⟨t.1, t.2.le⟩) ((uv k).2 ⟨t.1, t.2.le⟩) / (2 * t.1) := by
        funext t; rw [dist_comm]
      rw [heq]
    have hcos_sum : Real.cos (titsAngle (uv k).1 q) + Real.cos (titsAngle (uv k).2 q) = 0 := by
      rw [hsymm, show titsAngle q (uv k).2 = Real.pi - titsAngle (uv k).1 q by linarith,
        Real.cos_pi_sub]
      ring
    have hf_le : f (ρ 1) ≤ f z := by
      dsimp only [f]
      rw [NNReal.coe_one, one_mul] at h1 h2
      linarith
    exact le_trans hf_le hzC
  choose zk hzk_gt hzk_bus using hex_z
  -- Step C: Extract a limit ray `w : GeodesicRay o` from the geodesic segments `[o, zk k]`.
  choose δk hδk using fun k : ℕ => hY.1 o (zk k)
  let F : ℕ → ℝ → Y := fun k s =>
    if s ≤ 0 then o
    else if dist o (zk k) ≤ 0 then o
    else δk k (min 1 (s / dist o (zk k)))
  have hF_lip : ∀ (k : ℕ) (s₁ s₂ : ℝ), dist (F k s₁) (F k s₂) ≤ |s₁ - s₂| := by
    intro k s₁ s₂
    by_cases hL : dist o (zk k) ≤ 0
    · dsimp only [F]; split_ifs <;> simp
    · push Not at hL
      have hclamp : ∀ s : ℝ, F k s = δk k (max 0 (min 1 (s / dist o (zk k)))) := fun s => by
        by_cases hs : s ≤ 0
        · simp only [F, hs, ↓reduceIte]
          have hdiv : s / dist o (zk k) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hL.le
          rw [min_eq_right (by linarith), max_eq_left hdiv, (hδk k).1]
        · push Not at hs
          simp only [F, not_le.mpr hs, not_le.mpr hL, ↓reduceIte]
          rw [max_eq_right (le_min zero_le_one (div_nonneg hs.le hL.le))]
      rw [hclamp s₁, hclamp s₂]
      have hm1 : max 0 (min 1 (s₁ / dist o (zk k))) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hm2 : max 0 (min 1 (s₂ / dist o (zk k))) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [(hδk k).2.2 _ hm1 _ hm2]
      have h1 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
        rw [abs_le]
        rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
        · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
        · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
        · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [max_eq_left ha, max_eq_left hb, sub_self]
          exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      have h2 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
        rw [abs_le]
        rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
        · rw [min_eq_left ha, min_eq_left hb, sub_self]
          exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
        · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]; constructor <;> linarith
        · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [min_eq_right ha, min_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
      calc |max 0 (min 1 (s₁ / dist o (zk k))) - max 0 (min 1 (s₂ / dist o (zk k)))| * dist o (zk k)
          ≤ |s₁ / dist o (zk k) - s₂ / dist o (zk k)| * dist o (zk k) :=
            mul_le_mul_of_nonneg_right (le_trans (h1 _ _) (h2 _ _)) hL.le
        _ = |s₁ - s₂| := by
            rw [← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']
  obtain ⟨ψ, w_fn, hψ_mono, hw_lim, _⟩ := extract_1lip_limit o F hF_lip 0 (fun k => by simp [F])
  have hw0 : w_fn 0 = o := by
    have h0 : Filter.Tendsto (fun n => F (ψ n) 0) Filter.atTop (nhds o) := by
      simp only [F, le_rfl, ↓reduceIte]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hw_lim 0) h0
  have hw_dist : ∀ s t : NNReal, dist (w_fn s) (w_fn t) = |(s : ℝ) - (t : ℝ)| := by
    intro s t
    have hd := (hw_lim s).dist (hw_lim t)
    have hev : (fun n => dist (F (ψ n) s) (F (ψ n) t)) =ᶠ[Filter.atTop]
        fun _ => |(s : ℝ) - (t : ℝ)| := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨⌈max (s : ℝ) (t : ℝ)⌉₊ + 1, fun n hn => ?_⟩
      have hψ_ge : ⌈max (s : ℝ) (t : ℝ)⌉₊ + 1 ≤ ψ n := le_trans hn (hψ_mono.id_le n)
      have hLgt : max (s : ℝ) (t : ℝ) < dist o (zk (ψ n)) := by
        have h1 : max (s : ℝ) (t : ℝ) ≤ (⌈max (s : ℝ) (t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈max (s : ℝ) (t : ℝ)⌉₊ : ℝ) + 1 ≤ ((ψ n : ℕ) : ℝ) := by exact_mod_cast hψ_ge
        linarith [hzk_gt (ψ n)]
      have hLpos : 0 < dist o (zk (ψ n)) := lt_of_le_of_lt (le_trans s.2 (le_max_left _ _)) hLgt
      have hsL : (s : ℝ) ≤ dist o (zk (ψ n)) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hLgt)
      have htL : (t : ℝ) ≤ dist o (zk (ψ n)) := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hLgt)
      have hval : ∀ r : NNReal, (r : ℝ) ≤ dist o (zk (ψ n)) →
          F (ψ n) r = δk (ψ n) ((r : ℝ) / dist o (zk (ψ n))) := fun r hr => by
        by_cases hr0 : (r : ℝ) ≤ 0
        · have hr' : (r : ℝ) = 0 := le_antisymm hr0 r.2
          dsimp only [F]; simp only [hr', le_rfl, ↓reduceIte, zero_div, (hδk (ψ n)).1]
        · push Not at hr0
          dsimp only [F]; simp only [not_le.mpr hr0, not_le.mpr hLpos, ↓reduceIte]
          rw [min_eq_right ((div_le_one hLpos).mpr hr)]
      rw [hval s hsL, hval t htL]
      have hseg := (hδk (ψ n)).2.2 ((s : ℝ) / dist o (zk (ψ n)))
        ⟨div_nonneg s.2 hLpos.le, (div_le_one hLpos).mpr hsL⟩
        ((t : ℝ) / dist o (zk (ψ n)))
        ⟨div_nonneg t.2 hLpos.le, (div_le_one hLpos).mpr htL⟩
      rw [hseg, ← sub_div, abs_div, abs_of_pos hLpos, div_mul_cancel₀ _ hLpos.ne']
    exact tendsto_nhds_unique (hd.congr' hev) tendsto_const_nhds
  let w : GeodesicRay o := ⟨fun t => w_fn t, hw0, hw_dist⟩
  -- Key consequence: for any subsequence `φ` and rays `q_m → q` pointwise with
  -- `∠_T(u_{ψ (φ m)}, q_m) + ∠_T(q_m, v_{ψ (φ m)}) = π`, we have `∠_T(w, q) ≤ π / 2`!
  have hw_hemisphere : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (qm : ℕ → GeodesicRay o) (q : GeodesicRay o),
      (∀ t : NNReal, Filter.Tendsto (fun m => qm m t) Filter.atTop (nhds (q t))) →
      (∀ m : ℕ, titsAngle (uv (ψ (φ m))).1 (qm m) + titsAngle (qm m) (uv (ψ (φ m))).2 = Real.pi) →
      titsAngle w q ≤ Real.pi / 2 := by
    intro φ hφ qm q hq_pt hq_sum
    refine titsAngle_le_pi_div_two_of_busemann_nonpos hY w q fun t => ?_
    have hlim := busemann_tendsto_of_pointwise hY hq_pt ((hw_lim t).comp hφ.tendsto_atTop)
    refine isClosed_Iic.mem_of_tendsto hlim (Filter.Eventually.of_forall fun m => ?_)
    change busemannRay o (qm m) (F (ψ (φ m)) t) ≤ 0
    have hbus_z : busemannRay o (qm m) (zk (ψ (φ m))) ≤ 0 := hzk_bus (ψ (φ m)) (qm m) (hq_sum m)
    by_cases ht0 : (t : ℝ) ≤ 0
    · dsimp only [F]; simp only [ht0, ↓reduceIte, busemann_self, le_rfl]
    · push Not at ht0
      by_cases hL : dist o (zk (ψ (φ m))) ≤ 0
      · dsimp only [F]; simp only [not_le.mpr ht0, hL, ↓reduceIte, busemann_self, le_rfl]
      · push Not at hL
        dsimp only [F]; simp only [not_le.mpr ht0, not_le.mpr hL, ↓reduceIte]
        have hu_in : min 1 ((t : ℝ) / dist o (zk (ψ (φ m)))) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_min zero_le_one (div_nonneg ht0.le hL.le), min_le_left _ _⟩
        have hconv := busemann_convex hY (qm m) (hδk (ψ (φ m))) hu_in
        rw [busemann_self, mul_zero, zero_add] at hconv
        exact le_trans hconv (mul_nonpos_of_nonneg_of_nonpos hu_in.1 hbus_z)
  -- Helper: extract a hemisphere-bounded witness `q ∈ K` for `r` from `hreal_K`
  have extract_witness : ∀ (K : Set (GeodesicRay o)), IsCompact K → K ⊆ S →
      ∀ (r : ℝ), (∀ m : ℕ, ∃ q ∈ K,
        titsAngle (uv (ψ m)).1 q ≤ r ∧ titsAngle q (uv (ψ m)).2 ≤ Real.pi - r) →
      ∃ q ∈ K, titsAngle p q = r ∧ titsAngle q ζ = Real.pi - r ∧ titsAngle w q ≤ Real.pi / 2 := by
    intro K hK_comp hKS r hreal_k
    choose qn hqnK hqn1 hqn2 using hreal_k
    obtain ⟨φ, q, hφ_mono, hq_pt, hq_cone⟩ := extract_ray_subseq qn
    have hqK : q ∈ K := hK_comp.isClosed.mem_of_tendsto hq_cone (Filter.Eventually.of_forall fun m => hqnK (φ m))
    have hpq_le : titsAngle p q ≤ r :=
      titsAngle_le_of_pointwise (fun t => (hu_tend t).comp (hψ_mono.comp hφ_mono).tendsto_atTop) hq_pt
        fun m => hqn1 (φ m)
    have hqζ_le : titsAngle q ζ ≤ Real.pi - r :=
      titsAngle_le_of_pointwise hq_pt (fun t => (hv_tend t).comp (hψ_mono.comp hφ_mono).tendsto_atTop)
        fun m => hqn2 (φ m)
    have htri := htri_S p hp ζ hζ q (hKS hqK)
    have hpq_eq : titsAngle p q = r := by linarith
    have hqζ_eq : titsAngle q ζ = Real.pi - r := by linarith
    have hwq : titsAngle w q ≤ Real.pi / 2 := by
      refine hw_hemisphere φ hφ_mono (fun m => qn (φ m)) q hq_pt fun m => ?_
      have htri_m := htri_S (uv (ψ (φ m))).1 (huS _) (uv (ψ (φ m))).2 (hvS _) (qn (φ m)) (hKS (hqnK (φ m)))
      have h1 := hqn1 (φ m)
      have h2 := hqn2 (φ m)
      have hpi := huv_pi (ψ (φ m))
      linarith
    exact ⟨q, hqK, hpq_eq, hqζ_eq, hwq⟩
  have hwp : titsAngle w p ≤ Real.pi / 2 := by
    refine hw_hemisphere id strictMono_id (fun m => (uv (ψ m)).1) p
      (fun t => (hu_tend t).comp hψ_mono.tendsto_atTop) fun m => ?_
    change titsAngle (uv (ψ m)).1 (uv (ψ m)).1 + titsAngle (uv (ψ m)).1 (uv (ψ m)).2 = Real.pi
    have h0 : titsAngle (uv (ψ m)).1 (uv (ψ m)).1 = 0 := by
      unfold titsAngle
      have : (fun t : Set.Ioi (0 : ℝ) =>
          dist ((uv (ψ m)).1 ⟨t.1, t.2.le⟩) ((uv (ψ m)).1 ⟨t.1, t.2.le⟩) / (2 * t.1)) = fun _ => 0 := by
        ext t; simp
      rw [this, ciSup_const, Real.arcsin_zero, mul_zero]
    rw [h0, zero_add, huv_pi (ψ m)]
  have hwζ : titsAngle w ζ ≤ Real.pi / 2 := by
    refine hw_hemisphere id strictMono_id (fun m => (uv (ψ m)).2) ζ
      (fun t => (hv_tend t).comp hψ_mono.tendsto_atTop) fun m => ?_
    change titsAngle (uv (ψ m)).1 (uv (ψ m)).2 + titsAngle (uv (ψ m)).2 (uv (ψ m)).2 = Real.pi
    have h0 : titsAngle (uv (ψ m)).2 (uv (ψ m)).2 = 0 := by
      unfold titsAngle
      have : (fun t : Set.Ioi (0 : ℝ) =>
          dist ((uv (ψ m)).2 ⟨t.1, t.2.le⟩) ((uv (ψ m)).2 ⟨t.1, t.2.le⟩) / (2 * t.1)) = fun _ => 0 := by
        ext t; simp
      rw [this, ciSup_const, Real.arcsin_zero, mul_zero]
    rw [h0, add_zero, huv_pi (ψ m)]
  refine ⟨w, hwp, hwζ, fun r hr => ?_, fun r hr => ?_⟩
  · exact extract_witness S hS_comp (Set.Subset.rfl) r
      (fun m => hreal_S _ (huS (ψ m)) _ (hvS (ψ m)) r hr)
  · exact extract_witness M hM_comp hM_sub_S r
      (fun m => hreal_M _ (huS (ψ m)) _ (hvS (ψ m)) r hr)

end SubgroupsCAT0Tits
