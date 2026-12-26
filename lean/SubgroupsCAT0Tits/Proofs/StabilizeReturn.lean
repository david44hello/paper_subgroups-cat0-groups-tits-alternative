-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Proofs.VisualBoundary
public import SubgroupsCAT0Tits.Proofs.WalkBasics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel-Set Stabilization Drift, Iterated Parallel-Set Splittings, and First-Return Walks

Proves the three structural random-walk and CAT(0) parallel-set results used in Section 3.3
of the preprint:
1. `lemma_stabilize_drift_eq`: equality of linear drift under a Busemann product splitting
   `ℝ × W` (`lem:stabilize` part 4), via an elementary truncation + $L^2$ orthogonality proof
   of `𝔼[|β(w_n)|] / n → 0`.
2. `iterated_parallel_set_split`: iterated parallel-set splitting `P_r ≅ ℝ^r × W_r` along an
   isometrically embedded `r`-flat whose coordinate endpoints are fixed by `H`, preserving
   properness, CAT(0), linear drift, and the equivariant Tits-angle-preserving boundary
   identification `∂W_r ≃ ⋂_a Link_{∂Y}(η_a, η_a')`.
3. `first_return_walk`: first-return random walk `μ₀` on a finite-index normal subgroup
   `H₀ ◁ H`, proving symmetry (by excursion reversal), generating support, finite first moment
   (Wald's identity), and strictly positive linear drift (via Fekete's lemma, Kingman's a.s.
   drift, and the exact block-product law of return excursions).
-/

@[expose] public section

namespace SubgroupsCAT0Tits

open MeasureTheory ProbabilityTheory Filter Topology
open SubgroupsCAT0Tits.Boundary SubgroupsCAT0Tits.WalkBasics

/-! ### Section 1: Drift Equality under a Busemann Product Splitting (`lem:stabilize` part 4) -/

section StabilizeDrift

/-- Local discrete measurable space instance on a group `H`. -/
local instance discreteMeasStabilize (H : Type*) : MeasurableSpace H := ⊤

/-- Nonnegative integral against `μ.toMeasure` equals the `tsum` of `μ.weight g * f g`. -/
private lemma integral_toMeasure_eq_tsum_of_nonneg {H : Type*} (μ : CountableProb H)
    (f : H → ℝ) (hf_nn : ∀ g, 0 ≤ f g) (hf_sum : Summable (fun g => μ.weight g * f g)) :
    ∫ g, f g ∂μ.toMeasure = ∑' g, μ.weight g * f g := by
  have hint : Integrable f μ.toMeasure := by
    refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_toMeasure_eq_tsum]
    have hterm : ∀ g, ENNReal.ofReal (μ.weight g) * ‖f g‖ₑ =
        ENNReal.ofReal (μ.weight g * f g) := fun g => by
      rw [Real.enorm_eq_ofReal (hf_nn g), ← ENNReal.ofReal_mul (μ.nonneg g)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (μ.nonneg g) (hf_nn g)) hf_sum]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hint.aestronglyMeasurable,
      lintegral_toMeasure_eq_tsum]
  have hterm : ∀ g, ENNReal.ofReal (μ.weight g) * ENNReal.ofReal (f g) =
      ENNReal.ofReal (μ.weight g * f g) := fun g =>
    (ENNReal.ofReal_mul (μ.nonneg g)).symm
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (μ.nonneg g) (hf_nn g)) hf_sum,
      ENNReal.toReal_ofReal (tsum_nonneg fun g => mul_nonneg (μ.nonneg g) (hf_nn g))]

/-- Integrability of any function `f : H → ℝ` with `∑' g, μ.weight g * |f g| < ∞` against
`μ.toMeasure`. -/
private lemma integrable_toMeasure_of_summable {H : Type*} (μ : CountableProb H)
    (f : H → ℝ) (hf_sum : Summable (fun g => μ.weight g * |f g|)) :
    Integrable f μ.toMeasure := by
  refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_toMeasure_eq_tsum]
  have hterm : ∀ g, ENNReal.ofReal (μ.weight g) * ‖f g‖ₑ =
      ENNReal.ofReal (μ.weight g * |f g|) := fun g => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (μ.nonneg g)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (μ.nonneg g) (abs_nonneg _)) hf_sum]
  exact ENNReal.ofReal_lt_top

/-- Elementary Cauchy–Schwarz `(∫ |f|)^2 ≤ ∫ f^2` on a probability space for bounded measurable `f`. -/
private lemma sq_integral_abs_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf_meas : AEStronglyMeasurable f P) {M : ℝ} (hM : ∀ ω, |f ω| ≤ M) :
    (∫ ω, |f ω| ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  have hf_int : Integrable (fun ω => |f ω|) P :=
    Integrable.of_bound (continuous_abs.comp_aestronglyMeasurable hf_meas) M
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]; exact hM ω)
  have hf2_int : Integrable (fun ω => (f ω) ^ 2) P :=
    Integrable.of_bound (hf_meas.pow 2) (M ^ 2) (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM ω) 2)
  set c : ℝ := ∫ ω, |f ω| ∂P
  have hnn : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hexp : (fun ω => (|f ω| - c) ^ 2) =
      (fun ω => ((f ω) ^ 2 - (2 * c) * |f ω|) + c ^ 2) := by
    ext ω; rw [sub_sq, sq_abs]; ring
  have h1 : ∫ ω, (((f ω) ^ 2 - (2 * c) * |f ω|) + c ^ 2) ∂P =
      (∫ ω, ((f ω) ^ 2 - (2 * c) * |f ω|) ∂P) + ∫ _ω, c ^ 2 ∂P :=
    integral_add (hf2_int.sub (hf_int.const_mul (2 * c))) (integrable_const (c ^ 2))
  have h2 : ∫ ω, ((f ω) ^ 2 - (2 * c) * |f ω|) ∂P =
      (∫ ω, (f ω) ^ 2 ∂P) - ∫ ω, (2 * c) * |f ω| ∂P :=
    integral_sub hf2_int (hf_int.const_mul (2 * c))
  rw [hexp, h1, h2, integral_const_mul, integral_const] at hnn
  simp only [probReal_univ, one_smul] at hnn
  linarith

/-- Truncation split of a symmetric integrable homomorphism `b : H → ℝ`: for any `δ > 0`,
splits `b = bY + bZ` with `bY` bounded by `M > 0` and mean-zero, and `𝔼[|bZ|] < δ`. -/
private lemma exists_hom_cutoff_split {H : Type*} [Group H]
    (μ : CountableProb H) (hsym : μ.IsSymmetric)
    (b : H → ℝ) (hb_one : b 1 = 0) (hb_mul : ∀ x y, b (x * y) = b x + b y)
    (hb_mom : Summable (fun h => μ.weight h * |b h|)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℝ) (bY bZ : H → ℝ),
      0 < M ∧
      (∀ g, b g = bY g + bZ g) ∧
      (∀ g, |bY g| ≤ M) ∧
      Integrable bY μ.toMeasure ∧
      (∫ g, bY g ∂μ.toMeasure = 0) ∧
      Integrable (fun g => |bZ g|) μ.toMeasure ∧
      (∫ g, |bZ g| ∂μ.toMeasure < δ) := by
  have hb_inv : ∀ g : H, b g⁻¹ = -b g := fun g => by
    have h := hb_mul g g⁻¹
    rw [mul_inv_cancel, hb_one] at h
    linarith
  have hhas : HasSum (fun g : H => μ.weight g * |b g|) (∑' g : H, μ.weight g * |b g|) :=
    hb_mom.hasSum
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.mp hhas δ hδ).exists
  let M : ℝ := 1 + ∑ g ∈ F, |b g|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ g ∈ F, |b g| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let bY : H → ℝ := fun g => if |b g| ≤ M then b g else 0
  let bZ : H → ℝ := fun g => if |b g| ≤ M then 0 else b g
  have hb_split : ∀ g : H, b g = bY g + bZ g := fun g => by
    dsimp [bY, bZ]; split_ifs <;> ring
  have hbY_bdd : ∀ g : H, |bY g| ≤ M := fun g => by
    dsimp [bY]; split_ifs with h
    · exact h
    · rw [abs_zero]; exact hM_pos.le
  have hbY_inv : ∀ g : H, bY g⁻¹ = -bY g := fun g => by
    dsimp [bY]
    rw [hb_inv, abs_neg]
    split_ifs <;> ring
  have hbY_int : Integrable bY μ.toMeasure :=
    Integrable.of_bound measurable_from_top.aestronglyMeasurable M
      (Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hbY_bdd g)
  have hbY_mean_zero : ∫ g, bY g ∂μ.toMeasure = 0 := by
    have hmp := inv_measurePreserving μ hsym
    have h1 : ∫ g, bY g⁻¹ ∂μ.toMeasure = ∫ g, bY g ∂μ.toMeasure := by
      have hmeas : AEStronglyMeasurable bY (μ.toMeasure.map (fun g : H => g⁻¹)) := by
        rw [hmp.map_eq]; exact hbY_int.aestronglyMeasurable
      have hcomp := integral_map hmp.measurable.aemeasurable hmeas
      rw [hmp.map_eq] at hcomp
      exact hcomp.symm
    have h2 : ∫ g, bY g⁻¹ ∂μ.toMeasure = -∫ g, bY g ∂μ.toMeasure := by
      simp_rw [hbY_inv, integral_neg]
    linarith
  have hbZ_sum : Summable (fun g : H => μ.weight g * |bZ g|) := by
    refine Summable.of_nonneg_of_le (fun g => mul_nonneg (μ.nonneg g) (abs_nonneg _)) (fun g => ?_) hb_mom
    refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg g)
    dsimp [bZ]; split_ifs
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have hbZ_tail : ∑' g : H, μ.weight g * |bZ g| < δ := by
    classical
    have hF_dist : |(∑ g ∈ F, μ.weight g * |b g|) - (∑' g, μ.weight g * |b g|)| < δ := by
      simpa [Real.dist_eq] using hF
    have hF_le : ∑ g ∈ F, μ.weight g * |b g| ≤ ∑' g, μ.weight g * |b g| :=
      hb_mom.sum_le_tsum F (fun g _ => mul_nonneg (μ.nonneg g) (abs_nonneg _))
    have hcompl_lt : (∑' g, μ.weight g * |b g|) - ∑ g ∈ F, μ.weight g * |b g| < δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hF_le)] at hF_dist
      exact hF_dist
    have hle_compl : ∑' g : H, μ.weight g * |bZ g| ≤
        (∑' g : H, μ.weight g * |b g|) - ∑ g ∈ F, μ.weight g * |b g| := by
      refine hbZ_sum.tsum_le_of_sum_le fun s => ?_
      have hsub_zero : ∀ g ∈ s, g ∉ s \ F → μ.weight g * |bZ g| = 0 := by
        intro g hgs hgnot
        have hgF : g ∈ F := by
          by_contra h
          exact hgnot (Finset.mem_sdiff.mpr ⟨hgs, h⟩)
        have hleM : |b g| ≤ M := by
          have h1 : |b g| ≤ ∑ x ∈ F, |b x| :=
            Finset.single_le_sum (fun x _ => abs_nonneg (b x)) hgF
          linarith
        simp [bZ, hleM]
      have hs_eq : ∑ g ∈ s, μ.weight g * |bZ g| = ∑ g ∈ s \ F, μ.weight g * |bZ g| :=
        (Finset.sum_subset Finset.sdiff_subset hsub_zero).symm
      have hs_le : ∑ g ∈ s \ F, μ.weight g * |bZ g| ≤ ∑ g ∈ s \ F, μ.weight g * |b g| :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by
          dsimp [bZ]; split_ifs
          · rw [abs_zero]; exact abs_nonneg _
          · exact le_rfl) (μ.nonneg g)
      have hdisj : Disjoint F (s \ F) := Finset.disjoint_sdiff
      have hunion : (∑ g ∈ F, μ.weight g * |b g|) + (∑ g ∈ s \ F, μ.weight g * |b g|) =
          ∑ g ∈ F ∪ (s \ F), μ.weight g * |b g| :=
        (Finset.sum_union hdisj).symm
      have htot_le : ∑ g ∈ F ∪ (s \ F), μ.weight g * |b g| ≤ ∑' g, μ.weight g * |b g| :=
        hb_mom.sum_le_tsum (F ∪ (s \ F)) (fun g _ => mul_nonneg (μ.nonneg g) (abs_nonneg _))
      linarith
    exact lt_of_le_of_lt hle_compl hcompl_lt
  have hbZ_int_lt : ∫ g, |bZ g| ∂μ.toMeasure < δ := by
    rw [integral_toMeasure_eq_tsum_of_nonneg μ (fun g => |bZ g|) (fun _ => abs_nonneg _) hbZ_sum]
    exact hbZ_tail
  have hbZ_int : Integrable (fun g => |bZ g|) μ.toMeasure :=
    integrable_toMeasure_of_summable μ (fun g => |bZ g|) (by simpa [abs_abs] using hbZ_sum)
  exact ⟨M, bY, bZ, hM_pos, hb_split, hbY_bdd, hbY_int, hbY_mean_zero, hbZ_int, hbZ_int_lt⟩

/-- For any real-valued homomorphism `b : H → ℝ` with finite first moment under a symmetric
measure `μ`, `𝔼[|b(w_n)|] / n → 0` as `n → ∞`. -/
lemma symmetric_hom_drift_zero {H : Type*} [Group H] [Countable H]
    (μ : CountableProb H) (hsym : μ.IsSymmetric)
    (b : H → ℝ) (hb_one : b 1 = 0) (hb_mul : ∀ x y, b (x * y) = b x + b y)
    (hb_mom : Summable (fun h => μ.weight h * |b h|)) :
    letI : ∀ _ : ℤ, MeasurableSpace H := fun _ => ⊤
    Filter.Tendsto (fun n : ℕ => (∫ ω, |b (walkPos ω n)| ∂(walkSpaceMeasure μ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  let P := walkSpaceMeasure μ
  have : IsProbabilityMeasure P := isProbabilityMeasure_walkSpaceMeasure μ
  have hb_walk : ∀ (ω : ℤ → H) (n : ℕ), b (walkPos ω n) = ∑ k ∈ Finset.range n, b (ω (k : ℤ)) := by
    intro ω n
    induction n with
    | zero => simp [walkPos, hb_one]
    | succ n ih =>
      rw [walkPos_succ, hb_mul, ih, Finset.sum_range_succ]
  have hmap_k : ∀ k : ℤ, P.map (fun ω : ℤ → H => ω k) = μ.toMeasure := fun k => by
    dsimp [P, walkSpaceMeasure]
    exact Measure.infinitePi_map_eval (fun _ : ℤ => μ.toMeasure) k
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, bY, bZ, hM_pos, hb_split, hbY_bdd, hbY_int, hbY_mean_zero, hbZ_int, hbZ_int_lt⟩ :=
    exists_hom_cutoff_split μ hsym b hb_one hb_mul hb_mom (half_pos hε)
  let Y : ℕ → (ℤ → H) → ℝ := fun k ω => bY (ω (k : ℤ))
  let Z : ℕ → (ℤ → H) → ℝ := fun k ω => bZ (ω (k : ℤ))
  have hY_meas : ∀ k : ℕ, Measurable (Y k) := fun k =>
    measurable_from_top.comp (measurable_pi_apply (k : ℤ))
  have hZ_meas : ∀ k : ℕ, Measurable (Z k) := fun k =>
    measurable_from_top.comp (measurable_pi_apply (k : ℤ))
  have hY_int : ∀ k : ℕ, Integrable (Y k) P := fun k => by
    have h := hbY_int
    rw [← hmap_k (k : ℤ)] at h
    exact h.comp_measurable (measurable_pi_apply (k : ℤ))
  have hY_mean : ∀ k : ℕ, ∫ ω, Y k ω ∂P = 0 := fun k => by
    have hmeas : AEStronglyMeasurable bY (P.map (fun ω : ℤ → H => ω (k : ℤ))) := by
      rw [hmap_k (k : ℤ)]; exact hbY_int.aestronglyMeasurable
    have hcomp := integral_map (μ := P) (measurable_pi_apply (k : ℤ)).aemeasurable hmeas
    rw [hmap_k (k : ℤ)] at hcomp
    exact hcomp.symm.trans hbY_mean_zero
  have hZ_int : ∀ k : ℕ, Integrable (fun ω => |Z k ω|) P := fun k => by
    have h := hbZ_int
    rw [← hmap_k (k : ℤ)] at h
    exact h.comp_measurable (measurable_pi_apply (k : ℤ))
  have hZ_mean : ∀ k : ℕ, ∫ ω, |Z k ω| ∂P = ∫ g, |bZ g| ∂μ.toMeasure := fun k => by
    have hmeas : AEStronglyMeasurable (fun g => |bZ g|) (P.map (fun ω : ℤ → H => ω (k : ℤ))) := by
      rw [hmap_k (k : ℤ)]; exact hbZ_int.aestronglyMeasurable
    have hcomp := integral_map (μ := P) (measurable_pi_apply (k : ℤ)).aemeasurable hmeas
    rw [hmap_k (k : ℤ)] at hcomp
    exact hcomp.symm
  -- Orthogonality of `Y j` and `Y k` for `j ≠ k`.
  have hY_orth : ∀ j k : ℕ, j ≠ k → ∫ ω, Y j ω * Y k ω ∂P = 0 := by
    intro j k hjk
    have hdisj : Disjoint ({(j : ℤ)} : Set ℤ) ({(k : ℤ)} : Set ℤ) := by
      simp [hjk]
    have hprod := map_prod_eq_prod_of_disjoint_coords μ {(j : ℤ)} {(k : ℤ)} hdisj
      (Y j) (Y k) (hY_meas j) (hY_meas k)
      (fun ω₁ ω₂ h => by dsimp [Y]; rw [h (j : ℤ) rfl])
      (fun ω₁ ω₂ h => by dsimp [Y]; rw [h (k : ℤ) rfl])
    have h1 : ∫ ω, Y j ω * Y k ω ∂P =
        ∫ p : ℝ × ℝ, p.1 * p.2 ∂(P.map (fun ω => (Y j ω, Y k ω))) := by
      exact (integral_map ((hY_meas j).prodMk (hY_meas k)).aemeasurable
        (continuous_fst.mul continuous_snd).aestronglyMeasurable).symm
    rw [h1, hprod]
    change ∫ p : ℝ × ℝ, id p.1 * id p.2 ∂((P.map (Y j)).prod (P.map (Y k))) = 0
    rw [integral_prod_mul,
        integral_map (hY_meas j).aemeasurable aestronglyMeasurable_id,
        integral_map (hY_meas k).aemeasurable aestronglyMeasurable_id]
    simp [hY_mean j, hY_mean k]
  -- Pick `N` large enough that `M / √N < ε / 2`.
  let N : ℕ := max 1 (Nat.ceil (4 * M ^ 2 / ε ^ 2) + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hM_div_n : M ^ 2 / (n : ℝ) < (ε / 2) ^ 2 := by
    have hn_gt : 4 * M ^ 2 / ε ^ 2 < (n : ℝ) := by
      have h1 : (Nat.ceil (4 * M ^ 2 / ε ^ 2) : ℝ) < (n : ℝ) := by
        have : Nat.ceil (4 * M ^ 2 / ε ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
        exact_mod_cast Nat.lt_of_succ_le this
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_gt
    rw [div_lt_iff₀ hn_pos]
    linarith
  let SY : (ℤ → H) → ℝ := fun ω => ∑ k ∈ Finset.range n, Y k ω
  let SZ : (ℤ → H) → ℝ := fun ω => ∑ k ∈ Finset.range n, |Z k ω|
  have hSY_meas : Measurable SY := Finset.measurable_sum _ fun k _ => hY_meas k
  have hSY_bdd : ∀ ω, |SY ω| ≤ (n : ℝ) * M := fun ω => by
    calc |∑ k ∈ Finset.range n, Y k ω|
        ≤ ∑ k ∈ Finset.range n, |Y k ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, M := Finset.sum_le_sum fun k _ => hbY_bdd (ω (k : ℤ))
      _ = (n : ℝ) * M := by simp
  have hSY_sq_le : ∫ ω, (SY ω) ^ 2 ∂P ≤ (n : ℝ) * M ^ 2 := by
    have hexp : ∀ ω, (SY ω) ^ 2 =
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, Y j ω * Y k ω := fun ω => by
      dsimp [SY]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have hprod_int : ∀ j k : ℕ, Integrable (fun ω => Y j ω * Y k ω) P := fun j k =>
      Integrable.of_bound ((hY_meas j).mul (hY_meas k)).aestronglyMeasurable (M ^ 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hbY_bdd _) (hbY_bdd _) (abs_nonneg _) hM_pos.le)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun j _ =>
          integrable_finsetSum _ fun k _ => hprod_int j k]
    calc ∑ j ∈ Finset.range n, ∫ ω, (∑ k ∈ Finset.range n, Y j ω * Y k ω) ∂P
        = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∫ ω, Y j ω * Y k ω ∂P := by
          refine Finset.sum_congr rfl fun j _ =>
            integral_finsetSum _ fun k _ => hprod_int j k
      _ = ∑ j ∈ Finset.range n, ∫ ω, Y j ω * Y j ω ∂P := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.sum_eq_single j]
          · intro k _ hkj; exact hY_orth j k hkj.symm
          · intro h; exact absurd hj h
      _ ≤ ∑ _j ∈ Finset.range n, M ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∫ ω, Y j ω * Y j ω ∂P
              ≤ ∫ _ω, M ^ 2 ∂P :=
                integral_mono (hprod_int j j) (integrable_const _) fun ω => by
                  rw [← sq, ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hbY_bdd _) 2
            _ = M ^ 2 := by simp
      _ = (n : ℝ) * M ^ 2 := by simp
  have hSY_int_lt : (∫ ω, |SY ω| ∂P) / (n : ℝ) < ε / 2 := by
    have hcs := sq_integral_abs_le_integral_sq P SY hSY_meas.aestronglyMeasurable hSY_bdd
    have hsq : ((∫ ω, |SY ω| ∂P) / (n : ℝ)) ^ 2 < (ε / 2) ^ 2 := by
      have h1 : ((∫ ω, |SY ω| ∂P) / (n : ℝ)) ^ 2 ≤ M ^ 2 / (n : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
        have h2 := hcs.trans hSY_sq_le
        nlinarith [hn_pos]
      exact lt_of_le_of_lt h1 hM_div_n
    have hnn : 0 ≤ (∫ ω, |SY ω| ∂P) / (n : ℝ) :=
      div_nonneg (integral_nonneg fun _ => abs_nonneg _) hn_pos.le
    nlinarith [half_pos hε]
  have hSZ_int : Integrable SZ P := integrable_finsetSum _ fun k _ => hZ_int k
  have hSZ_mean : (∫ ω, SZ ω ∂P) / (n : ℝ) < ε / 2 := by
    have hsum : ∫ ω, SZ ω ∂P = (n : ℝ) * ∫ g, |bZ g| ∂μ.toMeasure := by
      dsimp [SZ]
      rw [integral_finsetSum _ fun k _ => hZ_int k]
      simp_rw [hZ_mean]
      simp
    rw [hsum, mul_div_cancel_left₀ _ hn_pos.ne']
    exact hbZ_int_lt
  have hSY_abs_int : Integrable (fun ω => |SY ω|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp hSY_meas).aestronglyMeasurable ((n : ℝ) * M)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hSY_bdd ω)
  have hb_walk_int : Integrable (fun ω => |b (walkPos ω n)|) P := by
    refine Integrable.mono' (hSY_abs_int.add hSZ_int)
      ((measurable_from_top (f := fun g => |b g|)).comp (measurable_walkPos n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), hb_walk]
    have hsp : ∑ k ∈ Finset.range n, b (ω (k : ℤ)) =
        SY ω + ∑ k ∈ Finset.range n, Z k ω := by
      dsimp [SY, Z]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hb_split _
    rw [hsp]
    calc |SY ω + ∑ k ∈ Finset.range n, Z k ω|
        ≤ |SY ω| + |∑ k ∈ Finset.range n, Z k ω| := abs_add_le _ _
      _ ≤ |SY ω| + SZ ω := add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
  have htot : ∫ ω, |b (walkPos ω n)| ∂P ≤ (∫ ω, |SY ω| ∂P) + ∫ ω, SZ ω ∂P := by
    calc ∫ ω, |b (walkPos ω n)| ∂P
        ≤ ∫ ω, (|SY ω| + SZ ω) ∂P := by
          refine integral_mono hb_walk_int (hSY_abs_int.add hSZ_int) fun ω => ?_
          rw [hb_walk]
          have hsp : ∑ k ∈ Finset.range n, b (ω (k : ℤ)) =
              SY ω + ∑ k ∈ Finset.range n, Z k ω := by
            dsimp [SY, Z]
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => hb_split _
          rw [hsp]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ = (∫ ω, |SY ω| ∂P) + ∫ ω, SZ ω ∂P := integral_add hSY_abs_int hSZ_int
  rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (integral_nonneg fun _ => abs_nonneg _) hn_pos.le)]
  have hdiv : (∫ ω, |b (walkPos ω n)| ∂P) / (n : ℝ) ≤
      (∫ ω, |SY ω| ∂P) / (n : ℝ) + (∫ ω, SZ ω ∂P) / (n : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right htot hn_pos.le
  linarith

/-- Changing the basepoint `o` to `o'` preserves finite first moment and linear drift. -/
lemma hasFiniteFirstMoment_change_basepoint {Y H : Type*} [MetricSpace Y] [Group H]
    [MulAction H Y] (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : CountableProb H) (o o' : Y) (hmom : μ.HasFiniteFirstMoment o) :
    μ.HasFiniteFirstMoment o' := by
  refine Summable.of_nonneg_of_le (fun h => mul_nonneg (μ.nonneg h) dist_nonneg)
    (fun h => ?_) (hmom.add (μ.summable.mul_right (2 * dist o o')))
  have htri : dist o' (h • o') ≤ dist o (h • o) + 2 * dist o o' := by
    have h1 := dist_triangle4 o' o (h • o) (h • o')
    rw [dist_comm o' o, (hiso h).dist_eq] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_left htri (μ.nonneg h)
  linarith

/-- Changing the basepoint `o` to `o'` preserves linear drift `ℓ`. -/
lemma hasLinearDrift_change_basepoint {Y H : Type*} [MetricSpace Y] [Group H] [Countable H]
    [MulAction H Y] (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : CountableProb H) (o o' : Y) (hmom : μ.HasFiniteFirstMoment o)
    (ℓ : ℝ) (hdrift : HasLinearDrift μ o ℓ) :
    HasLinearDrift μ o' ℓ := by
  let P := walkSpaceMeasure μ
  have : IsProbabilityMeasure P := isProbabilityMeasure_walkSpaceMeasure μ
  have hmom' := hasFiniteFirstMoment_change_basepoint hiso μ o o' hmom
  have hdiff_zero : Tendsto (fun n : ℕ =>
      walkExpectedDist μ o' n / (n : ℝ) - walkExpectedDist μ o n / (n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := 2 * dist o o')).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    dsimp [walkExpectedDist]
    have hint1 := integrable_dist_walkPos μ o' hiso hmom' n
    have hint2 := integrable_dist_walkPos μ o hiso hmom n
    rw [← integral_sub hint1 hint2]
    calc |∫ ω, (dist o' (walkPos ω n • o') - dist o (walkPos ω n • o)) ∂P|
        ≤ ∫ ω, |dist o' (walkPos ω n • o') - dist o (walkPos ω n • o)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω, (2 * dist o o') ∂P := by
          refine integral_mono (hint1.sub hint2).abs (integrable_const _) fun ω => ?_
          rw [abs_le]
          have h1 := dist_triangle4 o' o (walkPos ω n • o) (walkPos ω n • o')
          have h2 := dist_triangle4 o o' (walkPos ω n • o') (walkPos ω n • o)
          rw [dist_comm o' o, (hiso (walkPos ω n)).dist_eq] at h1
          rw [(hiso (walkPos ω n)).dist_eq, dist_comm o' o] at h2
          constructor <;> linarith
      _ = 2 * dist o o' := by simp
  have hsum := hdrift.add hdiff_zero
  simpa [HasLinearDrift] using hsum

/-- **`lem:stabilize` part 4**: under a product splitting `ℝ × W` with Busemann translation
homomorphism `β`, the induced action on `W` is isometric and preserves finite first moment
and linear drift `ℓ` for every symmetric probability measure `μ`. -/
theorem lemma_stabilize_drift_eq
    {Y H : Type*} [MetricSpace Y] [Group H] [Countable H] [MulAction H Y]
    (o : Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hmom : μ.HasFiniteFirstMoment o)
    (ℓ : ℝ) (hdrift : HasLinearDrift μ o ℓ)
    (W : Set Y) (w₀ : W) (P_emb : ℝ → W → Y)
    (β : H →* Multiplicative ℝ) (actW : MulAction H W)
    (hP_zero : ∀ w : W, P_emb 0 w = w.1)
    (hP_dist : ∀ s t : ℝ, ∀ x y : W,
      dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2)
    (hP_equiv : ∀ (h : H) (t : ℝ) (w : W),
      h • P_emb t w = P_emb (t + Multiplicative.toAdd (β h)) (actW.smul h w)) :
    (∀ h : H, Isometry (fun w : W => actW.smul h w)) ∧
    (letI := actW; μ.HasFiniteFirstMoment w₀) ∧
    (letI := actW; HasLinearDrift μ w₀ ℓ) := by
  let b : H → ℝ := fun h => Multiplicative.toAdd (β h)
  have hb_one : b 1 = 0 := by simp [b]
  have hb_mul : ∀ x y : H, b (x * y) = b x + b y := fun x y => by simp [b]
  -- 1. Isometry of `actW`
  have hisoW : ∀ h : H, Isometry (fun w : W => actW.smul h w) := by
    intro h
    refine Isometry.of_dist_eq fun x y => ?_
    have h1 := hP_dist (0 + Multiplicative.toAdd (β h)) (0 + Multiplicative.toAdd (β h))
      (actW.smul h x) (actW.smul h y)
    rw [← hP_equiv h 0 x, ← hP_equiv h 0 y, hP_zero x, hP_zero y, (hiso h).dist_eq,
        sub_self, zero_pow (by norm_num), zero_add] at h1
    change dist (actW.smul h x).1 (actW.smul h y).1 = dist x.1 y.1
    nlinarith [dist_nonneg (x := (actW.smul h x).1) (y := (actW.smul h y).1),
               dist_nonneg (x := x.1) (y := y.1)]
  -- Fundamental Pythagorean relation at `w₀`
  have hpyth : ∀ h : H,
      dist w₀.1 (h • w₀.1) ^ 2 = (b h) ^ 2 + dist w₀.1 (actW.smul h w₀).1 ^ 2 := fun h => by
    have h1 := hP_dist 0 (0 + b h) w₀ (actW.smul h w₀)
    rw [← hP_equiv h 0 w₀, hP_zero w₀, zero_add, zero_sub, neg_sq] at h1
    exact h1
  have hW_le_Y : ∀ h : H, dist w₀.1 (actW.smul h w₀).1 ≤ dist w₀.1 (h • w₀.1) := fun h => by
    have hp := hpyth h
    nlinarith [sq_nonneg (b h), dist_nonneg (x := w₀.1) (y := (actW.smul h w₀).1),
               dist_nonneg (x := w₀.1) (y := h • w₀.1)]
  have hb_le_Y : ∀ h : H, |b h| ≤ dist w₀.1 (h • w₀.1) := fun h => by
    have hp := hpyth h
    rw [← sq_abs (b h)] at hp
    nlinarith [sq_nonneg (dist w₀.1 (actW.smul h w₀).1), abs_nonneg (b h),
               dist_nonneg (x := w₀.1) (y := h • w₀.1)]
  have hY_le_W_add_b : ∀ h : H, dist w₀.1 (h • w₀.1) ≤ dist w₀.1 (actW.smul h w₀).1 + |b h| := by
    intro h
    have hp := hpyth h
    have hsq : dist w₀.1 (h • w₀.1) ^ 2 ≤ (dist w₀.1 (actW.smul h w₀).1 + |b h|) ^ 2 := by
      rw [hp, add_sq, sq_abs]
      nlinarith [dist_nonneg (x := w₀.1) (y := (actW.smul h w₀).1), abs_nonneg (b h)]
    nlinarith [dist_nonneg (x := w₀.1) (y := h • w₀.1),
               dist_nonneg (x := w₀.1) (y := (actW.smul h w₀).1), abs_nonneg (b h)]
  -- 2. Finite first moment at `w₀.1` in `Y`, for `b`, and for `actW`
  have hmom_w0Y : μ.HasFiniteFirstMoment w₀.1 :=
    hasFiniteFirstMoment_change_basepoint hiso μ o w₀.1 hmom
  have hdrift_w0Y : HasLinearDrift μ w₀.1 ℓ :=
    hasLinearDrift_change_basepoint hiso μ o w₀.1 hmom ℓ hdrift
  have hmom_W : letI := actW; μ.HasFiniteFirstMoment w₀ :=
    Summable.of_nonneg_of_le (fun h => mul_nonneg (μ.nonneg h) dist_nonneg)
      (fun h => mul_le_mul_of_nonneg_left (hW_le_Y h) (μ.nonneg h)) hmom_w0Y
  have hb_mom : Summable (fun h : H => μ.weight h * |b h|) :=
    Summable.of_nonneg_of_le (fun h => mul_nonneg (μ.nonneg h) (abs_nonneg _))
      (fun h => mul_le_mul_of_nonneg_left (hb_le_Y h) (μ.nonneg h)) hmom_w0Y
  -- 3. Linear drift on `W`
  have hdrift_W : letI := actW; HasLinearDrift μ w₀ ℓ := by
    let _ := actW
    let P := walkSpaceMeasure μ
    have : IsProbabilityMeasure P := isProbabilityMeasure_walkSpaceMeasure μ
    have hb_zero := symmetric_hom_drift_zero μ hsym b hb_one hb_mul hb_mom
    have hdiff : Tendsto (fun n : ℕ =>
        walkExpectedDist μ w₀ n / (n : ℝ) - walkExpectedDist μ w₀.1 n / (n : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hb_zero
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn_pos]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      dsimp [walkExpectedDist]
      have hintW := integrable_dist_walkPos μ w₀ hisoW hmom_W n
      have hintY := integrable_dist_walkPos μ w₀.1 hiso hmom_w0Y n
      have hint_b : Integrable (fun ω => |b (walkPos ω n)|) P :=
        Integrable.mono' hintY
          ((measurable_from_top (f := fun g => |b g|)).comp (measurable_walkPos n)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact hb_le_Y (walkPos ω n))
      rw [← integral_sub hintW hintY]
      calc |∫ ω, (dist w₀ (actW.smul (walkPos ω n) w₀) - dist w₀.1 (walkPos ω n • w₀.1)) ∂P|
          ≤ ∫ ω, |dist w₀ (actW.smul (walkPos ω n) w₀) - dist w₀.1 (walkPos ω n • w₀.1)| ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, |b (walkPos ω n)| ∂P := by
            refine integral_mono (hintW.sub hintY).abs hint_b fun ω => ?_
            rw [abs_le]
            have h1 := hW_le_Y (walkPos ω n)
            have h2 := hY_le_W_add_b (walkPos ω n)
            change -|b (walkPos ω n)| ≤
                dist w₀.1 (actW.smul (walkPos ω n) w₀).1 - dist w₀.1 (walkPos ω n • w₀.1) ∧
              dist w₀.1 (actW.smul (walkPos ω n) w₀).1 - dist w₀.1 (walkPos ω n • w₀.1) ≤
                |b (walkPos ω n)|
            constructor <;> linarith
    have hsum := hdrift_w0Y.add hdiff
    simpa [HasLinearDrift] using hsum
  exact ⟨hisoW, hmom_W, hdrift_W⟩

end StabilizeDrift

/-! ### Section 2: Iterated Parallel-Set Splitting -/

section IteratedParallelSet

/-- A closed geodesically convex subset of a CAT(0) space is itself CAT(0). -/
lemma isClosedConvex_isCAT0 {Y : Type*} [MetricSpace Y] (hcat : IsCAT0 Y)
    {W : Set Y} (hW : IsClosedConvex W) : IsCAT0 W := by
  classical
  refine ⟨fun x y => ?_, fun x y z γ η hγ hη t ht u hu => ?_⟩
  · obtain ⟨γ, hγ⟩ := hcat.1 x.1 y.1
    refine ⟨fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        ⟨γ t, hW.2 x.1 x.2 y.1 y.2 γ hγ t ht⟩ else x, ?_, ?_, ?_⟩
    · simp [hγ.1]
    · simp [hγ.2.1]
    · intro s hs t ht
      simp only [hs, ht, ↓reduceDIte]
      exact hγ.2.2 s hs t ht
  · have hγ' : IsGeodesicSegment x.1 y.1 (fun s => (γ s).1) :=
      ⟨congrArg Subtype.val hγ.1, congrArg Subtype.val hγ.2.1,
       fun s hs s' hs' => hγ.2.2 s hs s' hs'⟩
    have hη' : IsGeodesicSegment x.1 z.1 (fun s => (η s).1) :=
      ⟨congrArg Subtype.val hη.1, congrArg Subtype.val hη.2.1,
       fun s hs s' hs' => hη.2.2 s hs s' hs'⟩
    exact hcat.2 x.1 y.1 z.1 (fun s => (γ s).1) (fun s => (η s).1) hγ' hη' t ht u hu

/-- A closed subset of a proper metric space is proper. -/
lemma isClosedConvex_properSpace {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {W : Set Y} (hW : IsClosedConvex W) : ProperSpace W :=
  ⟨fun x r => by
    have hsub : Subtype.val '' Metric.closedBall x r = W ∩ Metric.closedBall x.1 r := by
      ext y
      simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨z, hz⟩, hzr, rfl⟩; exact ⟨hz, hzr⟩
      · rintro ⟨hyW, hyr⟩; exact ⟨⟨y, hyW⟩, hyr, rfl⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hsub]
    exact (isCompact_closedBall x.1 r).inter_left hW.1⟩

/-- Basepoint-change existence of an asymptotic ray in a proper CAT(0) space. -/
lemma exists_asymptotic_ray_basepoint {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) (o₁ o₂ : Y) (ξ : GeodesicRay o₁) :
    ∃ η : GeodesicRay o₂, ∀ t : NNReal, dist (η t) (ξ t) ≤ dist o₂ o₁ := by
  have hinf : Tendsto (fun n : ℕ => dist o₂ (ξ n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + dist o₂ o₁)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist o₁ (ξ n) = (n : ℝ) := by simpa using ray_dist_zero ξ n
    have htri := dist_triangle o₁ o₂ (ξ n)
    rw [dist_comm o₁ o₂] at htri
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  obtain ⟨φ, η, hφ, hlim⟩ := exists_tendstoRay_subseq hcat hinf
  refine ⟨η, fun t => ?_⟩
  have hlim_t := ((tendstoRay_iff_rayProj hcat).mp hlim).2 t
  have hdist_lim : Tendsto (fun n => dist (rayProj hcat o₂ (ξ (φ n)) t) (ξ t))
      atTop (nhds (dist (η t) (ξ t))) := hlim_t.dist tendsto_const_nhds
  have h_rhs_lim : Tendsto (fun n : ℕ => dist o₂ o₁ + ((t : ℝ) / (φ n : ℝ)) * dist o₂ o₁)
      atTop (nhds (dist o₂ o₁)) := by
    have hdiv : Tendsto (fun n : ℕ => ((t : ℝ) / (φ n : ℝ)) * dist o₂ o₁) atTop (nhds 0) := by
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
  let d_n : ℝ := dist o₂ (ξ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := hφ_pos
  have hn_d' : (t : ℝ) + 1 ≤ d_n := hn_d
  have hdn_pos : 0 < d_n := lt_of_lt_of_le (by linarith [t.coe_nonneg]) hn_d'
  have ht_dn : (t : ℝ) ≤ d_n := by linarith
  have hseg1 := geoSeg_spec hcat o₂ (ξ m)
  have hseg2 := seg_of_ray ξ m
  have hu : (t : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.coe_nonneg hm_pos.le, (div_le_one hm_pos).mpr ht_le⟩
  have hconv := cat0_dist_convex hcat hseg1 hseg2 hu
  have hζu : Real.toNNReal ((t : ℝ) / (m : ℝ) * (m : ℝ)) = t := by
    rw [div_mul_cancel₀ _ hm_pos.ne', Real.toNNReal_coe]
  rw [dist_self, mul_zero, add_zero, hζu] at hconv
  have hconv' : dist (geoSeg hcat o₂ (ξ m) ((t : ℝ) / m)) (ξ t) ≤ dist o₂ o₁ :=
    hconv.trans (by nlinarith [hu.1, dist_nonneg (x := o₂) (y := o₁)])
  have hmin : min 1 ((t : ℝ) / d_n) = (t : ℝ) / d_n := min_eq_right ((div_le_one hdn_pos).mpr ht_dn)
  have hseg_diff : dist (rayProj hcat o₂ (ξ m) t) (geoSeg hcat o₂ (ξ m) ((t : ℝ) / m)) ≤
      ((t : ℝ) / m) * dist o₂ o₁ := by
    rw [rayProj, hmin, hseg1.2.2 _ ⟨div_nonneg t.coe_nonneg hdn_pos.le, (div_le_one hdn_pos).mpr ht_dn⟩
      _ hu]
    have hdm : |d_n - (m : ℝ)| ≤ dist o₂ o₁ := by
      have hm_eq : dist o₁ (ξ m) = (m : ℝ) := ray_dist_zero ξ m
      have h1 : d_n ≤ dist o₂ o₁ + (m : ℝ) := by
        simpa [d_n, hm_eq] using dist_triangle o₂ o₁ (ξ m)
      have h2 : (m : ℝ) ≤ dist o₂ o₁ + d_n := by
        have := dist_triangle o₁ o₂ (ξ m)
        rw [dist_comm o₁ o₂, hm_eq] at this
        exact this
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have halg : |(t : ℝ) / d_n - (t : ℝ) / (m : ℝ)| * d_n = ((t : ℝ) / (m : ℝ)) * |d_n - (m : ℝ)| := by
      have heq : (t : ℝ) / d_n - (t : ℝ) / (m : ℝ) = -(((t : ℝ) / (m : ℝ)) * (d_n - (m : ℝ)) / d_n) := by
        field_simp [hdn_pos.ne', hm_pos.ne']; ring
      rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg (div_nonneg t.coe_nonneg hm_pos.le),
        abs_of_pos hdn_pos, div_mul_cancel₀ _ hdn_pos.ne']
    rw [halg]
    exact mul_le_mul_of_nonneg_left hdm (div_nonneg t.coe_nonneg hm_pos.le)
  calc dist (rayProj hcat o₂ (ξ (φ n)) t) (ξ t)
      ≤ dist (rayProj hcat o₂ (ξ m) t) (geoSeg hcat o₂ (ξ m) ((t : ℝ) / m)) +
          dist (geoSeg hcat o₂ (ξ m) ((t : ℝ) / m)) (ξ t) := dist_triangle _ _ _
    _ ≤ ((t : ℝ) / m) * dist o₂ o₁ + dist o₂ o₁ := add_le_add hseg_diff hconv'
    _ = dist o₂ o₁ + ((t : ℝ) / (φ n : ℝ)) * dist o₂ o₁ := by simp [m]; ring

/-- Rays at bounded Hausdorff distance in a closed convex subset `W ⊆ Y` have identical Tits angle. -/
lemma titsAngle_eq_of_bdd_dist {Y : Type*} [MetricSpace Y] (hcat : IsCAT0 Y)
    {W : Set Y} (hW : IsClosedConvex W) {o : Y} {w₀ : W}
    {ξ₁ ξ₂ : GeodesicRay w₀} {η₁ η₂ : GeodesicRay o}
    (h1 : ∃ C₁ : ℝ, ∀ t : NNReal, dist (ξ₁ t).1 (η₁ t) ≤ C₁)
    (h2 : ∃ C₂ : ℝ, ∀ t : NNReal, dist (ξ₂ t).1 (η₂ t) ≤ C₂) :
    titsAngle η₁ η₂ = titsAngle ξ₁ ξ₂ := by
  have hcatW := isClosedConvex_isCAT0 hcat hW
  rcases h1 with ⟨C₁, hC₁⟩
  rcases h2 with ⟨C₂, hC₂⟩
  let C : ℝ := max 0 C₁ + max 0 C₂
  have hC_nn : 0 ≤ C := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have h1' : ∀ t : NNReal, dist (ξ₁ t).1 (η₁ t) ≤ max 0 C₁ := fun t => (hC₁ t).trans (le_max_right _ _)
  have h2' : ∀ t : NNReal, dist (ξ₂ t).1 (η₂ t) ≤ max 0 C₂ := fun t => (hC₂ t).trans (le_max_right _ _)
  have hle₁ :
      (⨆ t : Set.Ioi (0 : ℝ), dist (η₁ ⟨t.1, t.2.le⟩) (η₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤
      (⨆ t : Set.Ioi (0 : ℝ), dist (ξ₁ ⟨t.1, t.2.le⟩) (ξ₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    let S := ⨆ t : Set.Ioi (0 : ℝ), dist (ξ₁ ⟨t.1, t.2.le⟩) (ξ₂ ⟨t.1, t.2.le⟩) / (2 * t.1)
    refine ciSup_le fun t => le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max t.1 (C / ε))
    have htM : t.1 ≤ (M : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM)
    have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le t.2 htM
    have hmono := titsAngle_ratio_mono hcat η₁ η₂ (s := t) (t := ⟨(M : ℝ), hMpos⟩) htM
    let M' : NNReal := ⟨(M : ℝ), hMpos.le⟩
    have htri : dist (η₁ M') (η₂ M') ≤ dist (ξ₁ M') (ξ₂ M') + C := by
      have h4 := dist_triangle4 (η₁ M') (ξ₁ M').1 (ξ₂ M').1 (η₂ M')
      rw [dist_comm (η₁ M') (ξ₁ M').1] at h4
      have h1M := h1' M'
      have h2M := h2' M'
      change dist (η₁ M') (η₂ M') ≤ dist (ξ₁ M').1 (ξ₂ M').1 + C
      linarith
    have hleS : dist (ξ₁ M') (ξ₂ M') / (2 * (M : ℝ)) ≤ S :=
      le_ciSup (titsAngle_ratio_bddAbove ξ₁ ξ₂) ⟨(M : ℝ), hMpos⟩
    have hCε : C / (2 * (M : ℝ)) ≤ ε := by
      have hgt : C / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
      have hmul := (div_lt_iff₀ hε).mp hgt
      rw [div_le_iff₀ (show (0 : ℝ) < 2 * (M : ℝ) by linarith)]
      nlinarith [hC_nn, hMpos]
    have hsplit : (dist (ξ₁ M') (ξ₂ M') + C) / (2 * (M : ℝ)) =
        dist (ξ₁ M') (ξ₂ M') / (2 * (M : ℝ)) + C / (2 * (M : ℝ)) := add_div _ _ _
    exact hmono.trans ((div_le_div_of_nonneg_right htri (by linarith)).trans (by linarith))
  have hle₂ :
      (⨆ t : Set.Ioi (0 : ℝ), dist (ξ₁ ⟨t.1, t.2.le⟩) (ξ₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤
      (⨆ t : Set.Ioi (0 : ℝ), dist (η₁ ⟨t.1, t.2.le⟩) (η₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    let S := ⨆ t : Set.Ioi (0 : ℝ), dist (η₁ ⟨t.1, t.2.le⟩) (η₂ ⟨t.1, t.2.le⟩) / (2 * t.1)
    refine ciSup_le fun t => le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max t.1 (C / ε))
    have htM : t.1 ≤ (M : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM)
    have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le t.2 htM
    have hmono := titsAngle_ratio_mono hcatW ξ₁ ξ₂ (s := t) (t := ⟨(M : ℝ), hMpos⟩) htM
    let M' : NNReal := ⟨(M : ℝ), hMpos.le⟩
    have htri : dist (ξ₁ M') (ξ₂ M') ≤ dist (η₁ M') (η₂ M') + C := by
      have h4 := dist_triangle4 (ξ₁ M').1 (η₁ M') (η₂ M') (ξ₂ M').1
      rw [dist_comm (η₂ M') (ξ₂ M').1] at h4
      have h1M := h1' M'
      have h2M := h2' M'
      change dist (ξ₁ M').1 (ξ₂ M').1 ≤ dist (η₁ M') (η₂ M') + C
      linarith
    have hleS : dist (η₁ M') (η₂ M') / (2 * (M : ℝ)) ≤ S :=
      le_ciSup (titsAngle_ratio_bddAbove η₁ η₂) ⟨(M : ℝ), hMpos⟩
    have hCε : C / (2 * (M : ℝ)) ≤ ε := by
      have hgt : C / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
      have hmul := (div_lt_iff₀ hε).mp hgt
      rw [div_le_iff₀ (show (0 : ℝ) < 2 * (M : ℝ) by linarith)]
      nlinarith [hC_nn, hMpos]
    have hsplit : (dist (η₁ M') (η₂ M') + C) / (2 * (M : ℝ)) =
        dist (η₁ M') (η₂ M') / (2 * (M : ℝ)) + C / (2 * (M : ℝ)) := add_div _ _ _
    exact hmono.trans ((div_le_div_of_nonneg_right htri (by linarith)).trans (by linarith))
  unfold titsAngle
  rw [le_antisymm hle₁ hle₂]

/-- Append a real coordinate to `EuclideanSpace ℝ (Fin r)`. -/
private noncomputable def snocVec {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (r + 1)) :=
  (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (Fin.snoc (EuclideanSpace.equiv (Fin r) ℝ u) s)

/-- Drop the last coordinate of `EuclideanSpace ℝ (Fin (r + 1))`. -/
private noncomputable def initVec {r : ℕ} (v : EuclideanSpace ℝ (Fin (r + 1))) :
    EuclideanSpace ℝ (Fin r) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm (Fin.init (EuclideanSpace.equiv (Fin (r + 1)) ℝ v))

private lemma snocVec_apply_castSucc {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (s : ℝ) (a : Fin r) :
    snocVec u s a.castSucc = u a := by
  simp [snocVec, Fin.snoc_castSucc]

private lemma snocVec_apply_last {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (s : ℝ) :
    snocVec u s (Fin.last r) = s := by
  simp [snocVec, Fin.snoc_last]

private lemma initVec_apply {r : ℕ} (v : EuclideanSpace ℝ (Fin (r + 1))) (a : Fin r) :
    initVec v a = v a.castSucc := by
  simp [initVec, Fin.init_def]

private lemma snocVec_init_last {r : ℕ} (v : EuclideanSpace ℝ (Fin (r + 1))) :
    snocVec (initVec v) (v (Fin.last r)) = v := by
  ext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · exact snocVec_apply_last _ _
  · rw [snocVec_apply_castSucc, initVec_apply]

private lemma snocVec_zero {r : ℕ} : snocVec (0 : EuclideanSpace ℝ (Fin r)) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [snocVec_apply_last]
  · simp [snocVec_apply_castSucc]

private lemma snocVec_add {r : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin r)) (s₁ s₂ : ℝ) :
    snocVec u₁ s₁ + snocVec u₂ s₂ = snocVec (u₁ + u₂) (s₁ + s₂) := by
  ext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [snocVec_apply_last]
  · simp [snocVec_apply_castSucc]

private lemma snocVec_single_castSucc {r : ℕ} (a : Fin r) (s : ℝ) :
    snocVec (s • EuclideanSpace.single a (1 : ℝ)) 0 = s • EuclideanSpace.single a.castSucc (1 : ℝ) := by
  ext i
  refine Fin.lastCases ?_ (fun b => ?_) i
  · rw [snocVec_apply_last]
    have hne : Fin.last r ≠ a.castSucc := Fin.castSucc_ne_last a |>.symm
    simp [hne]
  · rw [snocVec_apply_castSucc]
    by_cases h : b = a
    · subst h; simp
    · have h' : b.castSucc ≠ a.castSucc := fun hc => h (Fin.castSucc_injective r hc)
      simp [h, h']

private lemma snocVec_zero_eq_single_last {r : ℕ} (s : ℝ) :
    snocVec (0 : EuclideanSpace ℝ (Fin r)) s = s • EuclideanSpace.single (Fin.last r) (1 : ℝ) := by
  ext i
  refine Fin.lastCases ?_ (fun b => ?_) i
  · simp [snocVec_apply_last]
  · rw [snocVec_apply_castSucc]
    have hne : b.castSucc ≠ Fin.last r := Fin.castSucc_ne_last b
    simp [hne]

private lemma dist_snocVec_sq {r : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin r)) (s₁ s₂ : ℝ) :
    dist (snocVec u₁ s₁) (snocVec u₂ s₂) ^ 2 = dist u₁ u₂ ^ 2 + (s₁ - s₂) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [snocVec_apply_castSucc]
  · simp [snocVec_apply_last]

private lemma norm_snocVec_sq {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (s : ℝ) :
    ‖snocVec u s‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 := by
  have h := dist_snocVec_sq u 0 s 0
  rw [snocVec_zero, dist_zero_right, dist_zero_right, sub_zero] at h
  exact h

/-- Strong inductive version of `iterated_parallel_set_split`, additionally tracking the
translation homomorphism `β` and the flat-absorption property needed for the inductive step. -/
private theorem iterated_parallel_set_split_aux
    (hpar : ParallelSetPublishedInputs)
    {Y H : Type} [MetricSpace Y] [ProperSpace Y] [Group H] [Countable H] [MulAction H Y]
    (hcat : IsCAT0 Y) (o : Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hmom : μ.HasFiniteFirstMoment o)
    (ℓ : ℝ) (hdrift : HasLinearDrift μ o ℓ) :
    ∀ (r : ℕ) (F : EuclideanSpace ℝ (Fin r) → Y) (_hF : IsFlat r F)
      (η η' : Fin r → GeodesicRay o)
      (_hF_end : ∀ a : Fin r,
        LineHasEndpoints (fun s : ℝ => F (s • EuclideanSpace.single a 1)) (η a) (η' a))
      (_hH_fix : ∀ a : Fin r, ∀ h : H, BoundaryFixes h (η a) ∧ BoundaryFixes h (η' a)),
      ∃ (W : Set Y) (hW_cc : IsClosedConvex W) (w₀ : W) (actW : MulAction H W)
        (hisoW : ∀ h : H, Isometry (fun w : W => actW.smul h w))
        (P_emb : EuclideanSpace ℝ (Fin r) → W → Y)
        (β : H →* Multiplicative (EuclideanSpace ℝ (Fin r)))
        (Φ : GeodesicRay w₀ ≃
          {q : GeodesicRay o | ∀ a : Fin r, q ∈ BuildingLink titsAngle (η a) (η' a)}),
        (∀ w : W, P_emb 0 w = w.1) ∧
        (∀ u : EuclideanSpace ℝ (Fin r), P_emb u w₀ = F u) ∧
        (∀ u v : EuclideanSpace ℝ (Fin r), ∀ x y : W,
          dist (P_emb u x) (P_emb v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2) ∧
        (∀ (h : H) (u : EuclideanSpace ℝ (Fin r)) (w : W),
          h • P_emb u w = P_emb (u + Multiplicative.toAdd (β h)) (actW.smul h w)) ∧
        (letI := actW; μ.HasFiniteFirstMoment w₀) ∧
        (letI := actW; HasLinearDrift μ w₀ ℓ) ∧
        (∀ ξ : GeodesicRay w₀, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t).1 ((Φ ξ).1 t) ≤ C) ∧
        (∀ ξ₁ ξ₂ : GeodesicRay w₀, titsAngle (Φ ξ₁).1 (Φ ξ₂).1 = titsAngle ξ₁ ξ₂) ∧
        (∀ (h : H) (ξ : GeodesicRay w₀),
          letI := actW
          letI : ProperSpace W := isClosedConvex_properSpace hW_cc
          (Φ (Boundary.boundaryAct (isClosedConvex_isCAT0 hcat hW_cc) hisoW w₀ h ξ)).1 =
            Boundary.boundaryAct hcat hiso o h (Φ ξ).1) ∧
        (∀ G : EuclideanSpace ℝ (Fin r) → Y, IsFlat r G →
          (∀ a : Fin r,
            LineHasEndpoints (fun s : ℝ => G (s • EuclideanSpace.single a 1)) (η a) (η' a)) →
          (∀ u : EuclideanSpace ℝ (Fin r),
            dist (G u) (F 0) ^ 2 = ‖u‖ ^ 2 + dist (G 0) (F 0) ^ 2) →
          ∃ hG0 : G 0 ∈ W, ∀ u : EuclideanSpace ℝ (Fin r), P_emb u ⟨G 0, hG0⟩ = G u) := by
  intro r
  induction r with
  | zero =>
    intro F _hF η η' _hF_end _hH_fix
    let W : Set Y := Set.univ
    have hW_cc : IsClosedConvex W := ⟨isClosed_univ, fun _ _ _ _ _ _ _ _ => trivial⟩
    let w₀ : W := ⟨F 0, trivial⟩
    let actW : MulAction H W :=
      { smul := fun h w => ⟨h • w.1, trivial⟩
        one_smul := fun w => Subtype.ext (one_smul H w.1)
        mul_smul := fun g h w => Subtype.ext (mul_smul g h w.1) }
    have hisoW : ∀ h : H, Isometry (fun w : W => actW.smul h w) := fun h =>
      Isometry.of_dist_eq fun x y => (hiso h).dist_eq x.1 y.1
    let P_emb : EuclideanSpace ℝ (Fin 0) → W → Y := fun _ w => w.1
    let β : H →* Multiplicative (EuclideanSpace ℝ (Fin 0)) := 1
    -- Basepoint-change equivalence `GeodesicRay w₀ ≃ {q : GeodesicRay o | ∀ a : Fin 0, ...}`
    let toY : GeodesicRay w₀ → GeodesicRay (F 0) := fun ξ =>
      ⟨fun t => (ξ t).1, congrArg Subtype.val ξ.map_zero', fun s t => ξ.dist_eq s t⟩
    let fromY : GeodesicRay (F 0) → GeodesicRay w₀ := fun ξ =>
      ⟨fun t => ⟨ξ t, trivial⟩, Subtype.ext ξ.map_zero', fun s t => ξ.dist_eq s t⟩
    let fwd : GeodesicRay w₀ → GeodesicRay o := fun ξ =>
      Classical.choose (exists_asymptotic_ray_basepoint hcat (F 0) o (toY ξ))
    have hfwd : ∀ ξ : GeodesicRay w₀, ∀ t : NNReal, dist (fwd ξ t) (ξ t).1 ≤ dist o (F 0) :=
      fun ξ => Classical.choose_spec (exists_asymptotic_ray_basepoint hcat (F 0) o (toY ξ))
    let bwd : GeodesicRay o → GeodesicRay w₀ := fun q =>
      fromY (Classical.choose (exists_asymptotic_ray_basepoint hcat o (F 0) q))
    have hbwd : ∀ q : GeodesicRay o, ∀ t : NNReal, dist (bwd q t).1 (q t) ≤ dist (F 0) o :=
      fun q => Classical.choose_spec (exists_asymptotic_ray_basepoint hcat o (F 0) q)
    let Φ : GeodesicRay w₀ ≃
        {q : GeodesicRay o | ∀ a : Fin 0, q ∈ BuildingLink titsAngle (η a) (η' a)} :=
      { toFun := fun ξ => ⟨fwd ξ, fun a => Fin.elim0 a⟩
        invFun := fun q => bwd q.1
        left_inv := fun ξ => by
          refine ray_eq_of_bdd_dist (isClosedConvex_isCAT0 hcat hW_cc)
            ⟨dist (F 0) o + dist o (F 0), fun t => ?_⟩
          change dist (bwd (fwd ξ) t).1 (ξ t).1 ≤ _
          exact (dist_triangle _ (fwd ξ t) _).trans (add_le_add (hbwd (fwd ξ) t) (hfwd ξ t))
        right_inv := fun q => by
          apply Subtype.ext
          refine ray_eq_of_bdd_dist hcat ⟨dist o (F 0) + dist (F 0) o, fun t => ?_⟩
          exact (dist_triangle _ (bwd q.1 t).1 _).trans (add_le_add (hfwd (bwd q.1) t) (hbwd q.1 t)) }
    have hΦ_bdd : ∀ ξ : GeodesicRay w₀, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t).1 ((Φ ξ).1 t) ≤ C :=
      fun ξ => ⟨dist o (F 0), fun t => by rw [dist_comm]; exact hfwd ξ t⟩
    have hmom_w0 : letI := actW; μ.HasFiniteFirstMoment w₀ := by
      have h := hasFiniteFirstMoment_change_basepoint hiso μ o (F 0) hmom
      exact h
    have hdrift_w0 : letI := actW; HasLinearDrift μ w₀ ℓ := by
      have h := hasLinearDrift_change_basepoint hiso μ o (F 0) hmom ℓ hdrift
      exact h
    refine ⟨W, hW_cc, w₀, actW, hisoW, P_emb, β, Φ,
      fun _ => rfl,
      fun u => by
        have hu : u = 0 := Subsingleton.elim u 0
        rw [hu],
      fun u v x y => by
        have huv : u = v := Subsingleton.elim u v
        simp [P_emb, huv],
      fun h u w => rfl,
      hmom_w0, hdrift_w0, hΦ_bdd,
      fun ξ₁ ξ₂ => titsAngle_eq_of_bdd_dist hcat hW_cc (hΦ_bdd ξ₁) (hΦ_bdd ξ₂),
      fun h ξ => ?_,
      fun G _ _ _ => ⟨trivial, fun u => by
        have hu : u = 0 := Subsingleton.elim u 0
        rw [hu]⟩⟩
    let _ := actW
    let _ : ProperSpace W := isClosedConvex_properSpace hW_cc
    have hcatW := isClosedConvex_isCAT0 hcat hW_cc
    rcases hΦ_bdd ξ with ⟨C₁, hC₁⟩
    rcases hΦ_bdd (Boundary.boundaryAct hcatW hisoW w₀ h ξ) with ⟨C₂, hC₂⟩
    refine Boundary.boundaryAct_unique hcat hiso o h (Φ ξ).1
      (Φ (Boundary.boundaryAct hcatW hisoW w₀ h ξ)).1
      ⟨C₂ + dist w₀ (actW.smul h w₀) + C₁, fun t => ?_⟩
    have ha : dist ((Φ (Boundary.boundaryAct hcatW hisoW w₀ h ξ)).1 t)
        ((Boundary.boundaryAct hcatW hisoW w₀ h ξ) t).1 ≤ C₂ := by
      rw [dist_comm]; exact hC₂ t
    have hb : dist ((Boundary.boundaryAct hcatW hisoW w₀ h ξ) t).1 (h • (ξ t).1) ≤
        dist w₀ (actW.smul h w₀) :=
      Boundary.dist_boundaryAct_le hcatW hisoW w₀ h ξ t
    have hc : dist (h • (ξ t).1) (h • ((Φ ξ).1 t)) ≤ C₁ := by
      rw [(hiso h).dist_eq]; exact hC₁ t
    have htri := dist_triangle4 ((Φ (Boundary.boundaryAct hcatW hisoW w₀ h ξ)).1 t)
      ((Boundary.boundaryAct hcatW hisoW w₀ h ξ) t).1 (h • (ξ t).1) (h • ((Φ ξ).1 t))
    linarith
  | succ r ih =>
    intro F hF η η' hF_end hH_fix
    -- Step 1: Apply IH to the `r`-subflat `u ↦ F (snocVec u 0)`.
    let F_r : EuclideanSpace ℝ (Fin r) → Y := fun u => F (snocVec u 0)
    have hF_r : IsFlat r F_r := Isometry.of_dist_eq fun u v => by
      dsimp [F_r]
      rw [hF.dist_eq]
      have hsq := dist_snocVec_sq u v 0 0
      rw [sub_self, zero_pow (by norm_num), add_zero] at hsq
      nlinarith [dist_nonneg (x := snocVec u 0) (y := snocVec v 0), dist_nonneg (x := u) (y := v)]
    let η_r : Fin r → GeodesicRay o := fun a => η a.castSucc
    let η'_r : Fin r → GeodesicRay o := fun a => η' a.castSucc
    have hF_r_end : ∀ a : Fin r,
        LineHasEndpoints (fun s : ℝ => F_r (s • EuclideanSpace.single a 1)) (η_r a) (η'_r a) := by
      intro a
      simpa [F_r, η_r, η'_r, snocVec_single_castSucc] using hF_end a.castSucc
    have hH_r_fix : ∀ a : Fin r, ∀ h : H, BoundaryFixes h (η_r a) ∧ BoundaryFixes h (η'_r a) :=
      fun a h => hH_fix a.castSucc h
    obtain ⟨W_r, hW_r_cc, w₀_r, actW_r, hisoW_r, P_emb_r, β_r, Φ_r,
      hP_r_zero, hP_r_flat, hP_r_dist, hP_r_equiv, hW_r_mom, hW_r_drift,
      hΦ_r_bdd, hΦ_r_ang, hΦ_r_equiv, hP_r_absorb⟩ :=
      ih F_r hF_r η_r η'_r hF_r_end hH_r_fix
    have hF_r0 : F_r 0 = F 0 := by dsimp [F_r]; rw [snocVec_zero]
    have hw0_r_eq : w₀_r.1 = F 0 := by
      rw [← hP_r_zero w₀_r, hP_r_flat 0, hF_r0]
    -- Step 2: Absorb every slice `u ↦ F (snocVec u s)` into `P_emb_r`.
    have hslice : ∀ s : ℝ, ∃ hmem : F (snocVec 0 s) ∈ W_r,
        ∀ u : EuclideanSpace ℝ (Fin r), P_emb_r u ⟨F (snocVec 0 s), hmem⟩ = F (snocVec u s) := by
      intro s
      let G_s : EuclideanSpace ℝ (Fin r) → Y := fun u => F (snocVec u s)
      have hGs_flat : IsFlat r G_s := Isometry.of_dist_eq fun u v => by
        dsimp [G_s]; rw [hF.dist_eq]
        have hsq := dist_snocVec_sq u v s s
        rw [sub_self, zero_pow (by norm_num), add_zero] at hsq
        nlinarith [dist_nonneg (x := snocVec u s) (y := snocVec v s), dist_nonneg (x := u) (y := v)]
      have hGs_end : ∀ a : Fin r,
          LineHasEndpoints (fun t : ℝ => G_s (t • EuclideanSpace.single a 1)) (η_r a) (η'_r a) := by
        intro a
        have hdist_const : ∀ t : ℝ,
            dist (G_s (t • EuclideanSpace.single a 1)) (F_r (t • EuclideanSpace.single a 1)) = |s| := by
          intro t
          dsimp [G_s, F_r]
          rw [hF.dist_eq]
          have hsq := dist_snocVec_sq (t • EuclideanSpace.single a (1 : ℝ))
            (t • EuclideanSpace.single a (1 : ℝ)) s 0
          rw [dist_self, zero_pow (by norm_num), zero_add, sub_zero, ← sq_abs s] at hsq
          nlinarith [dist_nonneg (x := snocVec (t • EuclideanSpace.single a (1 : ℝ)) s)
                       (y := snocVec (t • EuclideanSpace.single a (1 : ℝ)) 0), abs_nonneg s]
        rcases hF_r_end a with ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
        refine ⟨⟨|s| + C₁, fun t => ?_⟩, ⟨|s| + C₂, fun t => ?_⟩⟩
        · exact (dist_triangle _ (F_r ((t : ℝ) • EuclideanSpace.single a 1)) _).trans
            (add_le_add (hdist_const (t : ℝ)).le (hC₁ t))
        · exact (dist_triangle _ (F_r ((-(t : ℝ)) • EuclideanSpace.single a 1)) _).trans
            (add_le_add (hdist_const (-(t : ℝ))).le (hC₂ t))
      have hGs_orth : ∀ u : EuclideanSpace ℝ (Fin r),
          dist (G_s u) (F_r 0) ^ 2 = ‖u‖ ^ 2 + dist (G_s 0) (F_r 0) ^ 2 := by
        intro u
        dsimp [G_s, F_r]
        rw [hF.dist_eq, hF.dist_eq, snocVec_zero, dist_zero_right, dist_zero_right,
            norm_snocVec_sq, norm_snocVec_sq, norm_zero, zero_pow (by norm_num), zero_add]
      exact hP_r_absorb G_s hGs_flat hGs_end hGs_orth
    -- Step 3: Build the last coordinate line `σ_W` and its rays `η_W, η'_W` inside `W_r`.
    let _ : MulAction H W_r := actW_r
    let _ : ProperSpace W_r := isClosedConvex_properSpace hW_r_cc
    have hcatW_r : IsCAT0 W_r := isClosedConvex_isCAT0 hcat hW_r_cc
    let σ_W : ℝ → W_r := fun s => ⟨F (snocVec 0 s), (hslice s).1⟩
    have hσ_W_line : IsGeodesicLine σ_W := fun s t => by
      change dist (F (snocVec 0 s)) (F (snocVec 0 t)) = |s - t|
      rw [hF.dist_eq]
      have hsq := dist_snocVec_sq (0 : EuclideanSpace ℝ (Fin r)) 0 s t
      rw [dist_self, zero_pow (by norm_num), zero_add, ← sq_abs (s - t)] at hsq
      nlinarith [dist_nonneg (x := snocVec (0 : EuclideanSpace ℝ (Fin r)) s)
                   (y := snocVec (0 : EuclideanSpace ℝ (Fin r)) t), abs_nonneg (s - t)]
    have hσ_W_zero : σ_W 0 = w₀_r := Subtype.ext (by
      change F (snocVec 0 0) = w₀_r.1
      rw [snocVec_zero, hw0_r_eq])
    let η_W : GeodesicRay w₀_r :=
      ⟨fun t => σ_W (t : ℝ), by simpa using hσ_W_zero, fun s t => hσ_W_line s t⟩
    let η'_W : GeodesicRay w₀_r :=
      ⟨fun t => σ_W (-(t : ℝ)), by simpa using hσ_W_zero, fun s t => by
        rw [hσ_W_line, show -(s : ℝ) - -(t : ℝ) = -((s : ℝ) - (t : ℝ)) by ring, abs_neg]⟩
    have hσ_W_end : LineHasEndpoints σ_W η_W η'_W :=
      ⟨⟨0, fun t => by simp [η_W]⟩, ⟨0, fun t => by simp [η'_W]⟩⟩
    have hΦ_r_ηW : (Φ_r η_W).1 = η (Fin.last r) := by
      rcases hΦ_r_bdd η_W with ⟨C₁, hC₁⟩
      rcases (hF_end (Fin.last r)).1 with ⟨C₂, hC₂⟩
      refine ray_eq_of_bdd_dist hcat ⟨C₁ + C₂, fun t => ?_⟩
      have h1 : dist ((Φ_r η_W).1 t) (η_W t).1 ≤ C₁ := by rw [dist_comm]; exact hC₁ t
      have h2 : dist (η_W t).1 (η (Fin.last r) t) ≤ C₂ := by
        change dist (F (snocVec 0 (t : ℝ))) (η (Fin.last r) t) ≤ C₂
        rw [snocVec_zero_eq_single_last]
        exact hC₂ t
      exact (dist_triangle _ (η_W t).1 _).trans (add_le_add h1 h2)
    have hΦ_r_η'W : (Φ_r η'_W).1 = η' (Fin.last r) := by
      rcases hΦ_r_bdd η'_W with ⟨C₁, hC₁⟩
      rcases (hF_end (Fin.last r)).2 with ⟨C₂, hC₂⟩
      refine ray_eq_of_bdd_dist hcat ⟨C₁ + C₂, fun t => ?_⟩
      have h1 : dist ((Φ_r η'_W).1 t) (η'_W t).1 ≤ C₁ := by rw [dist_comm]; exact hC₁ t
      have h2 : dist (η'_W t).1 (η' (Fin.last r) t) ≤ C₂ := by
        change dist (F (snocVec 0 (-(t : ℝ)))) (η' (Fin.last r) t) ≤ C₂
        rw [snocVec_zero_eq_single_last]
        exact hC₂ t
      exact (dist_triangle _ (η'_W t).1 _).trans (add_le_add h1 h2)
    have hH_fix_W : ∀ h : H, BoundaryFixes h η_W ∧ BoundaryFixes h η'_W := by
      intro h
      have hfix_one : ∀ (ξ : GeodesicRay w₀_r) (q : GeodesicRay o),
          (Φ_r ξ).1 = q → BoundaryFixes h q → BoundaryFixes h ξ := by
        intro ξ q hq hfix_q
        have hact_q : Boundary.boundaryAct hcat hiso o h q = q :=
          (Boundary.boundaryAct_unique hcat hiso o h q q hfix_q).symm
        have hact_ξ : Boundary.boundaryAct hcatW_r hisoW_r w₀_r h ξ = ξ := by
          apply Φ_r.injective
          apply Subtype.ext
          rw [hΦ_r_equiv h ξ, hq, hact_q]
        refine ⟨dist w₀_r (h • w₀_r), fun t => ?_⟩
        simpa [hact_ξ] using Boundary.dist_boundaryAct_le hcatW_r hisoW_r w₀_r h ξ t
      exact ⟨hfix_one η_W (η (Fin.last r)) hΦ_r_ηW (hH_fix (Fin.last r) h).1,
             hfix_one η'_W (η' (Fin.last r)) hΦ_r_η'W (hH_fix (Fin.last r) h).2⟩
    -- Step 4: Apply `bh99_cm15_line_split` inside `W_r` to `σ_W`.
    obtain ⟨W_sub, w₀_sub, hw₀_sub, P_sub, β_sub, actW_sub,
      hW_sub_cc, hP_sub_zero, hP_sub_line, hP_sub_dist, hP_sub_equiv,
      hSub_to_link, hLink_to_sub, hSub_all_lines⟩ :=
      hpar.bh99_cm15_line_split W_r H w₀_r σ_W η_W η'_W hcatW_r hisoW_r
        hσ_W_line hσ_W_end hH_fix_W
    have hw₀_sub_eq : w₀_sub = w₀_r := by
      calc w₀_sub = (⟨w₀_sub, hw₀_sub⟩ : W_sub).1 := rfl
        _ = P_sub 0 ⟨w₀_sub, hw₀_sub⟩ := (hP_sub_zero ⟨w₀_sub, hw₀_sub⟩).symm
        _ = σ_W 0 := hP_sub_line 0
        _ = w₀_r := hσ_W_zero
    -- Apply `lemma_stabilize_drift_eq` on `W_r` -> `W_sub`.
    obtain ⟨hisoW_sub, hW_sub_mom, hW_sub_drift⟩ :=
      lemma_stabilize_drift_eq w₀_r hisoW_r μ hsym hW_r_mom ℓ hW_r_drift
        W_sub ⟨w₀_sub, hw₀_sub⟩ P_sub β_sub actW_sub hP_sub_zero hP_sub_dist hP_sub_equiv
    -- Step 5: Push `W_sub ⊆ W_r` back to a closed convex subset `W_next ⊆ Y`.
    let W_next : Set Y := Subtype.val '' W_sub
    have hW_next_closed : IsClosed W_next := by
      have hce : Topology.IsClosedEmbedding (Subtype.val : W_r → Y) :=
        hW_r_cc.1.isClosedEmbedding_subtypeVal
      exact hce.isClosed_iff_image_isClosed.mp hW_sub_cc.1
    have hW_next_conv : IsGeodesicallyConvex W_next := by
      intro x hx y hy γ hγ t ht
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      have hγ_Wr : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ W_r :=
        fun s hs => hW_r_cc.2 x'.1 x'.2 y'.1 y'.2 γ hγ s hs
      let γ_Wr : ℝ → W_r := fun s =>
        if hs : s ∈ Set.Icc (0 : ℝ) 1 then ⟨γ s, hγ_Wr s hs⟩ else x'
      have hγ_Wr_seg : IsGeodesicSegment x' y' γ_Wr := by
        refine ⟨?_, ?_, fun s hs u hu => ?_⟩
        · apply Subtype.ext; simp [γ_Wr, hγ.1]
        · apply Subtype.ext; simp [γ_Wr, hγ.2.1]
        · simp only [γ_Wr, hs, hu, ↓reduceDIte]
          exact hγ.2.2 s hs u hu
      have ht_sub : γ_Wr t ∈ W_sub := hW_sub_cc.2 x' hx' y' hy' γ_Wr hγ_Wr_seg t ht
      exact ⟨γ_Wr t, ht_sub, by dsimp [γ_Wr]; split_ifs; rfl⟩
    have hW_next_cc : IsClosedConvex W_next := ⟨hW_next_closed, hW_next_conv⟩
    -- Canonical isometric bijection `eW : W_next ≃ W_sub`.
    let eW : W_next ≃ W_sub :=
      { toFun := fun w =>
          have hmem : ∃ z ∈ W_sub, z.1 = w.1 := w.2
          ⟨⟨w.1, (Classical.choose hmem).2 |> fun h => by
              have hc := (Classical.choose_spec hmem).2; rw [← hc]; exact h⟩,
           by
              have hc := Classical.choose_spec hmem
              have heq : (⟨w.1, by rw [← hc.2]; exact (Classical.choose hmem).2⟩ : W_r) =
                  Classical.choose hmem := Subtype.ext hc.2.symm
              rw [heq]; exact hc.1⟩
        invFun := fun z => ⟨z.1.1, z.1, z.2, rfl⟩
        left_inv := fun w => Subtype.ext rfl
        right_inv := fun z => Subtype.ext (Subtype.ext rfl) }
    have heW_val : ∀ w : W_next, (eW w).1.1 = w.1 := fun _ => rfl
    have heW_dist : ∀ x y : W_next, dist (eW x) (eW y) = dist x y := fun _ _ => rfl
    let w₀_next : W_next := ⟨w₀_sub.1, w₀_sub, hw₀_sub, rfl⟩
    have heW_w0 : eW w₀_next = ⟨w₀_sub, hw₀_sub⟩ := Subtype.ext (Subtype.ext rfl)
    let actW_next : MulAction H W_next :=
      { smul := fun h w => eW.symm (actW_sub.smul h (eW w))
        one_smul := fun w =>
          (congrArg eW.symm (actW_sub.one_smul (eW w))).trans (Equiv.symm_apply_apply eW w)
        mul_smul := fun g h w => by
          change eW.symm (actW_sub.smul (g * h) (eW w)) =
            eW.symm (actW_sub.smul g (eW (eW.symm (actW_sub.smul h (eW w)))))
          rw [Equiv.apply_symm_apply]
          exact congrArg eW.symm (actW_sub.mul_smul g h (eW w)) }
    have hisoW_next : ∀ h : H, Isometry (fun w : W_next => actW_next.smul h w) := fun h =>
      Isometry.of_dist_eq fun x y => by
        change dist (eW.symm (actW_sub.smul h (eW x))) (eW.symm (actW_sub.smul h (eW y))) = dist x y
        rw [← heW_dist, Equiv.apply_symm_apply, Equiv.apply_symm_apply, (hisoW_sub h).dist_eq,
            heW_dist]
    have hdist_next_sub : ∀ h : H, dist w₀_next (actW_next.smul h w₀_next) =
        dist (⟨w₀_sub, hw₀_sub⟩ : W_sub) (actW_sub.smul h ⟨w₀_sub, hw₀_sub⟩) := fun h => by
      rw [← heW_dist, heW_w0]
      change dist (⟨w₀_sub, hw₀_sub⟩ : W_sub) (eW (eW.symm (actW_sub.smul h (eW w₀_next)))) = _
      rw [Equiv.apply_symm_apply, heW_w0]
    have hW_next_mom : letI := actW_next; μ.HasFiniteFirstMoment w₀_next := by
      change Summable (fun g : H => μ.weight g * dist w₀_next (actW_next.smul g w₀_next))
      have hfun : (fun g : H => μ.weight g * dist w₀_next (actW_next.smul g w₀_next)) =
          (fun g : H => μ.weight g *
            dist (⟨w₀_sub, hw₀_sub⟩ : W_sub) (actW_sub.smul g ⟨w₀_sub, hw₀_sub⟩)) :=
        funext fun g => by rw [hdist_next_sub g]
      rw [hfun]
      exact hW_sub_mom
    have hW_next_drift : letI := actW_next; HasLinearDrift μ w₀_next ℓ := by
      let w₀_sub' : W_sub := ⟨w₀_sub, hw₀_sub⟩
      have hE : ∀ n : ℕ, (letI := actW_next; walkExpectedDist μ w₀_next n) =
          (letI := actW_sub; walkExpectedDist μ w₀_sub' n) := fun n => by
        dsimp [walkExpectedDist]
        exact integral_congr_ae (Eventually.of_forall fun ω => hdist_next_sub (walkPos ω n))
      simpa [HasLinearDrift, hE] using hW_sub_drift
    -- Step 6: Build `P_emb_next` and `β_next`.
    let P_emb_next : EuclideanSpace ℝ (Fin (r + 1)) → W_next → Y :=
      fun v w => P_emb_r (initVec v) (P_sub (v (Fin.last r)) (eW w))
    let β_next : H →* Multiplicative (EuclideanSpace ℝ (Fin (r + 1))) :=
      { toFun := fun h =>
          Multiplicative.ofAdd (snocVec (Multiplicative.toAdd (β_r h)) (Multiplicative.toAdd (β_sub h)))
        map_one' := by simp [snocVec_zero]
        map_mul' := fun g h => by
          simp only [map_mul, toAdd_mul, ← snocVec_add]
          rfl }
    have hP_next_zero : ∀ w : W_next, P_emb_next 0 w = w.1 := fun w => by
      dsimp [P_emb_next]
      have hi0 : initVec (0 : EuclideanSpace ℝ (Fin (r + 1))) = 0 := by
        ext a; simp [initVec_apply]
      rw [hi0, hP_r_zero, hP_sub_zero, heW_val]
    have hP_next_flat : ∀ v : EuclideanSpace ℝ (Fin (r + 1)), P_emb_next v w₀_next = F v := fun v => by
      dsimp [P_emb_next]
      rw [heW_w0, hP_sub_line (v (Fin.last r))]
      exact ((hslice (v (Fin.last r))).2 (initVec v)).trans (congrArg F (snocVec_init_last v))
    have hP_next_dist : ∀ u v : EuclideanSpace ℝ (Fin (r + 1)), ∀ x y : W_next,
        dist (P_emb_next u x) (P_emb_next v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2 := by
      intro u v x y
      dsimp [P_emb_next]
      rw [hP_r_dist]
      have hsub := hP_sub_dist (u (Fin.last r)) (v (Fin.last r)) (eW x) (eW y)
      change dist (initVec u) (initVec v) ^ 2 +
          dist (P_sub (u (Fin.last r)) (eW x)) (P_sub (v (Fin.last r)) (eW y)) ^ 2 = _
      rw [hsub]
      have huv := dist_snocVec_sq (initVec u) (initVec v) (u (Fin.last r)) (v (Fin.last r))
      rw [snocVec_init_last u, snocVec_init_last v] at huv
      change dist (initVec u) (initVec v) ^ 2 +
          ((u (Fin.last r) - v (Fin.last r)) ^ 2 + dist (eW x).1.1 (eW y).1.1 ^ 2) = _
      rw [heW_val, heW_val]
      linarith
    have hP_next_equiv : ∀ (h : H) (v : EuclideanSpace ℝ (Fin (r + 1))) (w : W_next),
        h • P_emb_next v w = P_emb_next (v + Multiplicative.toAdd (β_next h)) (actW_next.smul h w) := by
      intro h v w
      dsimp [P_emb_next, β_next]
      rw [hP_r_equiv h (initVec v) (P_sub (v (Fin.last r)) (eW w))]
      change P_emb_r (initVec v + Multiplicative.toAdd (β_r h))
          (h • P_sub (v (Fin.last r)) (eW w)) =
        P_emb_r (initVec (v + snocVec (Multiplicative.toAdd (β_r h)) (Multiplicative.toAdd (β_sub h))))
          (P_sub ((v + snocVec (Multiplicative.toAdd (β_r h)) (Multiplicative.toAdd (β_sub h))) (Fin.last r))
            (eW (eW.symm (actW_sub.smul h (eW w)))))
      rw [hP_sub_equiv h (v (Fin.last r)) (eW w), Equiv.apply_symm_apply]
      congr 1
      · ext a
        simp [initVec_apply, snocVec_apply_castSucc]
      · congr 1
        simp [snocVec_apply_last]
    -- Step 7: Build boundary equivalence `Φ_next`.
    let eRaySub : GeodesicRay w₀_next ≃ GeodesicRay (⟨w₀_sub, hw₀_sub⟩ : W_sub) :=
      { toFun := fun ξ =>
          ⟨fun t => eW (ξ t), by rw [ξ.map_zero', heW_w0], fun s t => ξ.dist_eq s t⟩
        invFun := fun ξ =>
          ⟨fun t => eW.symm (ξ t), by rw [ξ.map_zero', ← heW_w0, Equiv.symm_apply_apply],
           fun s t => ξ.dist_eq s t⟩
        left_inv := fun ξ => by ext t; simp
        right_inv := fun ξ => by ext t; simp }
    have hcatW_sub : IsCAT0 W_sub := isClosedConvex_isCAT0 hcatW_r hW_sub_cc
    let fwdSub : GeodesicRay (⟨w₀_sub, hw₀_sub⟩ : W_sub) →
        {q : GeodesicRay w₀_r | q ∈ BuildingLink titsAngle η_W η'_W} :=
      fun ξ => ⟨Classical.choose (hSub_to_link ξ), (Classical.choose_spec (hSub_to_link ξ)).2⟩
    have hfwdSub_bdd : ∀ ξ : GeodesicRay (⟨w₀_sub, hw₀_sub⟩ : W_sub),
        ∃ C : ℝ, ∀ t : NNReal, dist (ξ t).1 ((fwdSub ξ).1 t) ≤ C :=
      fun ξ => (Classical.choose_spec (hSub_to_link ξ)).1
    let bwdSub : {q : GeodesicRay w₀_r | q ∈ BuildingLink titsAngle η_W η'_W} →
        GeodesicRay (⟨w₀_sub, hw₀_sub⟩ : W_sub) :=
      fun q => Classical.choose (hLink_to_sub q.1 q.2)
    have hbwdSub_bdd : ∀ q : {q : GeodesicRay w₀_r | q ∈ BuildingLink titsAngle η_W η'_W},
        ∃ C : ℝ, ∀ t : NNReal, dist ((bwdSub q) t).1 (q.1 t) ≤ C :=
      fun q => Classical.choose_spec (hLink_to_sub q.1 q.2)
    let Φ_sub : GeodesicRay (⟨w₀_sub, hw₀_sub⟩ : W_sub) ≃
        {q : GeodesicRay w₀_r | q ∈ BuildingLink titsAngle η_W η'_W} :=
      { toFun := fwdSub
        invFun := bwdSub
        left_inv := fun ξ => by
          rcases hfwdSub_bdd ξ with ⟨C₁, hC₁⟩
          rcases hbwdSub_bdd (fwdSub ξ) with ⟨C₂, hC₂⟩
          refine ray_eq_of_bdd_dist hcatW_sub ⟨C₂ + C₁, fun t => ?_⟩
          change dist ((bwdSub (fwdSub ξ)) t).1 (ξ t).1 ≤ C₂ + C₁
          calc dist ((bwdSub (fwdSub ξ)) t).1 (ξ t).1
              ≤ dist ((bwdSub (fwdSub ξ)) t).1 ((fwdSub ξ).1 t) +
                dist ((fwdSub ξ).1 t) (ξ t).1 := dist_triangle _ _ _
            _ ≤ C₂ + C₁ := by rw [dist_comm ((fwdSub ξ).1 t)]; exact add_le_add (hC₂ t) (hC₁ t)
        right_inv := fun q => by
          apply Subtype.ext
          rcases hfwdSub_bdd (bwdSub q) with ⟨C₁, hC₁⟩
          rcases hbwdSub_bdd q with ⟨C₂, hC₂⟩
          refine ray_eq_of_bdd_dist hcatW_r ⟨C₁ + C₂, fun t => ?_⟩
          calc dist ((fwdSub (bwdSub q)).1 t) (q.1 t)
              ≤ dist ((fwdSub (bwdSub q)).1 t) ((bwdSub q) t).1 +
                dist ((bwdSub q) t).1 (q.1 t) := dist_triangle _ _ _
            _ ≤ C₁ + C₂ := by rw [dist_comm ((fwdSub (bwdSub q)).1 t)]; exact add_le_add (hC₁ t) (hC₂ t) }
    have hlink_iff : ∀ q : GeodesicRay w₀_r,
        q ∈ BuildingLink titsAngle η_W η'_W ↔
          (Φ_r q).1 ∈ BuildingLink titsAngle (η (Fin.last r)) (η' (Fin.last r)) := by
      intro q
      have h1 : titsAngle (Φ_r η_W).1 (Φ_r q).1 = titsAngle η_W q := hΦ_r_ang η_W q
      have h2 : titsAngle (Φ_r η'_W).1 (Φ_r q).1 = titsAngle η'_W q := hΦ_r_ang η'_W q
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨by rw [← hΦ_r_ηW, h1]; exact ha, by rw [← hΦ_r_η'W, h2]; exact hb⟩
      · rintro ⟨ha, hb⟩
        exact ⟨by rw [← h1, hΦ_r_ηW]; exact ha, by rw [← h2, hΦ_r_η'W]; exact hb⟩
    let Φ_link : {q : GeodesicRay w₀_r | q ∈ BuildingLink titsAngle η_W η'_W} ≃
        {q : GeodesicRay o | ∀ a : Fin (r + 1), q ∈ BuildingLink titsAngle (η a) (η' a)} :=
      { toFun := fun q =>
          ⟨(Φ_r q.1).1, fun a =>
            Fin.lastCases ((hlink_iff q.1).mp q.2) (fun b => (Φ_r q.1).2 b) a⟩
        invFun := fun q =>
          ⟨Φ_r.symm ⟨q.1, fun b => q.2 b.castSucc⟩,
           (hlink_iff _).mpr (by simpa using q.2 (Fin.last r))⟩
        left_inv := fun q => by apply Subtype.ext; simp
        right_inv := fun q => by apply Subtype.ext; simp }
    let Φ_next : GeodesicRay w₀_next ≃
        {q : GeodesicRay o | ∀ a : Fin (r + 1), q ∈ BuildingLink titsAngle (η a) (η' a)} :=
      (eRaySub.trans Φ_sub).trans Φ_link
    have hΦ_next_bdd : ∀ ξ : GeodesicRay w₀_next,
        ∃ C : ℝ, ∀ t : NNReal, dist (ξ t).1 ((Φ_next ξ).1 t) ≤ C := by
      intro ξ
      rcases hfwdSub_bdd (eRaySub ξ) with ⟨C₁, hC₁⟩
      rcases hΦ_r_bdd (Φ_sub (eRaySub ξ)).1 with ⟨C₂, hC₂⟩
      refine ⟨C₁ + C₂, fun t => ?_⟩
      exact (dist_triangle (ξ t).1 ((Φ_sub (eRaySub ξ)).1 t).1 ((Φ_next ξ).1 t)).trans
        (add_le_add (hC₁ t) (hC₂ t))
    have hΦ_next_ang : ∀ ξ₁ ξ₂ : GeodesicRay w₀_next,
        titsAngle (Φ_next ξ₁).1 (Φ_next ξ₂).1 = titsAngle ξ₁ ξ₂ :=
      fun ξ₁ ξ₂ => titsAngle_eq_of_bdd_dist hcat hW_next_cc (hΦ_next_bdd ξ₁) (hΦ_next_bdd ξ₂)
    have hΦ_next_equiv : ∀ (h : H) (ξ : GeodesicRay w₀_next),
        letI := actW_next
        letI : ProperSpace W_next := isClosedConvex_properSpace hW_next_cc
        (Φ_next (Boundary.boundaryAct (isClosedConvex_isCAT0 hcat hW_next_cc) hisoW_next w₀_next h ξ)).1 =
          Boundary.boundaryAct hcat hiso o h (Φ_next ξ).1 := by
      intro h ξ
      let _ := actW_next
      let _ : ProperSpace W_next := isClosedConvex_properSpace hW_next_cc
      have hcatW_next := isClosedConvex_isCAT0 hcat hW_next_cc
      rcases hΦ_next_bdd ξ with ⟨C₁, hC₁⟩
      rcases hΦ_next_bdd (Boundary.boundaryAct hcatW_next hisoW_next w₀_next h ξ) with ⟨C₂, hC₂⟩
      have hshift_const : ∀ w : W_next,
          dist (h • w.1) (actW_next.smul h w).1 = ‖Multiplicative.toAdd (β_next h)‖ := fun w => by
        have h1 := hP_next_dist (0 + Multiplicative.toAdd (β_next h)) 0
          (actW_next.smul h w) (actW_next.smul h w)
        rw [← hP_next_equiv h 0 w, hP_next_zero w, hP_next_zero (actW_next.smul h w),
            dist_self, zero_pow (by norm_num), add_zero, zero_add, dist_zero_right] at h1
        nlinarith [dist_nonneg (x := h • w.1) (y := (actW_next.smul h w).1),
                   norm_nonneg (Multiplicative.toAdd (β_next h))]
      refine Boundary.boundaryAct_unique hcat hiso o h (Φ_next ξ).1
        (Φ_next (Boundary.boundaryAct hcatW_next hisoW_next w₀_next h ξ)).1
        ⟨C₂ + dist w₀_next (actW_next.smul h w₀_next) + ‖Multiplicative.toAdd (β_next h)‖ + C₁,
          fun t => ?_⟩
      have ha : dist ((Φ_next (Boundary.boundaryAct hcatW_next hisoW_next w₀_next h ξ)).1 t)
          ((Boundary.boundaryAct hcatW_next hisoW_next w₀_next h ξ) t).1 ≤ C₂ := by
        rw [dist_comm]; exact hC₂ t
      have hb : dist ((Boundary.boundaryAct hcatW_next hisoW_next w₀_next h ξ) t).1
          (actW_next.smul h (ξ t)).1 ≤ dist w₀_next (actW_next.smul h w₀_next) :=
        Boundary.dist_boundaryAct_le hcatW_next hisoW_next w₀_next h ξ t
      have hc : dist (actW_next.smul h (ξ t)).1 (h • (ξ t).1) =
          ‖Multiplicative.toAdd (β_next h)‖ := by
        rw [dist_comm]; exact hshift_const (ξ t)
      have hd : dist (h • (ξ t).1) (h • ((Φ_next ξ).1 t)) ≤ C₁ := by
        rw [(hiso h).dist_eq]; exact hC₁ t
      have ht1 := dist_triangle ((Φ_next (Boundary.boundaryAct hcatW_next hisoW_next w₀_next h ξ)).1 t)
        ((Boundary.boundaryAct hcatW_next hisoW_next w₀_next h ξ) t).1 (h • ((Φ_next ξ).1 t))
      have ht2 := dist_triangle4 ((Boundary.boundaryAct hcatW_next hisoW_next w₀_next h ξ) t).1
        (actW_next.smul h (ξ t)).1 (h • (ξ t).1) (h • ((Φ_next ξ).1 t))
      linarith
    -- Step 8: Verify the flat-absorption property for `r + 1`.
    have hP_next_absorb :
        ∀ G : EuclideanSpace ℝ (Fin (r + 1)) → Y, IsFlat (r + 1) G →
          (∀ a : Fin (r + 1),
            LineHasEndpoints (fun s : ℝ => G (s • EuclideanSpace.single a 1)) (η a) (η' a)) →
          (∀ v : EuclideanSpace ℝ (Fin (r + 1)),
            dist (G v) (F 0) ^ 2 = ‖v‖ ^ 2 + dist (G 0) (F 0) ^ 2) →
          ∃ hG0 : G 0 ∈ W_next, ∀ v : EuclideanSpace ℝ (Fin (r + 1)),
            P_emb_next v ⟨G 0, hG0⟩ = G v := by
      intro G hG hG_end hG_orth
      -- Absorb each slice `u ↦ G (snocVec u s)` into `W_r`.
      have hG_slice : ∀ s : ℝ, ∃ hmem : G (snocVec 0 s) ∈ W_r,
          ∀ u : EuclideanSpace ℝ (Fin r), P_emb_r u ⟨G (snocVec 0 s), hmem⟩ = G (snocVec u s) := by
        intro s
        let G_s : EuclideanSpace ℝ (Fin r) → Y := fun u => G (snocVec u s)
        have hGs_flat : IsFlat r G_s := Isometry.of_dist_eq fun u v => by
          dsimp [G_s]; rw [hG.dist_eq]
          have hsq := dist_snocVec_sq u v s s
          rw [sub_self, zero_pow (by norm_num), add_zero] at hsq
          nlinarith [dist_nonneg (x := snocVec u s) (y := snocVec v s), dist_nonneg (x := u) (y := v)]
        have hGs_end : ∀ a : Fin r,
            LineHasEndpoints (fun t : ℝ => G_s (t • EuclideanSpace.single a 1)) (η_r a) (η'_r a) := by
          intro a
          have hdist_const : ∀ t : ℝ,
              dist (G_s (t • EuclideanSpace.single a 1))
                   (G (t • EuclideanSpace.single a.castSucc 1)) = |s| := by
            intro t
            dsimp [G_s]
            rw [← snocVec_single_castSucc, hG.dist_eq]
            have hsq := dist_snocVec_sq (t • EuclideanSpace.single a (1 : ℝ))
              (t • EuclideanSpace.single a (1 : ℝ)) s 0
            rw [dist_self, zero_pow (by norm_num), zero_add, sub_zero, ← sq_abs s] at hsq
            nlinarith [dist_nonneg (x := snocVec (t • EuclideanSpace.single a (1 : ℝ)) s)
                         (y := snocVec (t • EuclideanSpace.single a (1 : ℝ)) 0), abs_nonneg s]
          rcases hG_end a.castSucc with ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
          refine ⟨⟨|s| + C₁, fun t => ?_⟩, ⟨|s| + C₂, fun t => ?_⟩⟩
          · exact (dist_triangle _ (G ((t : ℝ) • EuclideanSpace.single a.castSucc 1)) _).trans
              (add_le_add (hdist_const (t : ℝ)).le (hC₁ t))
          · exact (dist_triangle _ (G ((-(t : ℝ)) • EuclideanSpace.single a.castSucc 1)) _).trans
              (add_le_add (hdist_const (-(t : ℝ))).le (hC₂ t))
        have hGs_orth : ∀ u : EuclideanSpace ℝ (Fin r),
            dist (G_s u) (F_r 0) ^ 2 = ‖u‖ ^ 2 + dist (G_s 0) (F_r 0) ^ 2 := by
          intro u
          dsimp [G_s]
          rw [hF_r0, hG_orth (snocVec u s), hG_orth (snocVec 0 s),
              norm_snocVec_sq, norm_snocVec_sq, norm_zero, zero_pow (by norm_num), zero_add]
          ring
        exact hP_r_absorb G_s hGs_flat hGs_end hGs_orth
      -- The line `τ s = ⟨G (snocVec 0 s), _⟩` in `W_r` has endpoints `(η_W, η'_W)`.
      let τ : ℝ → W_r := fun s => ⟨G (snocVec 0 s), (hG_slice s).1⟩
      have hτ_line : IsGeodesicLine τ := fun s t => by
        change dist (G (snocVec 0 s)) (G (snocVec 0 t)) = |s - t|
        rw [hG.dist_eq]
        have hsq := dist_snocVec_sq (0 : EuclideanSpace ℝ (Fin r)) 0 s t
        rw [dist_self, zero_pow (by norm_num), zero_add, ← sq_abs (s - t)] at hsq
        nlinarith [dist_nonneg (x := snocVec (0 : EuclideanSpace ℝ (Fin r)) s)
                     (y := snocVec (0 : EuclideanSpace ℝ (Fin r)) t), abs_nonneg (s - t)]
      have hτ_end : LineHasEndpoints τ η_W η'_W := by
        rcases (hG_end (Fin.last r)) with ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
        rcases (hF_end (Fin.last r)) with ⟨⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩⟩
        refine ⟨⟨C₁ + D₁, fun t => ?_⟩, ⟨C₂ + D₂, fun t => ?_⟩⟩
        · change dist (G (snocVec 0 (t : ℝ))) (F (snocVec 0 (t : ℝ))) ≤ C₁ + D₁
          rw [snocVec_zero_eq_single_last]
          calc dist (G ((t : ℝ) • EuclideanSpace.single (Fin.last r) 1))
                (F ((t : ℝ) • EuclideanSpace.single (Fin.last r) 1))
              ≤ dist (G ((t : ℝ) • EuclideanSpace.single (Fin.last r) 1)) (η (Fin.last r) t) +
                dist (η (Fin.last r) t) (F ((t : ℝ) • EuclideanSpace.single (Fin.last r) 1)) :=
                dist_triangle _ _ _
            _ ≤ C₁ + D₁ := by rw [dist_comm (η (Fin.last r) t)]; exact add_le_add (hC₁ t) (hD₁ t)
        · change dist (G (snocVec 0 (-(t : ℝ)))) (F (snocVec 0 (-(t : ℝ)))) ≤ C₂ + D₂
          rw [snocVec_zero_eq_single_last]
          calc dist (G ((-(t : ℝ)) • EuclideanSpace.single (Fin.last r) 1))
                (F ((-(t : ℝ)) • EuclideanSpace.single (Fin.last r) 1))
              ≤ dist (G ((-(t : ℝ)) • EuclideanSpace.single (Fin.last r) 1)) (η' (Fin.last r) t) +
                dist (η' (Fin.last r) t) (F ((-(t : ℝ)) • EuclideanSpace.single (Fin.last r) 1)) :=
                dist_triangle _ _ _
            _ ≤ C₂ + D₂ := by rw [dist_comm (η' (Fin.last r) t)]; exact add_le_add (hC₂ t) (hD₂ t)
      obtain ⟨w, t₀, hw⟩ := hSub_all_lines τ hτ_line hτ_end
      -- Compare `dist (τ s) w₀_r ^ 2` at `s = 0` and `s = 1` to force `t₀ = 0`.
      have hquad : ∀ s : ℝ, (s + t₀) ^ 2 + dist w.1 w₀_sub ^ 2 = s ^ 2 + dist (G 0) (F 0) ^ 2 := by
        intro s
        have h1 := hP_sub_dist (s + t₀) 0 w ⟨w₀_sub, hw₀_sub⟩
        rw [← hw s, hP_sub_zero ⟨w₀_sub, hw₀_sub⟩, sub_zero] at h1
        have h2 : dist (τ s) w₀_sub ^ 2 = s ^ 2 + dist (G 0) (F 0) ^ 2 := by
          rw [hw₀_sub_eq]
          change dist (G (snocVec 0 s)) w₀_r.1 ^ 2 = _
          rw [hw0_r_eq, hG_orth (snocVec 0 s), norm_snocVec_sq, norm_zero,
              zero_pow (by norm_num), zero_add]
        linarith
      have hq0 := hquad 0
      have hq1 := hquad 1
      have ht0 : t₀ = 0 := by linarith
      have hw0 : ∀ s : ℝ, τ s = P_sub s w := fun s => by simpa [ht0] using hw s
      have hG0_eq : G 0 = w.1.1 := by
        have h0 := congrArg Subtype.val (hw0 0)
        change G (snocVec 0 0) = (P_sub 0 w).1 at h0
        rw [snocVec_zero, hP_sub_zero] at h0
        exact h0
      have hG0_mem : G 0 ∈ W_next := ⟨w.1, w.2, hG0_eq.symm⟩
      refine ⟨hG0_mem, fun v => ?_⟩
      dsimp [P_emb_next]
      have heW_G0 : eW ⟨G 0, hG0_mem⟩ = w := Subtype.ext (Subtype.ext hG0_eq)
      rw [heW_G0, ← hw0 (v (Fin.last r))]
      exact ((hG_slice (v (Fin.last r))).2 (initVec v)).trans (congrArg G (snocVec_init_last v))
    exact ⟨W_next, hW_next_cc, w₀_next, actW_next, hisoW_next, P_emb_next, β_next, Φ_next,
      hP_next_zero, hP_next_flat, hP_next_dist, hP_next_equiv,
      hW_next_mom, hW_next_drift, hΦ_next_bdd, hΦ_next_ang, hΦ_next_equiv, hP_next_absorb⟩

/-- **Iterated parallel-set splitting** along an isometrically embedded `r`-flat `F : ℝ^r → Y`
whose coordinate endpoints `(η a, η' a)` are all fixed by `H`. Produces a closed convex
transverse factor `W ⊆ Y` with isometric `H`-action preserving finite first moment and linear
drift `ℓ`, isometric product embedding `ℝ^r × W → Y` extending `F`, and an `H`-equivariant
Tits-angle-preserving boundary equivalence `∂W ≃ ⋂_{a < r} Link_{∂Y}(η_a, η_a')`. -/
theorem iterated_parallel_set_split
    (hpar : ParallelSetPublishedInputs)
    {Y H : Type} [MetricSpace Y] [ProperSpace Y] [Group H] [Countable H] [MulAction H Y]
    (hcat : IsCAT0 Y) (o : Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hmom : μ.HasFiniteFirstMoment o)
    (ℓ : ℝ) (hdrift : HasLinearDrift μ o ℓ)
    (r : ℕ) (F : EuclideanSpace ℝ (Fin r) → Y) (hF : IsFlat r F)
    (η η' : Fin r → GeodesicRay o)
    (hF_end : ∀ a : Fin r,
      LineHasEndpoints (fun s : ℝ => F (s • EuclideanSpace.single a 1)) (η a) (η' a))
    (hH_fix : ∀ a : Fin r, ∀ h : H, BoundaryFixes h (η a) ∧ BoundaryFixes h (η' a)) :
    ∃ (W : Set Y) (hW_cc : IsClosedConvex W) (w₀ : W) (actW : MulAction H W)
      (hisoW : ∀ h : H, Isometry (fun w : W => actW.smul h w))
      (P_emb : EuclideanSpace ℝ (Fin r) → W → Y)
      (Φ : GeodesicRay w₀ ≃
        {q : GeodesicRay o | ∀ a : Fin r, q ∈ BuildingLink titsAngle (η a) (η' a)}),
      (∀ w : W, P_emb 0 w = w.1) ∧
      (∀ u : EuclideanSpace ℝ (Fin r), P_emb u w₀ = F u) ∧
      (∀ u v : EuclideanSpace ℝ (Fin r), ∀ x y : W,
        dist (P_emb u x) (P_emb v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2) ∧
      (letI := actW; μ.HasFiniteFirstMoment w₀) ∧
      (letI := actW; HasLinearDrift μ w₀ ℓ) ∧
      (∀ ξ : GeodesicRay w₀, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t).1 ((Φ ξ).1 t) ≤ C) ∧
      (∀ ξ₁ ξ₂ : GeodesicRay w₀, titsAngle (Φ ξ₁).1 (Φ ξ₂).1 = titsAngle ξ₁ ξ₂) ∧
      (∀ (h : H) (ξ : GeodesicRay w₀),
        letI := actW
        letI : ProperSpace W := isClosedConvex_properSpace hW_cc
        (Φ (Boundary.boundaryAct (isClosedConvex_isCAT0 hcat hW_cc) hisoW w₀ h ξ)).1 =
          Boundary.boundaryAct hcat hiso o h (Φ ξ).1) := by
  obtain ⟨W, hW_cc, w₀, actW, hisoW, P_emb, _β, Φ,
    h1, h2, h3, _h4, h5, h6, h7, h8, h9, _h10⟩ :=
    iterated_parallel_set_split_aux hpar hcat o hiso μ hsym hmom ℓ hdrift r F hF η η' hF_end hH_fix
  exact ⟨W, hW_cc, w₀, actW, hisoW, P_emb, Φ, h1, h2, h3, h5, h6, h7, h8, h9⟩

end IteratedParallelSet

/-! ### Section 3: First-Return Random Walk on a Finite-Index Normal Subgroup -/

section FirstReturnWalk

/-- Local discrete measurable space instance on a group `H`. -/
local instance discreteMeasReturn (H : Type*) : MeasurableSpace H := ⊤

/-- Elementary Fekete's lemma for a nonnegative subadditive sequence `a : ℕ → ℝ` with `a 0 = 0`. -/
private lemma fekete_tendsto (a : ℕ → ℝ) (ha_nn : ∀ n, 0 ≤ a n) (ha0 : a 0 = 0)
    (hsub : ∀ m n, a (m + n) ≤ a m + a n) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (nhds ℓ) := by
  let S : Set ℝ := Set.range fun m : {m : ℕ // 1 ≤ m} => a m.1 / (m.1 : ℝ)
  let ℓ : ℝ := ⨅ m : {m : ℕ // 1 ≤ m}, a m.1 / (m.1 : ℝ)
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨m, rfl⟩
    exact div_nonneg (ha_nn m.1) (Nat.cast_nonneg m.1)⟩
  have hℓ_nn : 0 ≤ ℓ := le_ciInf fun m => div_nonneg (ha_nn m.1) (Nat.cast_nonneg m.1)
  have hℓ_le : ∀ n : ℕ, 1 ≤ n → ℓ ≤ a n / (n : ℝ) := fun n hn =>
    ciInf_le hbdd ⟨n, hn⟩
  refine ⟨ℓ, hℓ_nn, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨⟨m, hm1⟩, hm⟩ := exists_lt_of_ciInf_lt (by linarith : ℓ < ℓ + ε / 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let M : ℝ := ∑ r ∈ Finset.range m, a r
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun r _ => ha_nn r
  have ha_mul : ∀ q : ℕ, a (q * m) ≤ (q : ℝ) * a m := by
    intro q
    induction q with
    | zero => simp [ha0]
    | succ q ih =>
      have h1 : (q + 1) * m = q * m + m := by ring
      rw [h1]
      calc a (q * m + m) ≤ a (q * m) + a m := hsub _ _
        _ ≤ (q : ℝ) * a m + a m := add_le_add ih le_rfl
        _ = ((q + 1 : ℕ) : ℝ) * a m := by push_cast; ring
  let N : ℕ := max 1 (Nat.ceil (2 * M / ε) + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlo : ℓ ≤ a n / (n : ℝ) := hℓ_le n hn1
  let q := n / m
  let r := n % m
  have hr_lt : r < m := Nat.mod_lt n hm1
  have hqr : q * m + r = n := by rw [mul_comm]; exact Nat.div_add_mod n m
  have har_le : a r ≤ M :=
    Finset.single_le_sum (fun i _ => ha_nn i) (Finset.mem_range.mpr hr_lt)
  have han_le : a n ≤ (q : ℝ) * a m + M := by
    rw [← hqr]
    calc a (q * m + r) ≤ a (q * m) + a r := hsub _ _
      _ ≤ (q : ℝ) * a m + M := add_le_add (ha_mul q) har_le
  have hqm_le : (q : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : q * m ≤ n := by omega
    exact_mod_cast this
  have hM_div : M / (n : ℝ) < ε / 2 := by
    have hn_gt : 2 * M / ε < (n : ℝ) := by
      have h1 : (Nat.ceil (2 * M / ε) : ℝ) < (n : ℝ) := by
        have : Nat.ceil (2 * M / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
        exact_mod_cast Nat.lt_of_succ_le this
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    have hmul := (div_lt_iff₀ hε).mp hn_gt
    rw [div_lt_iff₀ hn_pos]
    linarith
  have hhi : a n / (n : ℝ) < ℓ + ε := by
    have h1 : a n / (n : ℝ) ≤ ((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) + M / (n : ℝ) := by
      have heq : ((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) + M / (n : ℝ) =
          ((q : ℝ) * a m + M) / (n : ℝ) := by field_simp [hm_pos.ne', hn_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right han_le hn_pos.le
    have h2 : ((q : ℝ) * (m : ℝ) / (n : ℝ)) * (a m / (m : ℝ)) ≤ 1 * (a m / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr hqm_le)
        (div_nonneg (ha_nn m) hm_pos.le)
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- First-return event at time `k`: `k ≥ 1`, `w_k ∈ H₀`, and `w_j ∉ H₀` for `1 ≤ j < k`. -/
private def firstReturnEvent {H : Type*} [Group H] (H₀ : Subgroup H) (k : ℕ) : Set (ℤ → H) :=
  {ω | 1 ≤ k ∧ walkPos ω k ∈ H₀ ∧ ∀ j : ℕ, 1 ≤ j → j < k → walkPos ω j ∉ H₀}

/-- Non-return event up to time `n`: `w_j ∉ H₀` for all `1 ≤ j ≤ n`. -/
private def notReturnedEvent {H : Type*} [Group H] (H₀ : Subgroup H) (n : ℕ) : Set (ℤ → H) :=
  {ω | ∀ j : ℕ, 1 ≤ j → j ≤ n → walkPos ω j ∉ H₀}

/-- First-return event at time `k` hitting `h ∈ H₀`. -/
private def firstReturnHit {H : Type*} [Group H] (H₀ : Subgroup H) (k : ℕ) (h : H₀) :
    Set (ℤ → H) :=
  firstReturnEvent H₀ k ∩ {ω | walkPos ω k = h.1}

/-- First-return time `τ₁(ω) = sInf {k ≥ 1 | w_k ∈ H₀}` (`0` if the walk never returns). -/
private noncomputable def firstReturnTime {H : Type*} [Group H] (H₀ : Subgroup H) (ω : ℤ → H) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ walkPos ω k ∈ H₀}

/-- `m`-th return time to `H₀`. -/
private noncomputable def nthReturnTime {H : Type*} [Group H] (H₀ : Subgroup H) :
    ℕ → (ℤ → H) → ℕ
  | 0, _ => 0
  | m + 1, ω => nthReturnTime H₀ m ω + firstReturnTime H₀ (walkShift^[nthReturnTime H₀ m ω] ω)

/-- `j`-th excursion duration `Δ_j(ω) = τ₁(shift^[τ_j(ω)] ω)`. -/
private noncomputable def returnStep {H : Type*} [Group H] (H₀ : Subgroup H)
    (j : ℕ) (ω : ℤ → H) : ℕ :=
  firstReturnTime H₀ (walkShift^[nthReturnTime H₀ j ω] ω)

private lemma walkPos_dep {H : Type*} [Group H] (n : ℕ) {ω₁ ω₂ : ℤ → H}
    (h : ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ω₁ i = ω₂ i) :
    walkPos ω₁ n = walkPos ω₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walkPos_succ, walkPos_succ, ih (fun i hi1 hi2 => h i hi1 (by omega)),
        h (n : ℤ) (by omega) (by omega)]

private lemma firstReturnEvent_dep {H : Type*} [Group H] (H₀ : Subgroup H) (k : ℕ)
    {ω₁ ω₂ : ℤ → H} (h : ∀ i : ℤ, 0 ≤ i → i < (k : ℤ) → ω₁ i = ω₂ i) :
    ω₁ ∈ firstReturnEvent H₀ k ↔ ω₂ ∈ firstReturnEvent H₀ k := by
  have heq : ∀ j ≤ k, walkPos ω₁ j = walkPos ω₂ j := fun j hj =>
    walkPos_dep j (fun i hi1 hi2 => h i hi1 (by omega))
  simp only [firstReturnEvent, Set.mem_ofPred_eq, heq k le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => ?_
  exact ⟨fun h' hj1 hjk => by rw [← heq j hjk.le]; exact h' hj1 hjk,
         fun h' hj1 hjk => by rw [heq j hjk.le]; exact h' hj1 hjk⟩

private lemma notReturnedEvent_dep {H : Type*} [Group H] (H₀ : Subgroup H) (n : ℕ)
    {ω₁ ω₂ : ℤ → H} (h : ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ω₁ i = ω₂ i) :
    ω₁ ∈ notReturnedEvent H₀ n ↔ ω₂ ∈ notReturnedEvent H₀ n := by
  have heq : ∀ j ≤ n, walkPos ω₁ j = walkPos ω₂ j := fun j hj =>
    walkPos_dep j (fun i hi1 hi2 => h i hi1 (by omega))
  simp only [notReturnedEvent, Set.mem_ofPred_eq]
  exact forall_congr' fun j =>
    ⟨fun h' hj1 hjn => by rw [← heq j hjn]; exact h' hj1 hjn,
     fun h' hj1 hjn => by rw [heq j hjn]; exact h' hj1 hjn⟩

private lemma measurableSet_firstReturnEvent {H : Type*} [Group H] [Countable H]
    (H₀ : Subgroup H) (k : ℕ) :
    MeasurableSet (firstReturnEvent H₀ k) := by
  have heq : firstReturnEvent H₀ k =
      {ω : ℤ → H | 1 ≤ k} ∩ ((fun ω => walkPos ω k) ⁻¹' (H₀ : Set H)) ∩
      ⋂ j ∈ Finset.Ico 1 k, (fun ω => walkPos ω j) ⁻¹' (H₀ : Set H)ᶜ := by
    ext ω
    simp [firstReturnEvent, and_assoc]
  rw [heq]
  refine (MeasurableSet.const _ |>.inter ((measurable_walkPos k) MeasurableSet.of_discrete)).inter ?_
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
    (measurable_walkPos j) MeasurableSet.of_discrete

private lemma measurableSet_notReturnedEvent {H : Type*} [Group H] [Countable H]
    (H₀ : Subgroup H) (n : ℕ) :
    MeasurableSet (notReturnedEvent H₀ n) := by
  have heq : notReturnedEvent H₀ n =
      ⋂ j ∈ Finset.Icc 1 n, (fun ω => walkPos ω j) ⁻¹' (H₀ : Set H)ᶜ := by
    ext ω
    simp [notReturnedEvent]
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
    (measurable_walkPos j) MeasurableSet.of_discrete

private lemma measurableSet_firstReturnHit {H : Type*} [Group H] [Countable H]
    (H₀ : Subgroup H) (k : ℕ) (h : H₀) :
    MeasurableSet (firstReturnHit H₀ k h) :=
  (measurableSet_firstReturnEvent H₀ k).inter
    ((measurable_walkPos k) (MeasurableSet.singleton h.1))

private lemma firstReturnEvent_pairwiseDisjoint {H : Type*} [Group H] (H₀ : Subgroup H) :
    Pairwise (fun k₁ k₂ => Disjoint (firstReturnEvent H₀ k₁) (firstReturnEvent H₀ k₂)) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.2.2 k₁ h1.1 hlt h1.2.1
  · exact h1.2.2 k₂ h2.1 hgt h2.2.1

private lemma firstReturnTime_eq_iff {H : Type*} [Group H] (H₀ : Subgroup H)
    {ω : ℤ → H} {k : ℕ} (hk : 1 ≤ k) :
    firstReturnTime H₀ ω = k ↔ ω ∈ firstReturnEvent H₀ k := by
  constructor
  · intro heq
    have hne : {n : ℕ | 1 ≤ n ∧ walkPos ω n ∈ H₀}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : firstReturnTime H₀ ω = 0 := by simp [firstReturnTime, hempty]
      omega
    have hmem : firstReturnTime H₀ ω ∈ {n : ℕ | 1 ≤ n ∧ walkPos ω n ∈ H₀} :=
      Nat.sInf_mem hne
    rw [heq] at hmem
    refine ⟨hk, hmem.2, fun j hj1 hjk hjH => ?_⟩
    have hle : firstReturnTime H₀ ω ≤ j := Nat.sInf_le ⟨hj1, hjH⟩
    omega
  · intro h
    refine le_antisymm (Nat.sInf_le ⟨h.1, h.2.1⟩) ?_
    refine le_csInf ⟨k, h.1, h.2.1⟩ ?_
    rintro j ⟨hj1, hjH⟩
    by_contra hlt
    push Not at hlt
    exact h.2.2 j hj1 hlt hjH

/-- Measurability of a finite cylinder `{ω | ∀ i : Fin m, ω i = a i}` with respect to the
discrete product σ-algebra `MeasurableSpace.pi (fun _ => ⊤)`. -/
private lemma measurableSet_fin_cylinder {G : Type*} (m : ℕ) (a : Fin m → G) :
    @MeasurableSet (ℤ → G) (@MeasurableSpace.pi ℤ (fun _ => G) (fun _ => ⊤))
      {ω : ℤ → G | ∀ i : Fin m, ω (i : ℤ) = a i} := by
  let _ : MeasurableSpace G := ⊤
  have heq : {ω : ℤ → G | ∀ i : Fin m, ω (i : ℤ) = a i} =
      ⋂ i : Fin m, (fun ω : ℤ → G => ω (i : ℤ)) ⁻¹' {a i} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply (i.1 : ℤ)) MeasurableSet.of_discrete

/-- Product measure of a finite cylinder `{ω | ∀ i : Fin m, ω i = a i}` on `walkSpaceMeasure μ`. -/
private lemma walkSpaceMeasure_fin_cylinder {H : Type*} [Group H] [Countable H]
    (μ : CountableProb H) (m : ℕ) (a : Fin m → H) :
    walkSpaceMeasure μ {ω : ℤ → H | ∀ i : Fin m, ω (i : ℤ) = a i} =
      ∏ i : Fin m, ENNReal.ofReal (μ.weight (a i)) := by
  let P := walkSpaceMeasure μ
  have : IsProbabilityMeasure P := isProbabilityMeasure_walkSpaceMeasure μ
  induction m with
  | zero => simp [P]
  | succ m ih =>
    let A : Set (ℤ → H) := {ω | ∀ i : Fin m, ω (i : ℤ) = a i.castSucc}
    let B : Set (ℤ → H) := {ω | ω (m : ℤ) = a (Fin.last m)}
    have hAB : {ω : ℤ → H | ∀ i : Fin (m + 1), ω (i : ℤ) = a i} = A ∩ B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, B]
      constructor
      · intro h; exact ⟨fun i => h i.castSucc, h (Fin.last m)⟩
      · rintro ⟨h1, h2⟩ i
        exact Fin.lastCases h2 h1 i
    have hA_meas : MeasurableSet A := by
      have : A = ⋂ i : Fin m, (fun ω : ℤ → H => ω (i : ℤ)) ⁻¹' {a i.castSucc} := by
        ext ω; simp [A]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (measurable_pi_apply (i.1 : ℤ)) (MeasurableSet.singleton _)
    have hB_meas : MeasurableSet B :=
      (measurable_pi_apply (m : ℤ)) (MeasurableSet.singleton _)
    have hind : IndepFun (A.indicator (fun _ => (1 : ℝ))) (B.indicator (fun _ => (1 : ℝ))) P := by
      refine indepFun_of_disjoint_coords μ {i : ℤ | 0 ≤ i ∧ i < (m : ℤ)} {(m : ℤ)}
        (by rw [Set.disjoint_singleton_right]; simp)
        _ _ (measurable_const.indicator hA_meas) (measurable_const.indicator hB_meas)
        (fun ω₁ ω₂ h => by
          have hiff : ω₁ ∈ A ↔ ω₂ ∈ A := by
            simp only [A, Set.mem_ofPred_eq]
            refine forall_congr' fun i => ?_
            rw [h (i : ℤ) ⟨by omega, by omega⟩]
          by_cases h1 : ω₁ ∈ A
          · simp [h1, hiff.mp h1]
          · simp [h1, mt hiff.mpr h1])
        (fun ω₁ ω₂ h => by
          have hiff : ω₁ ∈ B ↔ ω₂ ∈ B := by
            simp only [B, Set.mem_ofPred_eq, h (m : ℤ) rfl]
          by_cases h1 : ω₁ ∈ B
          · simp [h1, hiff.mp h1]
          · simp [h1, mt hiff.mpr h1])
    have hmul : P (A ∩ B) = P A * P B := by
      have hset := hind.measure_inter_preimage_eq_mul (s := ({1} : Set ℝ)) (t := ({1} : Set ℝ))
        (MeasurableSet.singleton 1) (MeasurableSet.singleton 1)
      have hpreA : (A.indicator (fun _ => (1 : ℝ))) ⁻¹' {1} = A := by
        ext ω; by_cases h : ω ∈ A <;> simp [h]
      have hpreB : (B.indicator (fun _ => (1 : ℝ))) ⁻¹' {1} = B := by
        ext ω; by_cases h : ω ∈ B <;> simp [h]
      rw [hpreA, hpreB] at hset
      exact hset
    have hPB : P B = ENNReal.ofReal (μ.weight (a (Fin.last m))) := by
      have hmap : P.map (fun ω : ℤ → H => ω (m : ℤ)) = μ.toMeasure := by
        dsimp [P, walkSpaceMeasure]
        exact Measure.infinitePi_map_eval (fun _ : ℤ => μ.toMeasure) (m : ℤ)
      have h1 : P B = (P.map (fun ω : ℤ → H => ω (m : ℤ))) {a (Fin.last m)} := by
        rw [Measure.map_apply (measurable_pi_apply (m : ℤ)) (MeasurableSet.singleton _)]; rfl
      rw [h1, hmap]
      dsimp [CountableProb.toMeasure]
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
      rfl
    rw [hAB, hmul, ih (fun i => a i.castSucc), hPB, Fin.prod_univ_castSucc]

/-- Probability of intersection of two measurable events depending on disjoint coordinate sets. -/
private lemma walkSpaceMeasure_inter_of_disjoint_coords {H : Type*} [Group H]
    (μ : CountableProb H) (I J : Set ℤ) (hIJ : Disjoint I J)
    (A B : Set (ℤ → H)) (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_dep : ∀ ω₁ ω₂, (∀ i ∈ I, ω₁ i = ω₂ i) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (hB_dep : ∀ ω₁ ω₂, (∀ j ∈ J, ω₁ j = ω₂ j) → (ω₁ ∈ B ↔ ω₂ ∈ B)) :
    walkSpaceMeasure μ (A ∩ B) = walkSpaceMeasure μ A * walkSpaceMeasure μ B := by
  let P := walkSpaceMeasure μ
  have hind : IndepFun (A.indicator (fun _ => (1 : ℝ))) (B.indicator (fun _ => (1 : ℝ))) P := by
    refine indepFun_of_disjoint_coords μ I J hIJ _ _
      (measurable_const.indicator hA_meas) (measurable_const.indicator hB_meas)
      (fun ω₁ ω₂ h => by
        by_cases h1 : ω₁ ∈ A
        · simp [h1, (hA_dep ω₁ ω₂ h).mp h1]
        · simp [h1, mt (hA_dep ω₁ ω₂ h).mpr h1])
      (fun ω₁ ω₂ h => by
        by_cases h1 : ω₁ ∈ B
        · simp [h1, (hB_dep ω₁ ω₂ h).mp h1]
        · simp [h1, mt (hB_dep ω₁ ω₂ h).mpr h1])
  have hset := hind.measure_inter_preimage_eq_mul (s := ({1} : Set ℝ)) (t := ({1} : Set ℝ))
    (MeasurableSet.singleton 1) (MeasurableSet.singleton 1)
  have hpreA : (A.indicator (fun _ => (1 : ℝ))) ⁻¹' {1} = A := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  have hpreB : (B.indicator (fun _ => (1 : ℝ))) ⁻¹' {1} = B := by
    ext ω; by_cases h : ω ∈ B <;> simp [h]
  rw [hpreA, hpreB] at hset
  exact hset

/-- Every element of a group generated by a symmetric support `μ.supp` is the product of a list
of elements in `μ.supp`. -/
private lemma exists_list_supp_prod {H : Type*} [Group H]
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating) (x : H) :
    ∃ l : List H, (∀ s ∈ l, s ∈ μ.supp) ∧ l.prod = x := by
  have hx : x ∈ Subgroup.closure μ.supp := by rw [hgen]; trivial
  refine Subgroup.closure_induction (p := fun y _ => ∃ l : List H, (∀ s ∈ l, s ∈ μ.supp) ∧ l.prod = y)
    ?_ ?_ ?_ ?_ hx
  · intro s hs; exact ⟨[s], by simpa using hs, by simp⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro a b _ _ ⟨la, hla, rfl⟩ ⟨lb, hlb, rfl⟩
    exact ⟨la ++ lb, fun s hs => by
      rcases List.mem_append.mp hs with h | h
      · exact hla s h
      · exact hlb s h, List.prod_append⟩
  · rintro a _ ⟨la, hla, rfl⟩
    refine ⟨la.reverse.map (fun s => s⁻¹), fun s hs => ?_, ?_⟩
    · rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
      have ht' : t ∈ μ.supp := hla t (List.mem_reverse.mp ht)
      change 0 < μ.weight t⁻¹
      rw [hsym t]; exact ht'
    · suffices hrev : ∀ l : List H, (l.reverse.map (fun s => s⁻¹)).prod = l.prod⁻¹ from hrev la
      intro l
      induction l with
      | nil => simp
      | cons g gs ih =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih]

/-- `walkPos ω l.length = l.prod` whenever `ω i = l[i]` for `i < l.length`. -/
private lemma walkPos_eq_list_prod {H : Type*} [Group H] (l : List H) (ω : ℤ → H)
    (h : ∀ i : Fin l.length, ω (i : ℤ) = l[i]) :
    walkPos ω l.length = l.prod := by
  induction l generalizing ω with
  | nil => simp [walkPos]
  | cons g gs ih =>
    have h1 : walkPos ω (gs.length + 1) = ω 0 * walkPos (walkShift ω) gs.length := by
      have := walkPos_add ω 1 gs.length
      rw [Nat.add_comm 1 gs.length, walkPos_one] at this
      exact this
    simp only [List.length_cons, List.prod_cons]
    rw [h1]
    have h0 : ω 0 = g := h ⟨0, Nat.zero_lt_succ _⟩
    rw [h0]
    congr 1
    refine ih (walkShift ω) fun i => ?_
    dsimp [walkShift]
    have hstep := h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    simpa [Nat.cast_add, add_comm] using hstep

/-- Exponential tail for non-return to a finite-index normal subgroup `H₀ ◁ H`. -/
private lemma notReturnedEvent_exp_tail {H : Type*} [Group H] [Countable H]
    (H₀ : Subgroup H) (hnorm : H₀.Normal) (hfin : H₀.FiniteIndex)
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating) :
    ∃ (L : ℕ) (p₀ : ℝ), 1 ≤ L ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧
      ∀ m : ℕ, walkSpaceMeasure μ (notReturnedEvent H₀ (m * L)) ≤
        ENNReal.ofReal ((1 - p₀) ^ m) := by
  classical
  let _ : H₀.Normal := hnorm
  let _ : H₀.FiniteIndex := hfin
  let Q := H ⧸ H₀
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  let π : H →* Q := QuotientGroup.mk' H₀
  let P := walkSpaceMeasure μ
  have : IsProbabilityMeasure P := isProbabilityMeasure_walkSpaceMeasure μ
  -- Pick some `g₀ ∈ μ.supp`.
  have hex_supp : ∃ g₀ : H, g₀ ∈ μ.supp := by
    by_contra h
    push Not at h
    have h0 : ∀ g : H, μ.weight g = 0 := fun g =>
      le_antisymm (not_lt.mp (h g)) (μ.nonneg g)
    have htsum : ∑' g : H, μ.weight g = 0 := by simp [h0]
    linarith [μ.tsum_eq_one]
  obtain ⟨g₀, hg₀⟩ := hex_supp
  -- For each `q : Q`, construct a nonempty word `w q` in `μ.supp` with `q * π (w q).prod = 1`.
  have hex_word : ∀ q : Q, ∃ l : List H, 1 ≤ l.length ∧ (∀ s ∈ l, s ∈ μ.supp) ∧
      q * π l.prod = 1 := by
    intro q
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective H₀ q⁻¹
    obtain ⟨l, hl_supp, hl_prod⟩ := exists_list_supp_prod μ hsym hgen x
    by_cases hlen : 1 ≤ l.length
    · refine ⟨l, hlen, hl_supp, ?_⟩
      rw [hl_prod, show π x = q⁻¹ from hx, mul_inv_cancel]
    · have hl_nil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl_nil
      refine ⟨[g₀, g₀⁻¹], by simp, fun s hs => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact hg₀
        · change 0 < μ.weight g₀⁻¹; rw [hsym g₀]; exact hg₀
      · simp only [List.prod_cons, List.prod_nil, mul_one, mul_inv_cancel, map_one, mul_one]
        have hx1 : x = 1 := by simpa using hl_prod.symm
        rw [hx1, map_one] at hx
        exact inv_eq_one.mp hx.symm
  choose w hw_len hw_supp hw_hit using hex_word
  let L : ℕ := Finset.univ.sup (fun q : Q => (w q).length)
  have hL1 : 1 ≤ L := by
    have h1 := hw_len (1 : Q)
    exact h1.trans (Finset.le_sup (f := fun q : Q => (w q).length) (Finset.mem_univ (1 : Q)))
  let probW : Q → ℝ := fun q => ∏ i : Fin (w q).length, μ.weight ((w q)[i])
  have hprobW_pos : ∀ q : Q, 0 < probW q := fun q =>
    Finset.prod_pos fun i _ => hw_supp q ((w q)[i]) (List.getElem_mem _)
  have hprobW_le1 : ∀ q : Q, probW q ≤ 1 := fun q => by
    have h1 : ∀ (s : Finset (Fin (w q).length)),
        (∏ i ∈ s, μ.weight ((w q)[i])) ≤ 1 := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.prod_insert ha]
      have hwa : μ.weight ((w q)[a]) ≤ 1 := by
        have hle := μ.summable.le_tsum ((w q)[a]) (fun g _ => μ.nonneg g)
        linarith [μ.tsum_eq_one]
      have hprod_nn : 0 ≤ ∏ i ∈ s, μ.weight ((w q)[i]) :=
        Finset.prod_nonneg fun i _ => μ.nonneg _
      nlinarith [μ.nonneg ((w q)[a])]
    exact h1 Finset.univ
  let p₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty probW
  have hp₀_pos : 0 < p₀ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ => hprobW_pos q
  have hp₀_le1 : p₀ ≤ 1 :=
    (Finset.inf'_le probW (Finset.mem_univ (1 : Q))).trans (hprobW_le1 1)
  -- For every `q : Q`, `P {ω | ∀ j ∈ [1, L], q * π (walkPos ω j) ≠ 1} ≤ ofReal (1 - p₀)`.
  have hstep_bound : ∀ q : Q,
      P {ω : ℤ → H | ∀ j : ℕ, 1 ≤ j → j ≤ L → q * π (walkPos ω j) ≠ 1} ≤
        ENNReal.ofReal (1 - p₀) := by
    intro q
    let C : Set (ℤ → H) := {ω | ∀ i : Fin (w q).length, ω (i : ℤ) = (w q)[i]}
    let E : Set (ℤ → H) := {ω | ∀ j : ℕ, 1 ≤ j → j ≤ L → q * π (walkPos ω j) ≠ 1}
    have hC_meas : MeasurableSet C := by
      have : C = ⋂ i : Fin (w q).length, (fun ω : ℤ → H => ω (i : ℤ)) ⁻¹' {(w q)[i]} := by
        ext ω; simp [C]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (measurable_pi_apply (i.1 : ℤ)) (MeasurableSet.singleton _)
    have hE_sub : E ⊆ Cᶜ := by
      intro ω hω hC
      have hwp := walkPos_eq_list_prod (w q) ω hC
      have hleL : (w q).length ≤ L :=
        Finset.le_sup (f := fun q' : Q => (w q').length) (Finset.mem_univ q)
      exact hω (w q).length (hw_len q) hleL (by rw [hwp]; exact hw_hit q)
    have hPC : P C = ENNReal.ofReal (probW q) := by
      rw [walkSpaceMeasure_fin_cylinder μ (w q).length (fun i => (w q)[i]),
          ← ENNReal.ofReal_prod_of_nonneg (fun i _ => μ.nonneg _)]
    have hPC_ge : ENNReal.ofReal p₀ ≤ P C := by
      rw [hPC]
      exact ENNReal.ofReal_le_ofReal (Finset.inf'_le probW (Finset.mem_univ q))
    calc P E ≤ P Cᶜ := measure_mono hE_sub
      _ = 1 - P C := by rw [measure_compl hC_meas (measure_ne_top P C), measure_univ]
      _ ≤ 1 - ENNReal.ofReal p₀ := tsub_le_tsub_left hPC_ge 1
      _ = ENNReal.ofReal (1 - p₀) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp₀_pos.le]
  refine ⟨L, p₀, hL1, hp₀_pos, hp₀_le1, fun m => ?_⟩
  induction m with
  | zero =>
    have h0 : notReturnedEvent H₀ (0 * L) = Set.univ := by
      ext ω
      simp only [notReturnedEvent, zero_mul, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j hj1 hj0; omega
    rw [h0, measure_univ, pow_zero, ENNReal.ofReal_one]
  | succ m ih =>
    let A : Q → Set (ℤ → H) :=
      fun q => notReturnedEvent H₀ (m * L) ∩ {ω | π (walkPos ω (m * L)) = q}
    let B : Q → Set (ℤ → H) :=
      fun q => {ω | ∀ j : ℕ, 1 ≤ j → j ≤ L → q * π (walkPos (walkShift^[m * L] ω) j) ≠ 1}
    have hsub : notReturnedEvent H₀ ((m + 1) * L) ⊆ ⋃ q : Q, (A q ∩ B q) := by
      intro ω hω
      refine Set.mem_iUnion.mpr ⟨π (walkPos ω (m * L)), ⟨?_, rfl⟩, ?_⟩
      · intro j hj1 hjm
        exact hω j hj1 (le_trans hjm (Nat.mul_le_mul_right L (Nat.le_succ m)))
      · intro j hj1 hjL heq
        have hmul_eq : walkPos ω (m * L + j) = walkPos ω (m * L) * walkPos (walkShift^[m * L] ω) j :=
          walkPos_add ω (m * L) j
        have hmemH0 : walkPos ω (m * L + j) ∈ H₀ := by
          rw [← QuotientGroup.eq_one_iff]
          change π (walkPos ω (m * L + j)) = 1
          rw [hmul_eq, map_mul]
          exact heq
        have hle : m * L + j ≤ (m + 1) * L := by rw [add_mul, one_mul]; omega
        exact hω (m * L + j) (by omega) hle hmemH0
    have hA_meas : ∀ q : Q, MeasurableSet (A q) := fun q =>
      (measurableSet_notReturnedEvent H₀ (m * L)).inter
        (((measurable_from_top (f := π)).comp (measurable_walkPos (m * L)))
          (MeasurableSet.singleton q))
    have hB_meas : ∀ q : Q, MeasurableSet (B q) := fun q => by
      have heq : B q = ⋂ j ∈ Finset.Icc 1 L,
          (fun ω : ℤ → H => q * π (walkPos (walkShift^[m * L] ω) j)) ⁻¹' ({1} : Set Q)ᶜ := by
        ext ω; simp [B]
      rw [heq]
      refine MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => ?_
      have hmeas : Measurable (fun ω : ℤ → H => q * π (walkPos (walkShift^[m * L] ω) j)) :=
        (measurable_from_top (f := fun g => q * π g)).comp
          ((measurable_walkPos j).comp (walkShift_iterate_measurePreserving μ (m * L)).measurable)
      exact hmeas MeasurableSet.of_discrete
    have hAB_mul : ∀ q : Q, P (A q ∩ B q) = P (A q) * P (B q) := fun q => by
      refine walkSpaceMeasure_inter_of_disjoint_coords μ
        {i : ℤ | 0 ≤ i ∧ i < ((m * L : ℕ) : ℤ)} {i : ℤ | ((m * L : ℕ) : ℤ) ≤ i}
        (Set.disjoint_left.mpr fun i hi1 hi2 => by
          simp only [Set.mem_ofPred_eq] at hi1 hi2; omega)
        (A q) (B q) (hA_meas q) (hB_meas q) ?_ ?_
      · intro ω₁ ω₂ h
        have hw : walkPos ω₁ (m * L) = walkPos ω₂ (m * L) :=
          walkPos_dep (m * L) (fun i hi1 hi2 => h i ⟨hi1, hi2⟩)
        have hnr := notReturnedEvent_dep H₀ (m * L) (fun i hi1 hi2 => h i ⟨hi1, hi2⟩)
        simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, hw, hnr]
      · intro ω₁ ω₂ h
        have hw : ∀ j : ℕ, walkPos (walkShift^[m * L] ω₁) j = walkPos (walkShift^[m * L] ω₂) j :=
          fun j => walkPos_dep j fun i hi1 _ => by
            rw [walkShift_iterate, walkShift_iterate]
            exact h (i + ((m * L : ℕ) : ℤ)) (show ((m * L : ℕ) : ℤ) ≤ i + ((m * L : ℕ) : ℤ) by omega)
        simp only [B, Set.mem_ofPred_eq]
        exact forall_congr' fun j => by rw [hw j]
    have hPB : ∀ q : Q, P (B q) ≤ ENNReal.ofReal (1 - p₀) := fun q => by
      have hmp := walkShift_iterate_measurePreserving μ (m * L)
      let B₀ : Set (ℤ → H) := {ω | ∀ j : ℕ, 1 ≤ j → j ≤ L → q * π (walkPos ω j) ≠ 1}
      have hB₀_meas : MeasurableSet B₀ := by
        have heq : B₀ = ⋂ j ∈ Finset.Icc 1 L,
            (fun ω : ℤ → H => q * π (walkPos ω j)) ⁻¹' ({1} : Set Q)ᶜ := by
          ext ω; simp [B₀]
        rw [heq]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
          ((measurable_from_top (f := fun g => q * π g)).comp (measurable_walkPos j))
            MeasurableSet.of_discrete
      have hpre : B q = (walkShift^[m * L]) ⁻¹' B₀ := rfl
      rw [hpre, hmp.measure_preimage hB₀_meas.nullMeasurableSet]
      exact hstep_bound q
    have hA_disj : Pairwise (fun q₁ q₂ : Q => Disjoint (A q₁) (A q₂)) := by
      intro q₁ q₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hA_union : (⋃ q : Q, A q) = notReturnedEvent H₀ (m * L) := by
      ext ω
      simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨π (walkPos ω (m * L)), h, rfl⟩⟩
    calc P (notReturnedEvent H₀ ((m + 1) * L))
        ≤ P (⋃ q : Q, (A q ∩ B q)) := measure_mono hsub
      _ ≤ ∑' q : Q, P (A q ∩ B q) := measure_iUnion_le _
      _ = ∑' q : Q, P (A q) * P (B q) := by simp_rw [hAB_mul]
      _ ≤ ∑' q : Q, P (A q) * ENNReal.ofReal (1 - p₀) :=
          ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_left (hPB q) bot_le
      _ = (∑' q : Q, P (A q)) * ENNReal.ofReal (1 - p₀) := ENNReal.tsum_mul_right
      _ = P (notReturnedEvent H₀ (m * L)) * ENNReal.ofReal (1 - p₀) := by
          rw [← measure_iUnion hA_disj hA_meas, hA_union]
      _ ≤ ENNReal.ofReal ((1 - p₀) ^ m) * ENNReal.ofReal (1 - p₀) :=
          mul_le_mul_of_nonneg_right ih bot_le
      _ = ENNReal.ofReal ((1 - p₀) ^ (m + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hp₀_le1) m), pow_succ]

/-- The `m`-block excursion event `{ω | ∀ j < m, 1 ≤ Δ_j(ω) ∧ block_j(ω) = h j}`. -/
private def retBlockEvent {H : Type*} [Group H] (H₀ : Subgroup H) (m : ℕ) (h : Fin m → H₀) :
    Set (ℤ → H) :=
  {ω | (∀ j : Fin m, 1 ≤ returnStep H₀ j.1 ω) ∧
       (∀ j : Fin m, walkPos (walkShift^[nthReturnTime H₀ j.1 ω] ω) (returnStep H₀ j.1 ω) = (h j).1)}

/-- Coordinate dependence of `retBlockEvent m h ∩ {ω | nthReturnTime H₀ m ω = N}`:
depends only on coordinates `0 ≤ i < N`. -/
private lemma retBlockEvent_inter_time_dep {H : Type*} [Group H] (H₀ : Subgroup H)
    (m : ℕ) (h : Fin m → H₀) (N : ℕ) {ω₁ ω₂ : ℤ → H}
    (hagree : ∀ i : ℤ, 0 ≤ i → i < (N : ℤ) → ω₁ i = ω₂ i) :
    (ω₁ ∈ retBlockEvent H₀ m h ∧ nthReturnTime H₀ m ω₁ = N) ↔
    (ω₂ ∈ retBlockEvent H₀ m h ∧ nthReturnTime H₀ m ω₂ = N) := by
  suffices hfwd : ∀ (m : ℕ) (h : Fin m → H₀) (N : ℕ) (ω₁ ω₂ : ℤ → H),
      (∀ i : ℤ, 0 ≤ i → i < (N : ℤ) → ω₁ i = ω₂ i) →
      ω₁ ∈ retBlockEvent H₀ m h → nthReturnTime H₀ m ω₁ = N →
      ω₂ ∈ retBlockEvent H₀ m h ∧ nthReturnTime H₀ m ω₂ = N by
    exact ⟨fun ⟨h1, h2⟩ => hfwd m h N ω₁ ω₂ hagree h1 h2,
           fun ⟨h1, h2⟩ => hfwd m h N ω₂ ω₁ (fun i hi1 hi2 => (hagree i hi1 hi2).symm) h1 h2⟩
  intro m
  induction m with
  | zero =>
    intro h N ω₁ ω₂ _ _ hN
    refine ⟨⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, hN⟩
  | succ m ih =>
    intro h N ω₁ ω₂ hagree hmem hN
    let N' := nthReturnTime H₀ m ω₁
    let k := returnStep H₀ m ω₁
    have hN_eq : N' + k = N := hN
    have hN'_le : N' ≤ N := by omega
    have hmem_init : ω₁ ∈ retBlockEvent H₀ m (fun j => h j.castSucc) :=
      ⟨fun j => hmem.1 j.castSucc, fun j => hmem.2 j.castSucc⟩
    have ⟨hmem₂_init, hN₂'⟩ := ih (fun j => h j.castSucc) N' ω₁ ω₂
      (fun i hi1 hi2 => hagree i hi1 (by omega)) hmem_init rfl
    have hk1 : 1 ≤ k := hmem.1 (Fin.last m)
    have hshift_agree : ∀ i : ℤ, 0 ≤ i → i < (k : ℤ) →
        (walkShift^[N'] ω₁) i = (walkShift^[N'] ω₂) i := fun i hi1 hi2 => by
      rw [walkShift_iterate, walkShift_iterate]
      exact hagree (i + (N' : ℤ)) (by omega) (by omega)
    have hfre1 : walkShift^[N'] ω₁ ∈ firstReturnEvent H₀ k :=
      (firstReturnTime_eq_iff H₀ hk1).mp rfl
    have hfre2 : walkShift^[N'] ω₂ ∈ firstReturnEvent H₀ k :=
      (firstReturnEvent_dep H₀ k hshift_agree).mp hfre1
    have hk2 : returnStep H₀ m ω₂ = k := by
      dsimp [returnStep]
      rw [hN₂']
      exact (firstReturnTime_eq_iff H₀ hk1).mpr hfre2
    have hstep_eq : walkPos (walkShift^[N'] ω₂) k = walkPos (walkShift^[N'] ω₁) k :=
      walkPos_dep k (fun i hi1 hi2 => (hshift_agree i hi1 hi2).symm)
    have hmem₂ : ω₂ ∈ retBlockEvent H₀ (m + 1) h := by
      refine ⟨fun j => Fin.lastCases ?_ (fun a => hmem₂_init.1 a) j,
              fun j => Fin.lastCases ?_ (fun a => hmem₂_init.2 a) j⟩
      · simpa [hk2] using hk1
      · change walkPos (walkShift^[nthReturnTime H₀ m ω₂] ω₂) (returnStep H₀ m ω₂) =
          (h (Fin.last m)).1
        rw [hN₂', hk2, hstep_eq]
        exact hmem.2 (Fin.last m)
    have hN₂ : nthReturnTime H₀ (m + 1) ω₂ = N := by
      change nthReturnTime H₀ m ω₂ + returnStep H₀ m ω₂ = N
      rw [hN₂', hk2, hN_eq]
    exact ⟨hmem₂, hN₂⟩

/-- Measurability of `retBlockEvent H₀ m h ∩ {ω | nthReturnTime H₀ m ω = N}`. -/
private lemma measurableSet_retBlockEvent_inter_time {H : Type*} [Group H] [Countable H]
    (H₀ : Subgroup H) (m : ℕ) (h : Fin m → H₀) (N : ℕ) :
    MeasurableSet (retBlockEvent H₀ m h ∩ {ω | nthReturnTime H₀ m ω = N}) := by
  induction m generalizing N with
  | zero =>
    have heq : retBlockEvent H₀ 0 h ∩ {ω | nthReturnTime H₀ 0 ω = N} =
        {ω : ℤ → H | 0 = N} := by
      ext ω
      simp [retBlockEvent, nthReturnTime]
    rw [heq]
    exact MeasurableSet.const _
  | succ m ih =>
    have heq : retBlockEvent H₀ (m + 1) h ∩ {ω | nthReturnTime H₀ (m + 1) ω = N} =
        ⋃ N' ∈ Finset.range (N + 1),
          (retBlockEvent H₀ m (fun j => h j.castSucc) ∩ {ω | nthReturnTime H₀ m ω = N'}) ∩
          ((walkShift^[N']) ⁻¹' firstReturnHit H₀ (N - N') (h (Fin.last m))) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
        Set.mem_preimage]
      constructor
      · rintro ⟨hmem, hN⟩
        let N' := nthReturnTime H₀ m ω
        let k := returnStep H₀ m ω
        have hN_eq : N' + k = N := hN
        have hN'_lt : N' < N + 1 := by omega
        have hk_eq : k = N - N' := by omega
        refine ⟨N', hN'_lt, ⟨⟨fun j => hmem.1 j.castSucc, fun j => hmem.2 j.castSucc⟩, rfl⟩, ?_⟩
        refine ⟨(firstReturnTime_eq_iff H₀ (by rw [← hk_eq]; exact hmem.1 (Fin.last m))).mp hk_eq, ?_⟩
        rw [← hk_eq]
        exact hmem.2 (Fin.last m)
      · rintro ⟨N', hN'_lt, ⟨hinit, hN'⟩, hfre, hhit⟩
        have hN'_le : N' ≤ N := Nat.lt_succ_iff.mp hN'_lt
        have hk_eq : returnStep H₀ m ω = N - N' := by
          dsimp [returnStep]; rw [hN']
          exact (firstReturnTime_eq_iff H₀ hfre.1).mpr hfre
        refine ⟨⟨fun j => Fin.lastCases (by change 1 ≤ returnStep H₀ m ω; rw [hk_eq]; exact hfre.1)
                  (fun a => hinit.1 a) j,
                 fun j => Fin.lastCases
                  (by change walkPos (walkShift^[nthReturnTime H₀ m ω] ω) (returnStep H₀ m ω) = _
                      rw [hN', hk_eq]; exact hhit)
                  (fun a => hinit.2 a) j⟩, ?_⟩
        change nthReturnTime H₀ m ω + returnStep H₀ m ω = N
        rw [hN', hk_eq]; omega
    rw [heq]
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun N' _ => ?_
    refine (ih (fun j => h j.castSucc) N').inter ?_
    exact (Measurable.of_eval fun i => by
      have : (fun ω : ℤ → H => (walkShift^[N'] ω) i) = fun ω => ω (i + (N' : ℤ)) := by
        ext ω; exact walkShift_iterate N' ω i
      rw [this]; exact measurable_pi_apply _) (measurableSet_firstReturnHit H₀ (N - N') (h (Fin.last m)))

private lemma measurableSet_retBlockEvent {H : Type*} [Group H] [Countable H]
    (H₀ : Subgroup H) (m : ℕ) (h : Fin m → H₀) :
    MeasurableSet (retBlockEvent H₀ m h) := by
  have heq : retBlockEvent H₀ m h =
      ⋃ N : ℕ, (retBlockEvent H₀ m h ∩ {ω | nthReturnTime H₀ m ω = N}) := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun N => measurableSet_retBlockEvent_inter_time H₀ m h N

/-- Product of the `m` excursion steps equals `walkPos ω (nthReturnTime H₀ m ω)`. -/
private def finProd {G : Type*} [Group G] : ∀ {m : ℕ}, (Fin m → G) → G
  | 0, _ => 1
  | _ + 1, h => finProd (fun j => h j.castSucc) * h (Fin.last _)

private lemma walkPos_eq_finProd {G : Type*} [Group G] (ω : ℤ → G) (m : ℕ) :
    walkPos ω m = finProd (fun j : Fin m => ω (j : ℤ)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [walkPos_succ, finProd, ih]
    rfl

private lemma walkPos_nthReturnTime_eq_finProd {H : Type*} [Group H] (H₀ : Subgroup H)
    {m : ℕ} {h : Fin m → H₀} {ω : ℤ → H} (hmem : ω ∈ retBlockEvent H₀ m h) :
    walkPos ω (nthReturnTime H₀ m ω) = (finProd h).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change walkPos ω (nthReturnTime H₀ m ω + returnStep H₀ m ω) =
      (finProd (fun j => h j.castSucc)).1 * (h (Fin.last m)).1
    rw [walkPos_add, ih ⟨fun j => hmem.1 j.castSucc, fun j => hmem.2 j.castSucc⟩]
    have hlast : walkPos (walkShift^[nthReturnTime H₀ m ω] ω) (returnStep H₀ m ω) =
        (h (Fin.last m)).1 := hmem.2 (Fin.last m)
    rw [hlast]

/-- **First-return random walk on a finite-index normal subgroup**:
Given a symmetric generating finite-first-moment random walk `(H, μ)` with positive linear drift
`ℓ > 0` on a proper CAT(0) space `Y`, the first-return distribution `μ₀` on a finite-index
normal subgroup `H₀ ◁ H` is symmetric, generating, has finite first moment on `Y`, and has
strictly positive linear drift on `Y`. -/
theorem first_return_walk
    (hrw : RandomWalkPublishedInputs)
    {Y H : Type} [MetricSpace Y] [ProperSpace Y] [Group H] [Countable H] [MulAction H Y]
    (H₀ : Subgroup H) (hnorm : H₀.Normal) (hfin : H₀.FiniteIndex)
    (hcat : IsCAT0 Y) (o : Y) (hiso : ∀ h : H, Isometry (fun y : Y => h • y))
    (μ : CountableProb H) (hsym : μ.IsSymmetric) (hgen : μ.IsGenerating)
    (hmom : μ.HasFiniteFirstMoment o)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hdrift : HasLinearDrift μ o ℓ) :
    ∃ μ₀ : CountableProb H₀,
      μ₀.IsSymmetric ∧
      μ₀.IsGenerating ∧
      μ₀.HasFiniteFirstMoment o ∧
      HasPositiveLinearDrift μ₀ o := by
  let P := walkSpaceMeasure μ
  have : IsProbabilityMeasure P := isProbabilityMeasure_walkSpaceMeasure μ
  -- Step 1: Exponential tail of `notReturnedEvent H₀ n` and a.s. finiteness of `τ₁`.
  obtain ⟨L, p₀, hL1, hp₀_pos, hp₀_le1, htail⟩ :=
    notReturnedEvent_exp_tail H₀ hnorm hfin μ hsym hgen
  have hnever_zero : P (⋂ n : ℕ, notReturnedEvent H₀ n) = 0 := by
    refine le_antisymm ?_ bot_le
    have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - p₀) ^ m)) atTop (nhds 0) := by
      have h0 : Tendsto (fun m : ℕ => (1 - p₀) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp₀_le1) (by linarith)
      have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp h0
      simpa [Function.comp_def] using hcomp
    exact ge_of_tendsto' hlim fun m =>
      (measure_mono (Set.iInter_subset _ (m * L))).trans (htail m)
  have hret_union : (⋃ k : ℕ, firstReturnEvent H₀ k) = (⋂ n : ℕ, notReturnedEvent H₀ n)ᶜ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_iInter, notReturnedEvent,
      Set.mem_ofPred_eq, not_forall, not_not]
    constructor
    · rintro ⟨k, hk1, hkH, _⟩
      exact ⟨k, k, hk1, le_rfl, hkH⟩
    · rintro ⟨_, j, hj1, _, hjH⟩
      have hne : {k : ℕ | 1 ≤ k ∧ walkPos ω k ∈ H₀}.Nonempty := ⟨j, hj1, hjH⟩
      let k := sInf {k : ℕ | 1 ≤ k ∧ walkPos ω k ∈ H₀}
      have hk := Nat.sInf_mem hne
      exact ⟨k, (firstReturnTime_eq_iff H₀ hk.1).mp rfl⟩
  have hret_meas : MeasurableSet (⋂ n : ℕ, notReturnedEvent H₀ n) :=
    MeasurableSet.iInter fun n => measurableSet_notReturnedEvent H₀ n
  have hret_one : P (⋃ k : ℕ, firstReturnEvent H₀ k) = 1 := by
    rw [hret_union, measure_compl hret_meas (measure_ne_top P _), hnever_zero, tsub_zero,
        measure_univ]
  -- Summability of `P (notReturnedEvent H₀ j)` (finite expected return time `𝔼[τ₁] < ∞`).
  have hsum_notRet : ∑' j : ℕ, P (notReturnedEvent H₀ j) < ⊤ := by
    have hgeo : Summable (fun m : ℕ => (L : ℝ) * (1 - p₀) ^ m) :=
      (summable_geometric_of_lt_one (sub_nonneg.mpr hp₀_le1) (by linarith)).mul_left (L : ℝ)
    have hblock : ∀ m : ℕ,
        ∑ r ∈ Finset.range L, P (notReturnedEvent H₀ (m * L + r)) ≤
          ENNReal.ofReal ((L : ℝ) * (1 - p₀) ^ m) := by
      intro m
      calc ∑ r ∈ Finset.range L, P (notReturnedEvent H₀ (m * L + r))
          ≤ ∑ _r ∈ Finset.range L, P (notReturnedEvent H₀ (m * L)) := by
            refine Finset.sum_le_sum fun r _ => measure_mono fun ω hω j hj1 hjm =>
              hω j hj1 (le_trans hjm (Nat.le_add_right _ _))
        _ = (L : ENNReal) * P (notReturnedEvent H₀ (m * L)) := by simp
        _ ≤ (L : ENNReal) * ENNReal.ofReal ((1 - p₀) ^ m) := mul_le_mul_of_nonneg_left (htail m) bot_le
        _ = ENNReal.ofReal ((L : ℝ) * (1 - p₀) ^ m) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
    have hlt : ∑' j : ℕ, P (notReturnedEvent H₀ j) ≤
        ENNReal.ofReal (∑' m : ℕ, (L : ℝ) * (1 - p₀) ^ m) := by
      let e : ℕ × Fin L ≃ ℕ :=
        { toFun := fun p => p.1 * L + p.2.1
          invFun := fun j => (j / L, ⟨j % L, Nat.mod_lt j hL1⟩)
          left_inv := fun ⟨m, ⟨r, hr⟩⟩ => by
            ext
            · dsimp
              rw [mul_comm m L, Nat.mul_add_div hL1, Nat.div_eq_of_lt hr, add_zero]
            · dsimp
              rw [mul_comm m L, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          right_inv := fun j => by
            dsimp; rw [mul_comm]; exact Nat.div_add_mod j L }
      rw [← e.tsum_eq, ENNReal.tsum_prod']
      calc ∑' m : ℕ, ∑' r : Fin L, P (notReturnedEvent H₀ (m * L + r.1))
          = ∑' m : ℕ, ∑ r ∈ Finset.range L, P (notReturnedEvent H₀ (m * L + r)) := by
            congr 1; ext m
            rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r => P (notReturnedEvent H₀ (m * L + r)))]
        _ ≤ ∑' m : ℕ, ENNReal.ofReal ((L : ℝ) * (1 - p₀) ^ m) := ENNReal.tsum_le_tsum hblock
        _ = ENNReal.ofReal (∑' m : ℕ, (L : ℝ) * (1 - p₀) ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun m => mul_nonneg (Nat.cast_nonneg L) (pow_nonneg (sub_nonneg.mpr hp₀_le1) m))
              hgeo).symm
    exact lt_of_le_of_lt hlt ENNReal.ofReal_lt_top
  -- Step 2: Construct `μ₀ : CountableProb H₀`.
  let hitSet : H₀ → Set (ℤ → H) := fun h => ⋃ k : ℕ, firstReturnHit H₀ k h
  have hhitSet_meas : ∀ h : H₀, MeasurableSet (hitSet h) := fun h =>
    MeasurableSet.iUnion fun k => measurableSet_firstReturnHit H₀ k h
  have hhitSet_disj : Pairwise (fun h₁ h₂ : H₀ => Disjoint (hitSet h₁) (hitSet h₂)) := by
    intro h₁ h₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases Set.mem_iUnion.mp h1 with ⟨k₁, hk₁_fre, hk₁_eq⟩
    rcases Set.mem_iUnion.mp h2 with ⟨k₂, hk₂_fre, hk₂_eq⟩
    have hk_eq : k₁ = k₂ := by
      by_contra hkne
      exact Set.disjoint_left.mp (firstReturnEvent_pairwiseDisjoint H₀ hkne) hk₁_fre hk₂_fre
    subst hk_eq
    exact hne (Subtype.ext (hk₁_eq.symm.trans hk₂_eq))
  have hhitSet_union : (⋃ h : H₀, hitSet h) = ⋃ k : ℕ, firstReturnEvent H₀ k := by
    ext ω
    simp only [hitSet, Set.mem_iUnion, firstReturnHit, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, k, hfre, _⟩; exact ⟨k, hfre⟩
    · rintro ⟨k, hfre⟩; exact ⟨⟨walkPos ω k, hfre.2.1⟩, k, hfre, rfl⟩
  have htsum_hitSet : ∑' h : H₀, P (hitSet h) = 1 := by
    rw [← measure_iUnion hhitSet_disj hhitSet_meas, hhitSet_union, hret_one]
  have hhitSet_eq_tsum : ∀ h : H₀, P (hitSet h) = ∑' k : ℕ, P (firstReturnHit H₀ k h) := fun h => by
    refine measure_iUnion (fun k₁ k₂ hne => ?_) (fun k => measurableSet_firstReturnHit H₀ k h)
    exact (firstReturnEvent_pairwiseDisjoint H₀ hne).mono Set.inter_subset_left Set.inter_subset_left
  let μ₀ : CountableProb H₀ :=
    { weight := fun h => (P (hitSet h)).toReal
      nonneg := fun _ => ENNReal.toReal_nonneg
      summable := ENNReal.summable_toReal (by rw [htsum_hitSet]; exact ENNReal.one_ne_top)
      tsum_eq_one := by
        have h1 : ENNReal.ofReal (∑' h : H₀, (P (hitSet h)).toReal) = ∑' h : H₀, P (hitSet h) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
                (ENNReal.summable_toReal (by rw [htsum_hitSet]; exact ENNReal.one_ne_top))]
          congr 1; ext h; exact ENNReal.ofReal_toReal (measure_ne_top P (hitSet h))
        rw [htsum_hitSet] at h1
        have h2 := congrArg ENNReal.toReal h1
        simpa [ENNReal.toReal_ofReal (tsum_nonneg fun _ => ENNReal.toReal_nonneg)] using h2 }
  have hμ₀_ofReal : ∀ h : H₀, ENNReal.ofReal (μ₀.weight h) = P (hitSet h) := fun h =>
    ENNReal.ofReal_toReal (measure_ne_top P (hitSet h))
  -- Step 3: Symmetry of `μ₀` via finite block reversal `finBlockRev k`.
  have hμ₀_sym : μ₀.IsSymmetric := by
    intro h
    dsimp [μ₀]
    congr 1
    rw [hhitSet_eq_tsum h⁻¹, hhitSet_eq_tsum h]
    congr 1; ext k
    have hmp := finBlockRev_measurePreserving μ hsym k
    have hpre : finBlockRev k ⁻¹' firstReturnHit H₀ k h = firstReturnHit H₀ k h⁻¹ := by
      have hdir : ∀ (g : H₀) (ω : ℤ → H),
          ω ∈ firstReturnHit H₀ k g → finBlockRev k ω ∈ firstReturnHit H₀ k g⁻¹ := by
        rintro g ω ⟨⟨hk1, hgH, hmin⟩, hEq⟩
        refine ⟨⟨hk1, ?_, fun j hj1 hjk hjH => ?_⟩, ?_⟩
        · rw [walkPos_finBlockRev_full, hEq]; exact H₀.inv_mem g.2
        · have hrev := walkPos_finBlockRev_eq_inv ω hjk.le
          have hadd := walkPos_add ω (k - j) j
          rw [Nat.sub_add_cancel hjk.le, hEq] at hadd
          have hkj_mem : walkPos ω (k - j) ∈ H₀ := by
            have h1 : walkPos (walkShift^[k - j] ω) j ∈ H₀ := by
              rw [hrev] at hjH
              simpa using H₀.inv_mem hjH
            have h2 : walkPos ω (k - j) = g.1 * (walkPos (walkShift^[k - j] ω) j)⁻¹ := by
              rw [hadd, mul_inv_cancel_right]
            rw [h2]
            exact H₀.mul_mem g.2 (H₀.inv_mem h1)
          exact hmin (k - j) (by omega) (by omega) hkj_mem
        · change walkPos (finBlockRev k ω) k = (g⁻¹).1
          rw [walkPos_finBlockRev_full, hEq]; rfl
      ext ω
      simp only [Set.mem_preimage]
      constructor
      · intro h1
        have h2 := hdir h (finBlockRev k ω) h1
        rwa [finBlockRev_involutive] at h2
      · intro h1
        have h2 := hdir h⁻¹ ω h1
        rwa [inv_inv] at h2
    rw [← hpre, hmp.measure_preimage (measurableSet_firstReturnHit H₀ k h).nullMeasurableSet]
  -- Step 4: `μ₀.IsGenerating` via decomposing a `μ.supp`-word at visits to `H₀`.
  have hμ₀_gen : μ₀.IsGenerating := by
    rw [CountableProb.IsGenerating, Subgroup.eq_top_iff']
    suffices hlist : ∀ (n : ℕ) (l : List H), l.length ≤ n →
        (∀ s ∈ l, s ∈ μ.supp) → ∀ (hH : l.prod ∈ H₀),
        (⟨l.prod, hH⟩ : H₀) ∈ Subgroup.closure μ₀.supp by
      intro h
      obtain ⟨l, hl_supp, hl_prod⟩ := exists_list_supp_prod μ hsym hgen h.1
      have hmem := hlist l.length l le_rfl hl_supp (by rw [hl_prod]; exact h.2)
      have heq : (⟨l.prod, by rw [hl_prod]; exact h.2⟩ : H₀) = h := Subtype.ext hl_prod
      rwa [heq] at hmem
    intro n
    induction n with
    | zero =>
      intro l hlen _ hH
      have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hl
      exact Subgroup.one_mem _
    | succ n ih =>
      intro l hlen hl_supp hH
      by_cases hl_nil : l = []
      · subst hl_nil; exact Subgroup.one_mem _
      · have hl_pos : 1 ≤ l.length := List.length_pos_of_ne_nil hl_nil
        let S := {k : ℕ | 1 ≤ k ∧ k ≤ l.length ∧ (l.take k).prod ∈ H₀}
        have hS_ne : S.Nonempty := ⟨l.length, hl_pos, le_rfl, by simpa using hH⟩
        let k := sInf S
        have hk_mem : k ∈ S := Nat.sInf_mem hS_ne
        have hk1 : 1 ≤ k := hk_mem.1
        have hk_le : k ≤ l.length := hk_mem.2.1
        have hk_H0 : (l.take k).prod ∈ H₀ := hk_mem.2.2
        let h₁ : H₀ := ⟨(l.take k).prod, hk_H0⟩
        -- Show `h₁ ∈ μ₀.supp` using the cylinder of `l.take k`.
        have hh₁_supp : h₁ ∈ μ₀.supp := by
          let l₁ := l.take k
          have hl₁_len : l₁.length = k := List.length_take_of_le hk_le
          let C : Set (ℤ → H) := {ω | ∀ i : Fin l₁.length, ω (i : ℤ) = l₁[i]}
          have hC_sub : C ⊆ firstReturnHit H₀ k h₁ := by
            intro ω hω
            have hwp_j : ∀ j ≤ k, walkPos ω j = (l.take j).prod := by
              intro j hj
              have htake : l₁.take j = l.take j := by
                dsimp [l₁]; rw [List.take_take, min_eq_left hj]
              have hj_len : (l₁.take j).length = j := by
                rw [List.length_take_of_le (by omega)]
              have h1 := walkPos_eq_list_prod (l₁.take j) ω fun i => by
                have hi_lt : i.1 < l₁.length := by omega
                have hget := hω ⟨i.1, hi_lt⟩
                have htake_get : (l₁.take j)[i.1] = l₁[i.1] := List.getElem_take
                exact hget.trans htake_get.symm
              rwa [hj_len, htake] at h1
            refine ⟨⟨hk1, ?_, fun j hj1 hjk hjH => ?_⟩, ?_⟩
            · rw [hwp_j k le_rfl]; exact hk_H0
            · rw [hwp_j j hjk.le] at hjH
              have hle : k ≤ j := Nat.sInf_le ⟨hj1, le_trans hjk.le hk_le, hjH⟩
              omega
            · exact hwp_j k le_rfl
          have hPC_pos : 0 < P C := by
            rw [walkSpaceMeasure_fin_cylinder μ l₁.length (fun i => l₁[i]),
                ← ENNReal.ofReal_prod_of_nonneg (fun i _ => μ.nonneg _),
                ENNReal.ofReal_pos]
            exact Finset.prod_pos fun i _ =>
              hl_supp l₁[i] (List.mem_of_mem_take (List.getElem_mem _))
          have hhit_pos : 0 < P (hitSet h₁) :=
            lt_of_lt_of_le hPC_pos ((measure_mono hC_sub).trans
              (measure_mono (Set.subset_iUnion (fun m => firstReturnHit H₀ m h₁) k)))
          exact ENNReal.toReal_pos hhit_pos.ne' (measure_ne_top P _)
        have hdrop_H0 : (l.drop k).prod ∈ H₀ := by
          have hcat_l : (l.take k).prod * (l.drop k).prod = l.prod := by
            rw [← List.prod_append, List.take_append_drop]
          have h2 : (l.drop k).prod = (l.take k).prod⁻¹ * l.prod := by
            rw [← hcat_l, inv_mul_cancel_left]
          rw [h2]
          exact H₀.mul_mem (H₀.inv_mem hk_H0) hH
        have hdrop_len : (l.drop k).length ≤ n := by
          rw [List.length_drop]; omega
        have hdrop_mem : (⟨(l.drop k).prod, hdrop_H0⟩ : H₀) ∈ Subgroup.closure μ₀.supp :=
          ih (l.drop k) hdrop_len (fun s hs => hl_supp s (List.mem_of_mem_drop hs)) hdrop_H0
        have hprod_eq : h₁ * (⟨(l.drop k).prod, hdrop_H0⟩ : H₀) = ⟨l.prod, hH⟩ := by
          apply Subtype.ext
          change (l.take k).prod * (l.drop k).prod = l.prod
          rw [← List.prod_append, List.take_append_drop]
        rw [← hprod_eq]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure hh₁_supp) hdrop_mem
  -- Step 5: `μ₀.HasFiniteFirstMoment o` via Wald's identity in `ENNReal`.
  have hμ₀_mom : μ₀.HasFiniteFirstMoment o := by
    have hstep_lint : ∫⁻ g, ENNReal.ofReal (dist o (g • o)) ∂μ.toMeasure < ⊤ := by
      rw [lintegral_toMeasure_eq_tsum]
      have hterm : ∀ g : H, ENNReal.ofReal (μ.weight g) * ENNReal.ofReal (dist o (g • o)) =
          ENNReal.ofReal (μ.weight g * dist o (g • o)) := fun g =>
        (ENNReal.ofReal_mul (μ.nonneg g)).symm
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (μ.nonneg g) dist_nonneg) hmom]
      exact ENNReal.ofReal_lt_top
    have hwalk_tri : ∀ (ω : ℤ → H) (k : ℕ),
        dist o (walkPos ω k • o) ≤ ∑ j ∈ Finset.range k, dist o (ω (j : ℤ) • o) := by
      intro ω k
      induction k with
      | zero => simp [walkPos]
      | succ k ih =>
        rw [walkPos_succ, mul_smul, Finset.sum_range_succ]
        calc dist o (walkPos ω k • (ω (k : ℤ) • o))
            ≤ dist o (walkPos ω k • o) +
              dist (walkPos ω k • o) (walkPos ω k • (ω (k : ℤ) • o)) := dist_triangle _ _ _
          _ = dist o (walkPos ω k • o) + dist o (ω (k : ℤ) • o) := by
              rw [(hiso (walkPos ω k)).dist_eq]
          _ ≤ (∑ j ∈ Finset.range k, dist o (ω (j : ℤ) • o)) + dist o (ω (k : ℤ) • o) :=
              add_le_add ih le_rfl
    have htsum_lt_top :
        ∑' h : H₀, ENNReal.ofReal (μ₀.weight h * dist o (h.1 • o)) < ⊤ := by
      have h1 : ∑' h : H₀, ENNReal.ofReal (μ₀.weight h * dist o (h.1 • o)) =
          ∑' k : ℕ, ∫⁻ ω in firstReturnEvent H₀ k,
            ENNReal.ofReal (dist o (walkPos ω k • o)) ∂P := by
        calc ∑' h : H₀, ENNReal.ofReal (μ₀.weight h * dist o (h.1 • o))
            = ∑' h : H₀, (∑' k : ℕ, P (firstReturnHit H₀ k h)) *
                ENNReal.ofReal (dist o (h.1 • o)) := by
              congr 1; ext h
              rw [ENNReal.ofReal_mul (μ₀.nonneg h), hμ₀_ofReal h, hhitSet_eq_tsum h]
          _ = ∑' h : H₀, ∑' k : ℕ,
                P (firstReturnHit H₀ k h) * ENNReal.ofReal (dist o (h.1 • o)) := by
              congr 1; ext h; exact ENNReal.tsum_mul_right.symm
          _ = ∑' k : ℕ, ∑' h : H₀,
                P (firstReturnHit H₀ k h) * ENNReal.ofReal (dist o (h.1 • o)) := ENNReal.tsum_comm
          _ = ∑' k : ℕ, ∑' h : H₀,
                ∫⁻ ω in firstReturnHit H₀ k h, ENNReal.ofReal (dist o (walkPos ω k • o)) ∂P := by
              congr 1; ext k; congr 1; ext h
              rw [setLIntegral_congr_fun (measurableSet_firstReturnHit H₀ k h)
                (fun ω hω => by rw [hω.2])]
              rw [setLIntegral_const, mul_comm]
          _ = ∑' k : ℕ, ∫⁻ ω in firstReturnEvent H₀ k,
                ENNReal.ofReal (dist o (walkPos ω k • o)) ∂P := by
              congr 1; ext k
              have hu : (⋃ h : H₀, firstReturnHit H₀ k h) = firstReturnEvent H₀ k := by
                ext ω
                simp only [Set.mem_iUnion, firstReturnHit, Set.mem_inter_iff, Set.mem_ofPred_eq]
                exact ⟨fun ⟨_, hfre, _⟩ => hfre, fun hfre => ⟨⟨walkPos ω k, hfre.2.1⟩, hfre, rfl⟩⟩
              have hd : Pairwise (fun h₁ h₂ : H₀ =>
                  Disjoint (firstReturnHit H₀ k h₁) (firstReturnHit H₀ k h₂)) := by
                intro h₁ h₂ hne
                rw [Set.disjoint_left]
                intro ω h1 h2
                exact hne (Subtype.ext (h1.2.symm.trans h2.2))
              rw [← hu, lintegral_iUnion (fun h => measurableSet_firstReturnHit H₀ k h) hd]
      have h2 : ∑' k : ℕ, ∫⁻ ω in firstReturnEvent H₀ k,
            ENNReal.ofReal (dist o (walkPos ω k • o)) ∂P ≤
          ∑' j : ℕ, ∫⁻ ω in notReturnedEvent H₀ j,
            ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P := by
        calc ∑' k : ℕ, ∫⁻ ω in firstReturnEvent H₀ k,
              ENNReal.ofReal (dist o (walkPos ω k • o)) ∂P
            ≤ ∑' k : ℕ, ∫⁻ ω in firstReturnEvent H₀ k,
                ∑ j ∈ Finset.range k, ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P := by
              refine ENNReal.tsum_le_tsum fun k => setLIntegral_mono' (measurableSet_firstReturnEvent H₀ k)
                fun ω _ => ?_
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
              exact ENNReal.ofReal_le_ofReal (hwalk_tri ω k)
          _ = ∑' k : ℕ, ∑ j ∈ Finset.range k,
                ∫⁻ ω in firstReturnEvent H₀ k, ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P := by
              congr 1; ext k
              exact lintegral_finsetSum _ fun j _ =>
                (ENNReal.measurable_ofReal.comp
                  ((measurable_from_top (f := fun g => dist o (g • o))).comp
                    (measurable_pi_apply (j : ℤ))))
          _ = ∑' k : ℕ, ∑' j : ℕ,
                if j < k then ∫⁻ ω in firstReturnEvent H₀ k,
                  ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P else 0 := by
              congr 1; ext k
              rw [tsum_eq_sum (s := Finset.range k) (fun j hj => by
                rw [Finset.mem_range] at hj; simp [hj])]
              exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
          _ = ∑' j : ℕ, ∑' k : ℕ,
                if j < k then ∫⁻ ω in firstReturnEvent H₀ k,
                  ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P else 0 := ENNReal.tsum_comm
          _ ≤ ∑' j : ℕ, ∫⁻ ω in notReturnedEvent H₀ j,
                ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P := by
              refine ENNReal.tsum_le_tsum fun j => ?_
              have hdisj : Pairwise (fun k₁ k₂ : {k : ℕ // j < k} =>
                  Disjoint (firstReturnEvent H₀ k₁.1) (firstReturnEvent H₀ k₂.1)) :=
                fun k₁ k₂ hne => firstReturnEvent_pairwiseDisjoint H₀ (fun h => hne (Subtype.ext h))
              have hsub : (⋃ k : {k : ℕ // j < k}, firstReturnEvent H₀ k.1) ⊆
                  notReturnedEvent H₀ j := by
                intro ω hω
                rcases Set.mem_iUnion.mp hω with ⟨⟨k, hjk⟩, hfre⟩
                intro i hi1 hij
                exact hfre.2.2 i hi1 (lt_of_le_of_lt hij hjk)
              calc ∑' k : ℕ, (if j < k then ∫⁻ ω in firstReturnEvent H₀ k,
                      ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P else 0)
                  = ∑' k : ℕ, ({k : ℕ | j < k}).indicator
                      (fun k => ∫⁻ ω in firstReturnEvent H₀ k,
                        ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P) k := by
                    congr 1; ext k; by_cases h : j < k <;> simp [Set.indicator, h]
                _ = ∑' k : {k : ℕ // j < k}, ∫⁻ ω in firstReturnEvent H₀ k.1,
                      ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P :=
                    (tsum_subtype {k : ℕ | j < k} _).symm
                _ = ∫⁻ ω in ⋃ k : {k : ℕ // j < k}, firstReturnEvent H₀ k.1,
                      ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P :=
                    (lintegral_iUnion (fun k : {k : ℕ // j < k} =>
                      measurableSet_firstReturnEvent H₀ k.1) hdisj _).symm
                _ ≤ ∫⁻ ω in notReturnedEvent H₀ j,
                      ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P :=
                    lintegral_mono_set hsub
      have h3 : ∀ j : ℕ,
          ∫⁻ ω in notReturnedEvent H₀ j, ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P =
            P (notReturnedEvent H₀ j) * ∫⁻ g, ENNReal.ofReal (dist o (g • o)) ∂μ.toMeasure := by
        intro j
        let f₁ : (ℤ → H) → ENNReal := (notReturnedEvent H₀ j).indicator 1
        let f₂ : (ℤ → H) → ENNReal := fun ω => ENNReal.ofReal (dist o (ω (j : ℤ) • o))
        have hf₁_m : Measurable f₁ :=
          measurable_const.indicator (measurableSet_notReturnedEvent H₀ j)
        have hf₂_m : Measurable f₂ :=
          ENNReal.measurable_ofReal.comp
            ((measurable_from_top (f := fun g => dist o (g • o))).comp (measurable_pi_apply (j : ℤ)))
        have hprod := map_prod_eq_prod_of_disjoint_coords μ
          {i : ℤ | 0 ≤ i ∧ i < (j : ℤ)} {(j : ℤ)}
          (by rw [Set.disjoint_singleton_right]; simp) f₁ f₂ hf₁_m hf₂_m
          (fun ω₁ ω₂ h => by
            have hiff := notReturnedEvent_dep H₀ j (fun i hi1 hi2 => h i ⟨hi1, hi2⟩)
            by_cases h1 : ω₁ ∈ notReturnedEvent H₀ j
            · simp [f₁, h1, hiff.mp h1]
            · simp [f₁, h1, mt hiff.mpr h1])
          (fun ω₁ ω₂ h => by dsimp [f₂]; rw [h (j : ℤ) rfl])
        have hLHS : ∫⁻ ω in notReturnedEvent H₀ j, ENNReal.ofReal (dist o (ω (j : ℤ) • o)) ∂P =
            ∫⁻ ω, f₁ ω * f₂ ω ∂P := by
          rw [← lintegral_indicator (measurableSet_notReturnedEvent H₀ j)]
          congr 1; ext ω
          by_cases h : ω ∈ notReturnedEvent H₀ j <;> simp [f₁, f₂, h]
        rw [hLHS]
        have hmap_mul : ∫⁻ ω, f₁ ω * f₂ ω ∂P =
            ∫⁻ p : ENNReal × ENNReal, p.1 * p.2 ∂(P.map (fun ω => (f₁ ω, f₂ ω))) :=
          (lintegral_map (measurable_fst.mul measurable_snd) (hf₁_m.prodMk hf₂_m)).symm
        rw [hmap_mul, hprod]
        change ∫⁻ p : ENNReal × ENNReal, id p.1 * id p.2 ∂((P.map f₁).prod (P.map f₂)) = _
        rw [lintegral_prod_mul measurable_id.aemeasurable measurable_id.aemeasurable,
            lintegral_map measurable_id hf₁_m, lintegral_map measurable_id hf₂_m]
        simp only [id_eq]
        have hI₁ : ∫⁻ ω, f₁ ω ∂P = P (notReturnedEvent H₀ j) := by
          dsimp [f₁]; rw [lintegral_indicator_one (measurableSet_notReturnedEvent H₀ j)]
        have hI₂ : ∫⁻ ω, f₂ ω ∂P = ∫⁻ g, ENNReal.ofReal (dist o (g • o)) ∂μ.toMeasure := by
          have hmap : P.map (fun ω : ℤ → H => ω (j : ℤ)) = μ.toMeasure := by
            dsimp [P, walkSpaceMeasure]
            exact Measure.infinitePi_map_eval (fun _ : ℤ => μ.toMeasure) (j : ℤ)
          rw [← hmap]
          exact (lintegral_map (μ := P)
            (f := fun g : H => ENNReal.ofReal (dist o (g • o)))
            (ENNReal.measurable_ofReal.comp measurable_from_top)
            (measurable_pi_apply (j : ℤ))).symm
        rw [hI₁, hI₂]
      rw [h1]
      refine lt_of_le_of_lt h2 ?_
      simp_rw [h3]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top hsum_notRet hstep_lint
    refine summable_of_sum_le (c := (∑' h : H₀, ENNReal.ofReal (μ₀.weight h * dist o (h.1 • o))).toReal)
      (fun h => mul_nonneg (μ₀.nonneg h) dist_nonneg) fun s => ?_
    have hle : ENNReal.ofReal (∑ h ∈ s, μ₀.weight h * dist o (h.1 • o)) ≤
        ∑' h : H₀, ENNReal.ofReal (μ₀.weight h * dist o (h.1 • o)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => mul_nonneg (μ₀.nonneg h) dist_nonneg)]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htsum_lt_top.ne).mpr hle |> fun h => by
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => mul_nonneg (μ₀.nonneg _) dist_nonneg)] at h
  -- Step 6: Exact block-product law of `retBlockEvent H₀ m h`.
  have hblock_law : ∀ (m : ℕ) (h : Fin m → H₀),
      P (retBlockEvent H₀ m h) = ∏ j : Fin m, ENNReal.ofReal (μ₀.weight (h j)) := by
    intro m
    induction m with
    | zero =>
      intro h
      have huniv : retBlockEvent H₀ 0 h = Set.univ := by
        ext ω; simp [retBlockEvent]
      simp [P, huniv]
    | succ m ih =>
      intro h
      let h_init : Fin m → H₀ := fun j => h j.castSucc
      let g_last : H₀ := h (Fin.last m)
      let A : ℕ → Set (ℤ → H) := fun N => retBlockEvent H₀ m h_init ∩ {ω | nthReturnTime H₀ m ω = N}
      let B : ℕ → Set (ℤ → H) := fun N => (walkShift^[N]) ⁻¹' hitSet g_last
      have hunion : retBlockEvent H₀ (m + 1) h = ⋃ N : ℕ, (A N ∩ B N) := by
        ext ω
        simp only [retBlockEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_preimage, A, B, hitSet, firstReturnHit]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨nthReturnTime H₀ m ω, ⟨⟨fun j => h1 j.castSucc, fun j => h2 j.castSucc⟩, rfl⟩,
            returnStep H₀ m ω, ?_, h2 (Fin.last m)⟩
          exact (firstReturnTime_eq_iff H₀ (h1 (Fin.last m))).mp rfl
        · rintro ⟨N, ⟨hinit, hN⟩, k, hfre, hhit⟩
          have hk_eq : returnStep H₀ m ω = k := by
            dsimp [returnStep]; rw [hN]
            exact (firstReturnTime_eq_iff H₀ hfre.1).mpr hfre
          refine ⟨fun j => Fin.lastCases ?_ (fun a => hinit.1 a) j,
                  fun j => Fin.lastCases ?_ (fun a => hinit.2 a) j⟩
          · change 1 ≤ returnStep H₀ m ω; rw [hk_eq]; exact hfre.1
          · change walkPos (walkShift^[nthReturnTime H₀ m ω] ω) (returnStep H₀ m ω) = _
            rw [hN, hk_eq]; exact hhit
      have hdisj : Pairwise (fun N₁ N₂ : ℕ => Disjoint (A N₁ ∩ B N₁) (A N₂ ∩ B N₂)) := by
        intro N₁ N₂ hne
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
      have hB_meas : ∀ N : ℕ, MeasurableSet (B N) := fun N =>
        (walkShift_iterate_measurePreserving μ N).measurable (hhitSet_meas g_last)
      have hAB_mul : ∀ N : ℕ, P (A N ∩ B N) = P (A N) * P (hitSet g_last) := fun N => by
        have hind := walkSpaceMeasure_inter_of_disjoint_coords μ
          {i : ℤ | 0 ≤ i ∧ i < (N : ℤ)} {i : ℤ | (N : ℤ) ≤ i}
          (Set.disjoint_left.mpr fun i hi1 hi2 => by
            simp only [Set.mem_ofPred_eq] at hi1 hi2; omega)
          (A N) (B N) (measurableSet_retBlockEvent_inter_time H₀ m h_init N) (hB_meas N)
          (fun ω₁ ω₂ hagree => retBlockEvent_inter_time_dep H₀ m h_init N
            (fun i hi1 hi2 => hagree i ⟨hi1, hi2⟩))
          (fun ω₁ ω₂ hagree => by
            simp only [B, Set.mem_preimage, hitSet, Set.mem_iUnion, firstReturnHit,
              Set.mem_inter_iff, Set.mem_ofPred_eq]
            refine exists_congr fun k => ?_
            have hsh : ∀ i : ℤ, 0 ≤ i → i < (k : ℤ) →
                (walkShift^[N] ω₁) i = (walkShift^[N] ω₂) i := fun i hi1 _ => by
              rw [walkShift_iterate, walkShift_iterate]
              exact hagree (i + (N : ℤ)) (show (N : ℤ) ≤ i + (N : ℤ) by omega)
            rw [firstReturnEvent_dep H₀ k hsh, walkPos_dep k hsh])
        rw [hind, (walkShift_iterate_measurePreserving μ N).measure_preimage
              (hhitSet_meas g_last).nullMeasurableSet]
      have hA_disj : Pairwise (fun N₁ N₂ : ℕ => Disjoint (A N₁) (A N₂)) := by
        intro N₁ N₂ hne
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.2.symm.trans h2.2)
      have hA_union : (⋃ N : ℕ, A N) = retBlockEvent H₀ m h_init := by
        ext ω; simp [A]
      rw [hunion,
          measure_iUnion hdisj (fun N =>
            (measurableSet_retBlockEvent_inter_time H₀ m h_init N).inter (hB_meas N))]
      simp_rw [hAB_mul]
      rw [ENNReal.tsum_mul_right,
          ← measure_iUnion hA_disj (fun N => measurableSet_retBlockEvent_inter_time H₀ m h_init N),
          hA_union, ih h_init, ← hμ₀_ofReal g_last, Fin.prod_univ_castSucc]
  -- Step 7: Positive linear drift via Fekete + Kingman + lower bound `walkExpectedDist μ₀ o m / m ≥ (ℓ / 2) * P(B_m)`.
  have hiso₀ : ∀ h : H₀, Isometry (fun y : Y => h • y) := fun h => hiso h.1
  have hsubadd : ∀ m n : ℕ,
      walkExpectedDist μ₀ o (m + n) ≤ walkExpectedDist μ₀ o m + walkExpectedDist μ₀ o n :=
    walkExpectedDist_add_le μ₀ o hiso₀ hμ₀_mom
  have ha_nn : ∀ m : ℕ, 0 ≤ walkExpectedDist μ₀ o m := fun m =>
    integral_nonneg fun _ => dist_nonneg
  have ha0 : walkExpectedDist μ₀ o 0 = 0 := by simp [walkExpectedDist, walkPos]
  obtain ⟨ℓ₀, hℓ₀_nn, hℓ₀_lim⟩ := fekete_tendsto (walkExpectedDist μ₀ o) ha_nn ha0 hsubadd
  -- Extract Kingman's a.s. drift from `hrw.kingman_km_kai`.
  obtain ⟨_, _, _, _, _, _, _, _, hkingman, _⟩ :=
    hrw.kingman_km_kai Y H o μ ℓ hcat hiso hsym hgen hmom hℓ hdrift
  -- Monotone sets `B_m := {ω | ∀ n ≥ m, ℓ / 2 ≤ dist o (walkPos ω n • o) / n}`.
  let B_ev : ℕ → Set (ℤ → H) :=
    fun m => {ω | ∀ n : ℕ, m ≤ n → ℓ / 2 ≤ dist o (walkPos ω n • o) / (n : ℝ)}
  have hB_meas : ∀ m : ℕ, MeasurableSet (B_ev m) := fun m => by
    have heq : B_ev m = ⋂ n : ℕ, if m ≤ n then
        (fun ω : ℤ → H => dist o (walkPos ω n • o) / (n : ℝ)) ⁻¹' Set.Ici (ℓ / 2) else Set.univ := by
      ext ω
      simp only [B_ev, Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun n => by by_cases h : m ≤ n <;> simp [h]
    rw [heq]
    refine MeasurableSet.iInter fun n => ?_
    split_ifs
    · exact (((measurable_from_top (f := fun g : H => dist o (g • o) / (n : ℝ))).comp
        (measurable_walkPos n)) measurableSet_Ici)
    · exact MeasurableSet.univ
  have hB_mono : Monotone B_ev := fun m₁ m₂ hle ω hω n hn => hω n (le_trans hle hn)
  have hB_union_one : P (⋃ m : ℕ, B_ev m) = 1 := by
    have hsub : {ω : ℤ → H | Tendsto (fun n : ℕ => dist o (walkPos ω n • o) / (n : ℝ))
        atTop (nhds ℓ)} ⊆ ⋃ m : ℕ, B_ev m := by
      intro ω hω
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually (le_mem_nhds (by linarith : ℓ / 2 < ℓ)))
      exact Set.mem_iUnion.mpr ⟨N, hN⟩
    have hcomp : P (⋃ m : ℕ, B_ev m)ᶜ = 0 := by
      refine measure_mono_null (Set.compl_subset_compl.mpr hsub) ?_
      exact ae_iff.mp hkingman
    have hmeas_u : MeasurableSet (⋃ m : ℕ, B_ev m) := MeasurableSet.iUnion hB_meas
    have hadd := measure_add_measure_compl hmeas_u (μ := P)
    rw [hcomp, add_zero, measure_univ] at hadd
    exact hadd
  have hPB_lim : Tendsto (fun m : ℕ => (P (B_ev m)).toReal) atTop (nhds 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P) hB_mono
    rw [hB_union_one] at ht
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
  -- Lower bound: `(ℓ / 2) * (P (B_ev m)).toReal ≤ walkExpectedDist μ₀ o m / m` for all `m ≥ 1`.
  have hlb : ∀ m : ℕ, 1 ≤ m → (ℓ / 2) * (P (B_ev m)).toReal ≤ walkExpectedDist μ₀ o m / (m : ℝ) := by
    intro m hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    let P₀ := walkSpaceMeasure μ₀
    have : IsProbabilityMeasure P₀ := isProbabilityMeasure_walkSpaceMeasure μ₀
    -- Equality of Lebesgue integrals of `dist o (walkPos ω₀ m • o)` and `dist o (walkPos ω (nthReturnTime m ω) • o)`.
    let Ω_m : Set (ℤ → H) := ⋃ h : Fin m → H₀, retBlockEvent H₀ m h
    have hret_disj : Pairwise (fun h₁ h₂ : Fin m → H₀ =>
        Disjoint (retBlockEvent H₀ m h₁) (retBlockEvent H₀ m h₂)) := by
      intro h₁ h₂ hne
      rw [Set.disjoint_left]
      intro ω ha hb
      apply hne; ext j
      exact (ha.2 j).symm.trans (hb.2 j)
    let cyl₀ : (Fin m → H₀) → Set (ℤ → H₀) := fun h => {ω₀ | ∀ j : Fin m, ω₀ (j : ℤ) = h j}
    have hcyl₀_meas : ∀ h : Fin m → H₀,
        @MeasurableSet (ℤ → H₀) (@MeasurableSpace.pi ℤ (fun _ => H₀) (fun _ => ⊤)) (cyl₀ h) :=
      fun h => measurableSet_fin_cylinder m h
    have hcyl₀_disj : Pairwise (fun h₁ h₂ : Fin m → H₀ => Disjoint (cyl₀ h₁) (cyl₀ h₂)) := by
      intro h₁ h₂ hne
      rw [Set.disjoint_left]
      intro ω₀ ha hb
      apply hne; ext j
      exact congrArg Subtype.val ((ha j).symm.trans (hb j))
    have hcyl₀_univ : (⋃ h : Fin m → H₀, cyl₀ h) = Set.univ := by
      ext ω₀
      simp only [Set.mem_iUnion, cyl₀, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨fun j => ω₀ (j : ℤ), fun _ => rfl⟩
    have hP₀_cyl : ∀ h : Fin m → H₀, P₀ (cyl₀ h) = P (retBlockEvent H₀ m h) := fun h => by
      rw [walkSpaceMeasure_fin_cylinder μ₀ m h, hblock_law m h]
    have hP_Ωm : P Ω_m = 1 := by
      rw [measure_iUnion hret_disj (fun h => measurableSet_retBlockEvent H₀ m h)]
      simp_rw [← hP₀_cyl]
      have h1 := measure_iUnion (μ := P₀) hcyl₀_disj hcyl₀_meas
      rw [← h1, hcyl₀_univ, measure_univ]
    have hP_inter : P (Ω_m ∩ B_ev m) = P (B_ev m) := by
      have hcompl0 : P Ω_mᶜ = 0 := by
        rw [measure_compl (MeasurableSet.iUnion fun h => measurableSet_retBlockEvent H₀ m h)
              (measure_ne_top P _), hP_Ωm, measure_univ, tsub_self]
      have hdiff0 : P (B_ev m \ Ω_m) = 0 :=
        measure_mono_null (fun _ h => h.2) hcompl0
      have hadd := measure_inter_add_sdiff (B_ev m) (MeasurableSet.iUnion fun h => measurableSet_retBlockEvent H₀ m h) (μ := P)
      rw [Set.inter_comm, hdiff0, add_zero] at hadd
      exact hadd
    -- On `Ω_m ∩ B_ev m`, `m ≤ nthReturnTime H₀ m ω`, hence `dist ≥ (ℓ / 2) * m`.
    have htime_ge : ∀ ω ∈ Ω_m, m ≤ nthReturnTime H₀ m ω := by
      intro ω hω
      rcases Set.mem_iUnion.mp hω with ⟨h, hmem⟩
      have hge : ∀ k ≤ m, k ≤ nthReturnTime H₀ k ω := by
        intro k hk
        induction k with
        | zero => exact le_rfl
        | succ k ih =>
          have h1 : 1 ≤ returnStep H₀ k ω := hmem.1 ⟨k, hk⟩
          have h2 := ih (Nat.le_of_succ_le hk)
          change k + 1 ≤ nthReturnTime H₀ k ω + returnStep H₀ k ω
          omega
      exact hge m le_rfl
    have hlint_eq :
        ∫⁻ ω in Ω_m, ENNReal.ofReal (dist o (walkPos ω (nthReturnTime H₀ m ω) • o)) ∂P =
        ENNReal.ofReal (walkExpectedDist μ₀ o m) := by
      have hint₀ := integrable_dist_walkPos μ₀ o hiso₀ hμ₀_mom m
      have hofR : ENNReal.ofReal (walkExpectedDist μ₀ o m) =
          ∫⁻ ω₀, ENNReal.ofReal (dist o (walkPos ω₀ m • o)) ∂P₀ :=
        ofReal_integral_eq_lintegral_ofReal hint₀ (Eventually.of_forall fun _ => dist_nonneg)
      have hli1 := lintegral_iUnion (μ := P)
        (fun h => measurableSet_retBlockEvent H₀ m h) hret_disj
        (fun ω => ENNReal.ofReal (dist o (walkPos ω (nthReturnTime H₀ m ω) • o)))
      have hli2 := lintegral_iUnion (μ := P₀) hcyl₀_meas hcyl₀_disj
        (fun ω₀ => ENNReal.ofReal (dist o (walkPos ω₀ m • o)))
      rw [hofR, hli1, ← setLIntegral_univ, ← hcyl₀_univ, hli2]
      congr 1; ext h
      rw [setLIntegral_congr_fun (measurableSet_retBlockEvent H₀ m h)
            (fun ω hω => by rw [walkPos_nthReturnTime_eq_finProd H₀ hω]),
          setLIntegral_congr_fun (hcyl₀_meas h)
            (fun ω₀ hω₀ => by
              have hwp : walkPos ω₀ m = finProd h := by
                rw [walkPos_eq_finProd]; congr 1; ext j; exact congrArg Subtype.val (hω₀ j)
              rw [hwp]),
          setLIntegral_const, setLIntegral_const, hP₀_cyl h]
      rfl
    have hENN_lb : ENNReal.ofReal ((ℓ / 2) * (m : ℝ)) * P (B_ev m) ≤
        ENNReal.ofReal (walkExpectedDist μ₀ o m) := by
      rw [← hlint_eq, ← hP_inter]
      calc ENNReal.ofReal ((ℓ / 2) * (m : ℝ)) * P (Ω_m ∩ B_ev m)
          = ∫⁻ _ω in Ω_m ∩ B_ev m, ENNReal.ofReal ((ℓ / 2) * (m : ℝ)) ∂P :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in Ω_m ∩ B_ev m,
              ENNReal.ofReal (dist o (walkPos ω (nthReturnTime H₀ m ω) • o)) ∂P := by
            refine setLIntegral_mono'
              ((MeasurableSet.iUnion fun h => measurableSet_retBlockEvent H₀ m h).inter (hB_meas m))
              fun ω ⟨hΩ, hB⟩ => ENNReal.ofReal_le_ofReal ?_
            have hge := htime_ge ω hΩ
            have hτ_pos : (0 : ℝ) < (nthReturnTime H₀ m ω : ℝ) := by
              have : 1 ≤ nthReturnTime H₀ m ω := le_trans hm1 hge
              exact_mod_cast this
            have h1 := (le_div_iff₀ hτ_pos).mp (hB (nthReturnTime H₀ m ω) hge)
            have h2 : (m : ℝ) ≤ (nthReturnTime H₀ m ω : ℝ) := by exact_mod_cast hge
            nlinarith [half_pos hℓ]
        _ ≤ ∫⁻ ω in Ω_m, ENNReal.ofReal (dist o (walkPos ω (nthReturnTime H₀ m ω) • o)) ∂P :=
            lintegral_mono_set Set.inter_subset_left
    have hreal_lb := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)) ENNReal.ofReal_ne_top).mpr hENN_lb
    rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg (half_pos hℓ).le hm_pos.le),
        ENNReal.toReal_ofReal (ha_nn m)] at hreal_lb
    rw [le_div_iff₀ hm_pos]
    linarith
  have hℓ₀_ge : ℓ / 2 ≤ ℓ₀ := by
    have hlim_l : Tendsto (fun m : ℕ => (ℓ / 2) * (P (B_ev m)).toReal) atTop (nhds (ℓ / 2)) := by
      simpa using (tendsto_const_nhds (x := ℓ / 2)).mul hPB_lim
    exact le_of_tendsto_of_tendsto hlim_l hℓ₀_lim
      (eventually_atTop.mpr ⟨1, fun m hm => hlb m hm⟩)
  exact ⟨μ₀, hμ₀_sym, hμ₀_gen, hμ₀_mom, ⟨ℓ₀, by linarith, hℓ₀_lim⟩⟩

end FirstReturnWalk

end SubgroupsCAT0Tits
end
