-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Two-Sided Random Walk Lemmas on `Measure.infinitePi`

Pure Mathlib lemmas for `CountableProb`, `walkSpaceMeasure`, `walkPos`, `walkNeg`,
`walkShift`, and `walkRev` (zero external axioms or cited inputs):
- Algebraic identities: `walkPos_add`, `walkNeg_eq_walkPos_rev`, `walkRev_involutive`,
  `walkPos_inv_eq_walkPos_reverseBlock`.
- Measure-preserving maps: `walkShift_measurePreserving`, `walkRev_measurePreserving`,
  and finite-reversal invariance on `Fin n`.
- Independence of disjoint coordinate blocks (including positive vs. negative times, and
  first-`k` vs. last-`k` increments for `n ≥ 2k`), used for `(R1)` and `(R2)`.
- Integrability and subadditivity of `dist o (walkPos ω n • o)` under `HasFiniteFirstMoment`.
-/

@[expose] public section

namespace SubgroupsCAT0Tits.WalkBasics

open MeasureTheory ProbabilityTheory Filter Topology

variable {G : Type*}

section Algebraic

lemma walkShift_iterate (k : ℕ) (ω : ℤ → G) (i : ℤ) :
    (walkShift^[k] ω) i = ω (i + (k : ℤ)) := by
  induction k generalizing ω i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    dsimp [walkShift]
    congr 1; omega

lemma walkPos_zero [Group G] (ω : ℤ → G) : walkPos ω 0 = 1 := rfl

lemma walkPos_succ [Group G] (ω : ℤ → G) (n : ℕ) :
    walkPos ω (n + 1) = walkPos ω n * ω (n : ℤ) := rfl

lemma walkPos_one [Group G] (ω : ℤ → G) : walkPos ω 1 = ω 0 := by
  simp [walkPos]

lemma walkPos_add [Group G] (ω : ℤ → G) (m n : ℕ) :
    walkPos ω (m + n) = walkPos ω m * walkPos (walkShift^[m] ω) n := by
  induction n with
  | zero => simp [walkPos]
  | succ n ih =>
    rw [← Nat.add_assoc, walkPos_succ, ih, walkPos_succ, mul_assoc]
    congr 2
    rw [walkShift_iterate]
    congr 1; omega

lemma walkPos_succ_shift [Group G] (ω : ℤ → G) (n : ℕ) :
    walkPos ω (n + 1) = ω 0 * walkPos (walkShift ω) n := by
  have h := walkPos_add ω 1 n
  rw [Nat.add_comm 1 n] at h
  simpa [walkPos_one] using h

lemma walkRev_involutive [Group G] (ω : ℤ → G) : walkRev (walkRev ω) = ω := by
  ext k
  dsimp [walkRev]
  have hk : -1 - (-1 - k) = k := by omega
  rw [hk, inv_inv]

lemma walkNeg_eq_walkPos_rev [Group G] (ω : ℤ → G) (n : ℕ) :
    walkNeg ω n = walkPos (walkRev ω) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walkNeg, walkPos_succ, ih]
    congr 1
    dsimp [walkRev]
    congr 2; omega

/-- `w_{-n}⁻¹ * w_n = w_{2n}(shift^{-n} ω)`: the concatenation of the negative and positive
walks of length `n` equals a single `2n`-step walk starting at coordinate `-n`. -/
lemma walkNeg_inv_mul_walkPos [Group G] (ω : ℤ → G) (n : ℕ) :
    (walkNeg ω n)⁻¹ * walkPos ω n = walkPos (fun k => ω (k - (n : ℤ))) (2 * n) := by
  have hneg : ∀ m : ℕ, (walkNeg ω m)⁻¹ = walkPos (fun k => ω (k - (m : ℤ))) m := by
    intro m
    induction m with
    | zero => simp [walkNeg, walkPos]
    | succ m ih =>
      rw [walkNeg, mul_inv_rev, inv_inv, ih]
      have hsplit := walkPos_add (fun k => ω (k - ((m + 1 : ℕ) : ℤ))) 1 m
      rw [Nat.add_comm 1 m] at hsplit
      rw [hsplit, walkPos_one]
      have harg1 : (-(m + 1 : ℕ) : ℤ) = (0 : ℤ) - ((m + 1 : ℕ) : ℤ) := by omega
      have harg2 : (fun k : ℤ => ω (k - (m : ℤ))) =
          walkShift^[1] (fun k : ℤ => ω (k - ((m + 1 : ℕ) : ℤ))) := by
        ext k
        rw [walkShift_iterate]
        congr 1; push_cast; ring
      rw [harg1, harg2]
  rw [hneg n]
  have h2 : 2 * n = n + n := by omega
  rw [h2, walkPos_add]
  congr 1
  congr 1
  ext k
  rw [walkShift_iterate]
  congr 1; omega

/-- Finite block reversal on coordinates `0, ..., n - 1`: sends `ω(i)` to `ω(n - 1 - i)⁻¹`
for `0 ≤ i < n`, and leaves all other coordinates fixed. -/
def finBlockRev [Group G] (n : ℕ) (ω : ℤ → G) : ℤ → G :=
  fun k => if 0 ≤ k ∧ k < (n : ℤ) then (ω ((n : ℤ) - 1 - k))⁻¹ else ω k

lemma finBlockRev_involutive [Group G] (n : ℕ) (ω : ℤ → G) :
    finBlockRev n (finBlockRev n ω) = ω := by
  ext k
  dsimp [finBlockRev]
  by_cases hk : 0 ≤ k ∧ k < (n : ℤ)
  · have hk' : 0 ≤ (n : ℤ) - 1 - k ∧ (n : ℤ) - 1 - k < (n : ℤ) := by omega
    simp only [hk, hk', and_self, ↓reduceIte, inv_inv]
    congr 1; omega
  · simp [hk]

/-- Reversing the first `n` increments turns `w_n` into `w_n⁻¹`, and turns the prefix `w_k`
(for `k ≤ n`) into the inverse of the suffix `g_{n-k+1} ⋯ g_n`. -/
lemma walkPos_finBlockRev_eq_inv [Group G] (ω : ℤ → G) {n k : ℕ} (hk : k ≤ n) :
    walkPos (finBlockRev n ω) k = (walkPos (walkShift^[n - k] ω) k)⁻¹ := by
  induction k with
  | zero => simp [walkPos]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [walkPos_succ, ih hk']
    have hsplit : walkPos (walkShift^[n - (k + 1)] ω) (k + 1) =
        walkPos (walkShift^[n - (k + 1)] ω) 1 *
        walkPos (walkShift^[1] (walkShift^[n - (k + 1)] ω)) k := by
      have h := walkPos_add (walkShift^[n - (k + 1)] ω) 1 k
      rw [Nat.add_comm 1 k] at h; exact h
    rw [hsplit, mul_inv_rev, walkPos_one]
    have hsh : walkShift^[1] (walkShift^[n - (k + 1)] ω) = walkShift^[n - k] ω := by
      ext i
      rw [walkShift_iterate, walkShift_iterate, walkShift_iterate]
      congr 1; omega
    rw [hsh]
    congr 1
    dsimp [finBlockRev]
    have hcond : 0 ≤ (k : ℤ) ∧ (k : ℤ) < (n : ℤ) := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), walkShift_iterate]
    congr 2; omega

lemma walkPos_finBlockRev_full [Group G] (ω : ℤ → G) (n : ℕ) :
    walkPos (finBlockRev n ω) n = (walkPos ω n)⁻¹ := by
  simpa using walkPos_finBlockRev_eq_inv ω (le_refl n)

end Algebraic

section MeasureTheory

/-- Helper instance for the discrete measurable space on `G`. -/
local instance discreteMeas (G : Type*) : MeasurableSpace G := ⊤

lemma isProbabilityMeasure_walkSpaceMeasure (μ : CountableProb G) :
    @IsProbabilityMeasure (ℤ → G) (@MeasurableSpace.pi ℤ (fun _ => G) (fun _ => ⊤))
      (walkSpaceMeasure μ) := by
  dsimp [walkSpaceMeasure]
  infer_instance

lemma inv_measurePreserving [Group G] (μ : CountableProb G) (hsym : μ.IsSymmetric) :
    MeasurePreserving (fun g : G => g⁻¹) μ.toMeasure μ.toMeasure := by
  refine ⟨measurable_from_top, ?_⟩
  ext s _
  rw [Measure.map_apply measurable_from_top MeasurableSet.of_discrete]
  dsimp [CountableProb.toMeasure]
  rw [PMF.toMeasure_apply (p := μ.toPMF) (hs := MeasurableSet.of_discrete),
      PMF.toMeasure_apply (p := μ.toPMF) (hs := MeasurableSet.of_discrete)]
  have h1 : ∀ g : G, ((fun g : G => g⁻¹) ⁻¹' s).indicator (⇑μ.toPMF) g =
      s.indicator (⇑μ.toPMF) g⁻¹ := fun g => by
    by_cases hg : g⁻¹ ∈ s
    · rw [Set.indicator_of_mem (show g ∈ (fun g : G => g⁻¹) ⁻¹' s from hg),
          Set.indicator_of_mem hg]
      change ENNReal.ofReal (μ.weight g) = ENNReal.ofReal (μ.weight g⁻¹)
      rw [hsym g]
    · rw [Set.indicator_of_notMem (show g ∉ (fun g : G => g⁻¹) ⁻¹' s from hg),
          Set.indicator_of_notMem hg]
  change ∑' g : G, ((fun g : G => g⁻¹) ⁻¹' s).indicator (⇑μ.toPMF) g =
    ∑' g : G, s.indicator (⇑μ.toPMF) g
  simp_rw [h1]
  exact (Equiv.inv G).tsum_eq (s.indicator (⇑μ.toPMF))

lemma reindex_measurePreserving (μ : CountableProb G) (e : ℤ ≃ ℤ) :
    MeasurePreserving (fun (ω : ℤ → G) (k : ℤ) => ω (e.symm k))
      (walkSpaceMeasure μ) (walkSpaceMeasure μ) := by
  refine ⟨Measurable.of_eval (fun k => measurable_pi_apply (e.symm k)), ?_⟩
  dsimp [walkSpaceMeasure]
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => μ.toMeasure) e
  have hfn : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => G) e) : (ℤ → G) → (ℤ → G)) =
      fun ω k => ω (e.symm k) := by
    funext ω k
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hfn] at h
  exact h

lemma walkShift_measurePreserving (μ : CountableProb G) :
    MeasurePreserving (walkShift (G := G)) (walkSpaceMeasure μ) (walkSpaceMeasure μ) := by
  have heq : walkShift (G := G) = fun ω k => ω ((Equiv.addRight (1 : ℤ)).symm.symm k) := rfl
  rw [heq]
  exact reindex_measurePreserving μ (Equiv.addRight (1 : ℤ)).symm

lemma walkShift_iterate_measurePreserving (μ : CountableProb G) (k : ℕ) :
    MeasurePreserving (walkShift (G := G)^[k]) (walkSpaceMeasure μ) (walkSpaceMeasure μ) :=
  (walkShift_measurePreserving μ).iterate k

lemma walkRev_measurePreserving [Group G] (μ : CountableProb G) (hsym : μ.IsSymmetric) :
    MeasurePreserving (walkRev (G := G)) (walkSpaceMeasure μ) (walkSpaceMeasure μ) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun k => -1 - k
      invFun := fun k => -1 - k
      left_inv := fun k => by ring
      right_inv := fun k => by ring }
  let f1 : (ℤ → G) → (ℤ → G) := fun ω k => (ω k)⁻¹
  let f2 : (ℤ → G) → (ℤ → G) := fun ω k => ω (e.symm k)
  have hcomp : walkRev (G := G) = f1 ∘ f2 := rfl
  rw [hcomp]
  have hf1 : MeasurePreserving f1 (walkSpaceMeasure μ) (walkSpaceMeasure μ) := by
    refine ⟨Measurable.of_eval (fun k => measurable_from_top.comp (measurable_pi_apply k)), ?_⟩
    dsimp [walkSpaceMeasure]
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℤ => μ.toMeasure)
      (f := fun (_ : ℤ) (g : G) => g⁻¹) (fun _ => measurable_from_top)
    rw [h]
    congr 1; funext k
    exact (inv_measurePreserving μ hsym).map_eq
  exact hf1.comp (reindex_measurePreserving μ e)

lemma finBlockRev_measurePreserving [Group G] (μ : CountableProb G) (hsym : μ.IsSymmetric)
    (n : ℕ) :
    MeasurePreserving (finBlockRev (G := G) n) (walkSpaceMeasure μ) (walkSpaceMeasure μ) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun k => if 0 ≤ k ∧ k < (n : ℤ) then (n : ℤ) - 1 - k else k
      invFun := fun k => if 0 ≤ k ∧ k < (n : ℤ) then (n : ℤ) - 1 - k else k
      left_inv := fun k => by
        by_cases hk : 0 ≤ k ∧ k < (n : ℤ)
        · have hk' : 0 ≤ (n : ℤ) - 1 - k ∧ (n : ℤ) - 1 - k < (n : ℤ) := by omega
          simp [hk, hk']
        · simp [hk]
      right_inv := fun k => by
        by_cases hk : 0 ≤ k ∧ k < (n : ℤ)
        · have hk' : 0 ≤ (n : ℤ) - 1 - k ∧ (n : ℤ) - 1 - k < (n : ℤ) := by omega
          simp [hk, hk']
        · simp [hk] }
  let invMask : ℤ → G → G := fun k g => if 0 ≤ k ∧ k < (n : ℤ) then g⁻¹ else g
  let f1 : (ℤ → G) → (ℤ → G) := fun ω k => invMask k (ω k)
  let f2 : (ℤ → G) → (ℤ → G) := fun ω k => ω (e.symm k)
  have hcomp : finBlockRev (G := G) n = f1 ∘ f2 := by
    ext ω k
    dsimp [finBlockRev, f1, f2, invMask, e]
    split_ifs <;> rfl
  rw [hcomp]
  have hf1 : MeasurePreserving f1 (walkSpaceMeasure μ) (walkSpaceMeasure μ) := by
    refine ⟨Measurable.of_eval (fun k => (measurable_from_top (f := invMask k)).comp (measurable_pi_apply k)), ?_⟩
    dsimp [walkSpaceMeasure]
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℤ => μ.toMeasure)
      (f := invMask) (fun _ => measurable_from_top)
    rw [h]
    congr 1; funext k
    dsimp [invMask]
    split_ifs
    · exact (inv_measurePreserving μ hsym).map_eq
    · exact Measure.map_id
  exact hf1.comp (reindex_measurePreserving μ e)

lemma measurable_walkPos [Group G] [Countable G] (n : ℕ) :
    Measurable (fun ω : ℤ → G => walkPos ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hprod : Measurable (fun p : G × G => p.1 * p.2) := by
      classical
      intro s _
      have hunion : (fun p : G × G => p.1 * p.2) ⁻¹' s =
          ⋃ a : G, ⋃ b : G, if a * b ∈ s then ({a} : Set G) ×ˢ ({b} : Set G) else ∅ := by
        ext ⟨a, b⟩
        simp only [Set.mem_preimage, Set.mem_iUnion]
        constructor
        · intro h; exact ⟨a, b, by simp [h]⟩
        · rintro ⟨a', b', h⟩
          split_ifs at h with hab
          · simp only [Set.mem_prod, Set.mem_singleton_iff] at h
            rw [h.1, h.2]; exact hab
          · simp at h
      rw [hunion]
      refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
      split_ifs
      · exact (MeasurableSet.of_discrete).prod (MeasurableSet.of_discrete)
      · exact MeasurableSet.empty
    exact hprod.comp (ih.prodMk (measurable_pi_apply (n : ℤ)))

lemma measurable_walkNeg [Group G] [Countable G] (n : ℕ) :
    Measurable (fun ω : ℤ → G => walkNeg ω n) := by
  have heq : (fun ω : ℤ → G => walkNeg ω n) = (fun ω => walkPos (walkRev ω) n) := by
    ext ω; exact walkNeg_eq_walkPos_rev ω n
  rw [heq]
  exact (measurable_walkPos n).comp
    (Measurable.of_eval (fun k => measurable_from_top.comp (measurable_pi_apply (-1 - k))))

private lemma comap_le_iSup_of_dep [Group G] {γ : Type*} [MeasurableSpace γ]
    (S : Set ℤ) (φ : (ℤ → G) → γ)
    (hφ_meas : Measurable φ) (hφ_dep : ∀ ω₁ ω₂, (∀ i ∈ S, ω₁ i = ω₂ i) → φ ω₁ = φ ω₂) :
    MeasurableSpace.comap φ ‹MeasurableSpace γ› ≤
      ⨆ i ∈ S, MeasurableSpace.comap (fun ω : ℤ → G => ω i) ⊤ := by
  classical
  let extS : (S → G) → (ℤ → G) := fun u k => if hk : k ∈ S then u ⟨k, hk⟩ else 1
  have hext_meas : Measurable extS := by
    refine Measurable.of_eval (fun k => ?_)
    dsimp [extS]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]; exact measurable_pi_apply (a := (⟨k, hk⟩ : S))
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hfac : φ = (φ ∘ extS) ∘ (fun (ω : ℤ → G) (j : S) => ω j.1) := by
    ext ω
    exact hφ_dep ω (extS (fun j : S => ω j.1)) fun i hi => by simp [extS, hi]
  have hrest_meas : @Measurable (ℤ → G) (S → G)
      (⨆ i ∈ S, MeasurableSpace.comap (fun ω : ℤ → G => ω i) ⊤) _
      (fun (ω : ℤ → G) (j : S) => ω j.1) := by
    let _ : MeasurableSpace (ℤ → G) := ⨆ i ∈ S, MeasurableSpace.comap (fun ω : ℤ → G => ω i) ⊤
    refine Measurable.of_eval (fun j => ?_)
    exact Measurable.mono (comap_measurable (fun ω : ℤ → G => ω j.1))
      (le_iSup₂_of_le j.1 j.2 le_rfl) le_rfl
  rw [hfac]
  exact ((hφ_meas.comp hext_meas).comp hrest_meas).comap_le

/-- Independence of two measurable functions depending on disjoint coordinate sets `I` and `J`
of the two-sided i.i.d. path space `(ℤ → G, walkSpaceMeasure μ)`. -/
lemma indepFun_of_disjoint_coords [Group G] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : CountableProb G) (I J : Set ℤ) (hIJ : Disjoint I J)
    (f : (ℤ → G) → α) (g : (ℤ → G) → β)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_dep : ∀ ω₁ ω₂, (∀ i ∈ I, ω₁ i = ω₂ i) → f ω₁ = f ω₂)
    (hg_dep : ∀ ω₁ ω₂, (∀ j ∈ J, ω₁ j = ω₂ j) → g ω₁ = g ω₂) :
    IndepFun f g (walkSpaceMeasure μ) := by
  have : IsProbabilityMeasure (walkSpaceMeasure μ) := isProbabilityMeasure_walkSpaceMeasure μ
  have hind : iIndepFun (fun (i : ℤ) (ω : ℤ → G) => ω i) (walkSpaceMeasure μ) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    have hmap : ∀ i : ℤ, (walkSpaceMeasure μ).map (fun ω : ℤ → G => ω i) = μ.toMeasure := fun i => by
      dsimp [walkSpaceMeasure]
      exact Measure.infinitePi_map_eval (fun _ : ℤ => μ.toMeasure) i
    simp_rw [hmap]
    exact Measure.map_id
  have hle_coord : ∀ i : ℤ, MeasurableSpace.comap (fun ω : ℤ → G => ω i) ⊤ ≤
      (@MeasurableSpace.pi ℤ (fun _ => G) (fun _ => ⊤)) :=
    fun i => (measurable_pi_apply i).comap_le
  have hind_sup := indep_iSup_of_disjoint hle_coord hind hIJ
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_sup
    (comap_le_iSup_of_dep J g hg_meas hg_dep)) (comap_le_iSup_of_dep I f hf_meas hf_dep)

/-- Joint distribution of two measurable functions depending on disjoint coordinate sets is the
product of their marginal distributions. -/
lemma map_prod_eq_prod_of_disjoint_coords [Group G] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : CountableProb G) (I J : Set ℤ) (hIJ : Disjoint I J)
    (f : (ℤ → G) → α) (g : (ℤ → G) → β)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_dep : ∀ ω₁ ω₂, (∀ i ∈ I, ω₁ i = ω₂ i) → f ω₁ = f ω₂)
    (hg_dep : ∀ ω₁ ω₂, (∀ j ∈ J, ω₁ j = ω₂ j) → g ω₁ = g ω₂) :
    (walkSpaceMeasure μ).map (fun ω => (f ω, g ω)) =
      ((walkSpaceMeasure μ).map f).prod ((walkSpaceMeasure μ).map g) := by
  have : IsProbabilityMeasure (walkSpaceMeasure μ) := isProbabilityMeasure_walkSpaceMeasure μ
  exact (indepFun_of_disjoint_coords μ I J hIJ f g hf_meas hg_meas hf_dep hg_dep).map_prod_eq_prod_map_map
    hf_meas.aemeasurable hg_meas.aemeasurable

/-- Lebesgue integral against `μ.toMeasure` equals the `tsum` over `G`. -/
lemma lintegral_toMeasure_eq_tsum (μ : CountableProb G) (f : G → ENNReal) :
    ∫⁻ g, f g ∂μ.toMeasure = ∑' g : G, ENNReal.ofReal (μ.weight g) * f g := by
  dsimp [CountableProb.toMeasure]
  rw [← PMF.restrict_toMeasure_support μ.toPMF,
      MeasureTheory.lintegral_countable f μ.toPMF.support_countable]
  have h1 : ∀ a : μ.toPMF.support, f a.1 * μ.toPMF.toMeasure {a.1} =
      ENNReal.ofReal (μ.weight a.1) * f a.1 := fun a => by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mul_comm]
    rfl
  simp_rw [h1]
  refine tsum_subtype_eq_of_support_subset (f := fun g : G => ENNReal.ofReal (μ.weight g) * f g) ?_
  intro g hg
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hg
  exact hg.1

/-- Integrability of one-step displacement `ω ↦ d(o, ω(k) • o)` under `HasFiniteFirstMoment`. -/
lemma integrable_dist_step {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : CountableProb G) (o : X) (hmom : μ.HasFiniteFirstMoment o) (k : ℤ) :
    Integrable (fun ω : ℤ → G => dist o (ω k • o)) (walkSpaceMeasure μ) := by
  have hmap : (walkSpaceMeasure μ).map (fun ω : ℤ → G => ω k) = μ.toMeasure := by
    dsimp [walkSpaceMeasure]; exact Measure.infinitePi_map_eval (fun _ : ℤ => μ.toMeasure) k
  have hcomp : Integrable (fun g : G => dist o (g • o)) μ.toMeasure := by
    refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_toMeasure_eq_tsum]
    have hterm : ∀ g : G, ENNReal.ofReal (μ.weight g) * ‖dist o (g • o)‖ₑ =
        ENNReal.ofReal (μ.weight g * dist o (g • o)) := fun g => by
      rw [Real.enorm_eq_ofReal dist_nonneg, ← ENNReal.ofReal_mul (μ.nonneg g)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (μ.nonneg g) dist_nonneg) hmom]
    exact ENNReal.ofReal_lt_top
  rw [← hmap] at hcomp
  exact hcomp.comp_measurable (measurable_pi_apply k)

/-- Integrability of `n`-step displacement `ω ↦ d(o, walkPos ω n • o)` under isometric action
and `HasFiniteFirstMoment`. -/
lemma integrable_dist_walkPos {X : Type*} [Group G] [Countable G] [MetricSpace X] [MulAction G X]
    (μ : CountableProb G) (o : X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (hmom : μ.HasFiniteFirstMoment o) (n : ℕ) :
    Integrable (fun ω : ℤ → G => dist o (walkPos ω n • o)) (walkSpaceMeasure μ) := by
  induction n with
  | zero =>
    have : IsProbabilityMeasure (walkSpaceMeasure μ) := isProbabilityMeasure_walkSpaceMeasure μ
    simp [walkPos]
  | succ n ih =>
    have hmeas : AEStronglyMeasurable (fun ω : ℤ → G => dist o (walkPos ω (n + 1) • o))
        (walkSpaceMeasure μ) :=
      ((measurable_from_top (f := fun g : G => dist o (g • o))).comp
        (measurable_walkPos (n + 1))).aestronglyMeasurable
    refine Integrable.mono' (ih.add (integrable_dist_step μ o hmom (n : ℤ))) hmeas ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg dist_nonneg, walkPos_succ, mul_smul]
    calc dist o (walkPos ω n • (ω (n : ℤ) • o))
        ≤ dist o (walkPos ω n • o) + dist (walkPos ω n • o) (walkPos ω n • (ω (n : ℤ) • o)) :=
          dist_triangle _ _ _
      _ = dist o (walkPos ω n • o) + dist o (ω (n : ℤ) • o) := by
          rw [(hiso (walkPos ω n)).dist_eq]

/-- Subadditivity of expected walk displacement:
`𝔼[d(o, w_{m+n} • o)] ≤ 𝔼[d(o, w_m • o)] + 𝔼[d(o, w_n • o)]`. -/
lemma walkExpectedDist_add_le {X : Type*} [Group G] [Countable G] [MetricSpace X] [MulAction G X]
    (μ : CountableProb G) (o : X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (hmom : μ.HasFiniteFirstMoment o) (m n : ℕ) :
    walkExpectedDist μ o (m + n) ≤ walkExpectedDist μ o m + walkExpectedDist μ o n := by
  dsimp [walkExpectedDist]
  have hint_m := integrable_dist_walkPos μ o hiso hmom m
  have hint_n := integrable_dist_walkPos μ o hiso hmom n
  have hint_mn := integrable_dist_walkPos μ o hiso hmom (m + n)
  have hmp := walkShift_iterate_measurePreserving μ m
  have hint_shift : Integrable (fun ω : ℤ → G => dist o (walkPos (walkShift^[m] ω) n • o))
      (walkSpaceMeasure μ) :=
    hmp.integrable_comp_of_integrable hint_n
  have hpt : ∀ ω : ℤ → G,
      dist o (walkPos ω (m + n) • o) ≤
        dist o (walkPos ω m • o) + dist o (walkPos (walkShift^[m] ω) n • o) := fun ω => by
    rw [walkPos_add, mul_smul]
    calc dist o (walkPos ω m • (walkPos (walkShift^[m] ω) n • o))
        ≤ dist o (walkPos ω m • o) +
            dist (walkPos ω m • o) (walkPos ω m • (walkPos (walkShift^[m] ω) n • o)) :=
          dist_triangle _ _ _
      _ = dist o (walkPos ω m • o) + dist o (walkPos (walkShift^[m] ω) n • o) := by
          rw [(hiso (walkPos ω m)).dist_eq]
  calc ∫ ω, dist o (walkPos ω (m + n) • o) ∂(walkSpaceMeasure μ)
      ≤ ∫ ω, (dist o (walkPos ω m • o) + dist o (walkPos (walkShift^[m] ω) n • o))
          ∂(walkSpaceMeasure μ) :=
        integral_mono hint_mn (hint_m.add hint_shift) hpt
    _ = (∫ ω, dist o (walkPos ω m • o) ∂(walkSpaceMeasure μ)) +
          (∫ ω, dist o (walkPos (walkShift^[m] ω) n • o) ∂(walkSpaceMeasure μ)) :=
        integral_add hint_m hint_shift
    _ = (∫ ω, dist o (walkPos ω m • o) ∂(walkSpaceMeasure μ)) +
          (∫ ω, dist o (walkPos ω n • o) ∂(walkSpaceMeasure μ)) := by
        congr 1
        have hcomp := integral_map (μ := walkSpaceMeasure μ) hmp.measurable.aemeasurable
          (f := fun ω : ℤ → G => dist o (walkPos ω n • o))
          ((measurable_from_top (f := fun g : G => dist o (g • o))).comp
            (measurable_walkPos n)).aestronglyMeasurable
        rw [hmp.map_eq] at hcomp
        exact hcomp.symm

end MeasureTheory

end SubgroupsCAT0Tits.WalkBasics
