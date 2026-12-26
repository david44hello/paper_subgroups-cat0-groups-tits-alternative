-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Proofs.Amenability
public import SubgroupsCAT0Tits.Proofs.CAT0Basics

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity & Consistency Witnesses for `SubgroupsCAT0Tits.Defs`

Demonstrates that the core geometric structures, probability measures, splitting data,
spherical building atlas axioms, and Part 2 external hypotheses in `SubgroupsCAT0Tits/Defs.lean`
are simultaneously satisfiable on concrete mathematical objects (zero contradictory or vacuous
assumptions):
- `isCAT0_real` & `hasFlatRankLE_real`: `ℝ` is CAT(0) of flat rank `≤ 1`.
- `isGeometricAction_Z_real` & `adamsBallmannCaprace_Z_real`: `Multiplicative ℤ ↷ ℝ` by
  translations is a geometric CAT(0) action satisfying `AdamsBallmannCaprace`.
- `minimalSplittingData_Z_real` & `higherRankPart2Inputs_Z_real`: concrete `MinimalSplittingData`
  (`m = 1, k = 0`) and `HigherRankPart2Inputs` for `Multiplicative ℤ ↷ ℝ`.
- `countableProb_Z_symm`: concrete symmetric generating `CountableProb (Multiplicative ℤ)`
  with finite first moment on `ℝ`.
- `isThickSphericalBuilding_fin3`: the 3-point discrete space `(Fin 3, d_π)` satisfies the
  full Kleiner–Leeb `IsThickSphericalBuilding` atlas axiom (`d = 1`, `W = O(1) = {±1}`).
-/

@[expose] public section

namespace SubgroupsCAT0Tits.NonVacuity

/-! ### 1. `ℝ` is CAT(0) of flat rank `≤ 1` -/

theorem isCAT0_real : IsCAT0 ℝ := by
  refine ⟨fun x y => ⟨fun t => (1 - t) * x + t * y, ?_⟩, ?_⟩
  · refine ⟨by ring, by ring, fun s _ t _ => ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have h : ((1 - s) * x + s * y) - ((1 - t) * x + t * y) = (s - t) * (y - x) := by ring
    rw [h, abs_mul, abs_sub_comm y x]
  · intro x y z γ η hγ hη t ht u hu
    have hγt : γ t = (1 - t) * x + t * y := by
      have h1 : |γ t - x| = t * |x - y| := by
        have := hγ.2.2 t ht 0 ⟨le_rfl, zero_le_one⟩
        rw [hγ.1, sub_zero, abs_of_nonneg ht.1, Real.dist_eq, Real.dist_eq] at this
        exact this
      have h2 : |γ t - y| = (1 - t) * |x - y| := by
        have := hγ.2.2 t ht 1 ⟨zero_le_one, le_rfl⟩
        rw [hγ.2.1, Real.dist_eq, Real.dist_eq] at this
        have habs : |t - 1| = 1 - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
        rw [habs] at this
        exact this
      by_cases hxy : x ≤ y
      · have hxy' : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [hxy'] at h1 h2
        rcases abs_cases (γ t - x) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
        rcases abs_cases (γ t - y) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> nlinarith [ht.1, ht.2]
      · have hxy' : |x - y| = x - y := abs_of_nonneg (by linarith)
        rw [hxy'] at h1 h2
        rcases abs_cases (γ t - x) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
        rcases abs_cases (γ t - y) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> nlinarith [ht.1, ht.2]
    have hηu : η u = (1 - u) * x + u * z := by
      have h1 : |η u - x| = u * |x - z| := by
        have := hη.2.2 u hu 0 ⟨le_rfl, zero_le_one⟩
        rw [hη.1, sub_zero, abs_of_nonneg hu.1, Real.dist_eq, Real.dist_eq] at this
        exact this
      have h2 : |η u - z| = (1 - u) * |x - z| := by
        have := hη.2.2 u hu 1 ⟨zero_le_one, le_rfl⟩
        rw [hη.2.1, Real.dist_eq, Real.dist_eq] at this
        have habs : |u - 1| = 1 - u := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
        rw [habs] at this
        exact this
      by_cases hxz : x ≤ z
      · have hxz' : |x - z| = z - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [hxz'] at h1 h2
        rcases abs_cases (η u - x) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
        rcases abs_cases (η u - z) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> nlinarith [hu.1, hu.2]
      · have hxz' : |x - z| = x - z := abs_of_nonneg (by linarith)
        rw [hxz'] at h1 h2
        rcases abs_cases (η u - x) with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;>
        rcases abs_cases (η u - z) with ⟨h2a, _⟩ | ⟨h2a, _⟩ <;> nlinarith [hu.1, hu.2]
    rw [hγt, hηu, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, sq_abs, sq_abs]
    linarith [show (((1 - t) * x + t * y) - ((1 - u) * x + u * z)) ^ 2 =
      (t ^ 2 - t * u) * (x - y) ^ 2 + (u ^ 2 - t * u) * (x - z) ^ 2 + t * u * (y - z) ^ 2 by ring]

private noncomputable def eVec {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single k 1)

private theorem eVec_apply {d : ℕ} (k i : Fin d) :
    eVec k i = if i = k then 1 else 0 := by
  simp [eVec]

private theorem norm_eVec {d : ℕ} (k : Fin d) : ‖eVec k‖ = 1 := by
  have hsq : ‖eVec k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖eVec k i‖ ^ 2 = if i = k then 1 else 0 := fun i => by
      rw [eVec_apply]; split_ifs <;> simp
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (eVec k)]

theorem hasFlatRankLE_real : HasFlatRankLE ℝ 1 := by
  intro d f hf
  by_contra hgt
  push Not at hgt
  have h0 : 0 < d := by omega
  have h1 : 1 < d := by omega
  let k₀ : Fin d := ⟨0, h0⟩
  let k₁ : Fin d := ⟨1, h1⟩
  have hne : k₀ ≠ k₁ := by simp [k₀, k₁]
  have hd0 : dist (f (eVec k₀)) (f 0) = 1 := by
    rw [hf.dist_eq, dist_zero_right, norm_eVec]
  have hd1 : dist (f (eVec k₁)) (f 0) = 1 := by
    rw [hf.dist_eq, dist_zero_right, norm_eVec]
  have hd01 : dist (f (eVec k₀)) (f (eVec k₁)) ^ 2 = 2 := by
    rw [hf.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(eVec k₀ - eVec k₁) i‖ ^ 2 =
        (if i = k₀ then (1 : ℝ) else 0) + (if i = k₁ then (1 : ℝ) else 0) := by
      intro i
      rw [PiLp.sub_apply, eVec_apply, eVec_apply]
      by_cases hi0 : i = k₀
      · subst hi0; simp [hne]
      · by_cases hi1 : i = k₁
        · subst hi1; simp [hne.symm]
        · simp [hi0, hi1]
    simp_rw [hterm, Finset.sum_add_distrib]
    norm_num
  rw [Real.dist_eq] at hd0 hd1 hd01
  have ha : (f (eVec k₀) - f 0) ^ 2 = 1 := by rw [← sq_abs, hd0]; norm_num
  have hb : (f (eVec k₁) - f 0) ^ 2 = 1 := by rw [← sq_abs, hd1]; norm_num
  have hab : (f (eVec k₀) - f (eVec k₁)) ^ 2 = 2 := by rw [← sq_abs]; exact hd01
  rcases sq_eq_one_iff.mp ha with ha1 | ha1 <;>
  rcases sq_eq_one_iff.mp hb with hb1 | hb1 <;> nlinarith

/-! ### 2. Geometric Action `Multiplicative ℤ ↷ ℝ`, Splitting Data, and Part 2 Inputs -/

def toRealZ (g : Multiplicative ℤ) : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ)

@[instance_reducible]
def mulZActionReal : MulAction (Multiplicative ℤ) ℝ where
  smul g x := x + toRealZ g
  one_smul x := by
    change x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = x
    simp
  mul_smul g h x := by
    change x + ((Multiplicative.toAdd (g * h) : ℤ) : ℝ) =
      (x + ((Multiplicative.toAdd h : ℤ) : ℝ)) + ((Multiplicative.toAdd g : ℤ) : ℝ)
    simp [toAdd_mul]
    ring

theorem isGeometricAction_Z_real :
    @IsGeometricAction (Multiplicative ℤ) ℝ _ _ mulZActionReal := by
  let _ : MulAction (Multiplicative ℤ) ℝ := mulZActionReal
  refine ⟨isCAT0_real, ?_, ?_, ?_⟩
  · intro g
    exact Isometry.of_dist_eq fun x y => by
      change dist (x + toRealZ g) (y + toRealZ g) = dist x y
      simp [Real.dist_eq]
  · intro K hK
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hK.isBounded
    let N : ℤ := ⌈2 * max R 0⌉ + 1
    refine Set.Finite.subset (Set.finite_Icc (-N) N |>.image Multiplicative.ofAdd) ?_
    intro g hg
    rcases hg with ⟨y, ⟨x, hxK, rfl⟩, hyK⟩
    have hx : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hxK
    have hy : |x + toRealZ g| ≤ R := by
      have h1 := hR hyK
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      exact h1
    have hgn : |toRealZ g| ≤ 2 * max R 0 := by
      have hR0 : R ≤ max R 0 := le_max_left _ _
      have htri := abs_add_le (x + toRealZ g) (-x)
      rw [add_neg_cancel_comm, abs_neg] at htri
      linarith
    have hceil : 2 * max R 0 ≤ (⌈2 * max R 0⌉ : ℝ) := Int.le_ceil _
    have hN : (N : ℝ) = (⌈2 * max R 0⌉ : ℝ) + 1 := by simp [N]
    rcases abs_le.mp hgn with ⟨h1, h2⟩
    dsimp only [toRealZ] at h1 h2
    have hlow : ((-N : ℤ) : ℝ) ≤ ((Multiplicative.toAdd g : ℤ) : ℝ) := by
      push_cast; linarith
    have hhigh : ((Multiplicative.toAdd g : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      linarith
    refine ⟨Multiplicative.toAdd g, ⟨Int.cast_le.mp hlow, Int.cast_le.mp hhigh⟩, by simp⟩
  · refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, fun x => ?_⟩
    refine ⟨Multiplicative.ofAdd ⌊x⌋, x - (⌊x⌋ : ℝ),
      ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩, ?_⟩
    change (x - (⌊x⌋ : ℝ)) + ((Multiplicative.toAdd (Multiplicative.ofAdd ⌊x⌋) : ℤ) : ℝ) = x
    simp

theorem adamsBallmannCaprace_Z_real :
    @AdamsBallmannCaprace (Multiplicative ℤ) ℝ _ _ _ _ mulZActionReal isGeometricAction_Z_real := by
  intro H _
  refine ⟨⊤, fun x y => by
    apply Subtype.ext; apply Subtype.ext
    exact mul_comm x.1.1 y.1.1, inferInstance⟩

noncomputable def rToE1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => x)

private theorem rToE1_apply (x : ℝ) (i : Fin 1) : rToE1 x i = x := by
  simp [rToE1]

private theorem norm_rToE1 (x : ℝ) : ‖rToE1 x‖ = |x| := by
  have hsq : ‖rToE1 x‖ ^ 2 = |x| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    simp [rToE1_apply]
  nlinarith [norm_nonneg (rToE1 x), abs_nonneg x]

section ZRealInstance
local instance : MulAction (Multiplicative ℤ) ℝ := mulZActionReal

noncomputable def minimalSplittingData_Z_real :
    MinimalSplittingData (Multiplicative ℤ) ℝ where
  m := 1
  k := 0
  X_i i := Fin.elim0 i
  instMetric i := Fin.elim0 i
  instProper i := Fin.elim0 i
  o_i i := Fin.elim0 i
  cat0_i i := Fin.elim0 i
  unbounded_i i := Fin.elim0 i
  irreducible_i i := Fin.elim0 i
  nonEuclidean_i i := Fin.elim0 i
  Γ₀ := ⊤
  Γ₀_finIdx := inferInstance
  act_E :=
    { smul := fun g v => rToE1 (v 0 + toRealZ g.1)
      one_smul := fun v => by
        ext i; fin_cases i
        change v 0 + toRealZ (1 : Multiplicative ℤ) = v 0
        simp [toRealZ]
      mul_smul := fun g h v => by
        ext i; fin_cases i
        change v 0 + toRealZ (g.1 * h.1) = (v 0 + toRealZ h.1) + toRealZ g.1
        simp [toRealZ, toAdd_mul]; ring }
  act_E_isom g := Isometry.of_dist_eq fun u v => by
    have hsub : rToE1 (u 0 + toRealZ g.1) - rToE1 (v 0 + toRealZ g.1) = u - v := by
      ext i; fin_cases i
      simp [rToE1_apply]
    change dist (rToE1 (u 0 + toRealZ g.1)) (rToE1 (v 0 + toRealZ g.1)) = dist u v
    rw [dist_eq_norm, dist_eq_norm, hsub]
  act_i i := Fin.elim0 i
  act_i_isom i := Fin.elim0 i
  cocompact_i i := Fin.elim0 i
  embed u _ := u 0
  embed_closedConvex := by
    have hrange :
        Set.range (fun p : EuclideanSpace ℝ (Fin 1) × (∀ i : Fin 0, Fin.elim0 i) => p.1 0) =
          Set.univ := by
      ext x; simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨(rToE1 x, fun i => Fin.elim0 i), rToE1_apply x 0⟩
    rw [hrange]
    exact ⟨isClosed_univ, fun _ _ _ _ _ _ _ _ => trivial⟩
  embed_Γ_inv g p := ⟨(rToE1 (p.1 0 + toRealZ g), fun i => Fin.elim0 i),
    by simp only [rToE1_apply]; rfl⟩
  embed_minimal C hCne hCconv _ hCinv := by
    have hrange :
        Set.range (fun p : EuclideanSpace ℝ (Fin 1) × (∀ i : Fin 0, Fin.elim0 i) => p.1 0) =
          Set.univ := by
      ext x; simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨(rToE1 x, fun i => Fin.elim0 i), rToE1_apply x 0⟩
    rw [hrange]
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨c₀, hc₀⟩ := hCne
    let k : ℤ := ⌊x - c₀⌋
    have h1 : c₀ + (k : ℝ) ∈ C := hCinv (Multiplicative.ofAdd k) c₀ hc₀
    have h2 : c₀ + ((k + 1 : ℤ) : ℝ) ∈ C := hCinv (Multiplicative.ofAdd (k + 1)) c₀ hc₀
    let a : ℝ := c₀ + (k : ℝ)
    let b : ℝ := c₀ + ((k + 1 : ℤ) : ℝ)
    have hab : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have ha_le : a ≤ x := by
      dsimp [a, k]; linarith [Int.floor_le (x - c₀)]
    have hx_le : x ≤ b := by
      dsimp [b, k]; push_cast; linarith [Int.lt_floor_add_one (x - c₀)]
    let t : ℝ := x - a
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hseg : IsGeodesicSegment a b (fun s => (1 - s) * a + s * b) := by
      refine ⟨by ring, by ring, fun s _ u _ => ?_⟩
      rw [Real.dist_eq, Real.dist_eq]
      have h : ((1 - s) * a + s * b) - ((1 - u) * a + u * b) = (s - u) * (b - a) := by ring
      rw [h, abs_mul, abs_sub_comm b a]
    have hx_eq : (1 - t) * a + t * b = x := by dsimp [t]; nlinarith [hab]
    rw [← hx_eq]
    exact hCconv.2 a h1 b h2 (fun s => (1 - s) * a + s * b) hseg t ht
  embed_dist_sq u v _ _ := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  embed_equivar g u _ := by
    change u 0 + toRealZ g.1 = rToE1 (u 0 + toRealZ g.1) 0
    rw [rToE1_apply]

theorem higherRankPart2Inputs_Z_real :
    HigherRankPart2Inputs (Multiplicative ℤ) ℝ
      isGeometricAction_Z_real minimalSplittingData_Z_real where
  hAB := adamsBallmannCaprace_Z_real
  kesten_pos_drift H₀ _ _ _ hnonam := by
    exfalso
    exact hnonam (isAmenableGroup_of_comm fun x y => by
      apply Subtype.ext; apply Subtype.ext; exact mul_comm x.1.1 y.1.1)
  wta26_rank_rigidity i := Fin.elim0 i

end ZRealInstance

/-! ### 3. Concrete Symmetric Generating `CountableProb` with Finite First Moment -/

noncomputable def countableProb_Z_symm : CountableProb (Multiplicative ℤ) where
  weight g := if g = Multiplicative.ofAdd (1 : ℤ) ∨ g = (Multiplicative.ofAdd (1 : ℤ))⁻¹ then 1 / 2 else 0
  nonneg g := by split_ifs <;> norm_num
  summable := by
    refine summable_of_ne_finset_zero (s := {Multiplicative.ofAdd (1 : ℤ), (Multiplicative.ofAdd (1 : ℤ))⁻¹}) ?_
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    simp [hg.1, hg.2]
  tsum_eq_one := by
    rw [tsum_eq_sum (s := {Multiplicative.ofAdd (1 : ℤ), (Multiplicative.ofAdd (1 : ℤ))⁻¹})]
    · have hne : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ (Multiplicative.ofAdd (1 : ℤ))⁻¹ := by
        intro h
        have := congrArg Multiplicative.toAdd h
        simp at this
      rw [Finset.sum_pair hne]
      norm_num
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      simp [hg.1, hg.2]

theorem countableProb_Z_symm_props :
    countableProb_Z_symm.IsSymmetric ∧
    countableProb_Z_symm.IsGenerating ∧
    @CountableProb.HasFiniteFirstMoment (Multiplicative ℤ) ℝ _ _ mulZActionReal
      countableProb_Z_symm 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    dsimp [countableProb_Z_symm]
    by_cases h1 : g = Multiplicative.ofAdd (1 : ℤ)
    · subst h1; simp
    · by_cases h2 : g = (Multiplicative.ofAdd (1 : ℤ))⁻¹
      · subst h2; simp
      · have hi1 : g⁻¹ ≠ Multiplicative.ofAdd (1 : ℤ) := fun h => h2 (by rw [← inv_inv g, h])
        have hi2 : g⁻¹ ≠ (Multiplicative.ofAdd (1 : ℤ))⁻¹ := fun h => h1 (inv_injective h)
        simp [h1, h2, hi1, hi2]
  · rw [CountableProb.IsGenerating, eq_top_iff]
    intro g _
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ countableProb_Z_symm.supp := by
      simp [CountableProb.supp, countableProb_Z_symm]
    have hg : g = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g) := by
      apply Multiplicative.toAdd.injective
      simp [toAdd_zpow]
    rw [hg]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure h1) _
  · refine summable_of_ne_finset_zero (s := {Multiplicative.ofAdd (1 : ℤ), (Multiplicative.ofAdd (1 : ℤ))⁻¹}) ?_
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    simp [countableProb_Z_symm, hg.1, hg.2]

/-! ### 4. Concrete Thick Spherical Building Witness `(Fin 3, d_π)` (`d = 1`) -/

private theorem sphereVec1_eq_pm (u : SphereVec 1) : u.1 0 = 1 ∨ u.1 0 = -1 := by
  have h : (u.1 0) ^ 2 = 1 := by
    have hnorm := u.2
    have hsq : ‖u.1‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  exact sq_eq_one_iff.mp h

private theorem sphereVec1_ext {u v : SphereVec 1} (h : u.1 0 = v.1 0) : u = v := by
  apply Subtype.ext; ext i; fin_cases i; exact h

private theorem sphereVec1_eq_or_neg (u v : SphereVec 1) : u = v ∨ u.1 = -v.1 := by
  rcases sphereVec1_eq_pm u with hu | hu <;> rcases sphereVec1_eq_pm v with hv | hv
  · exact Or.inl (sphereVec1_ext (hu.trans hv.symm))
  · exact Or.inr (by ext i; fin_cases i; simp [hu, hv])
  · exact Or.inr (by ext i; fin_cases i; simp [hu, hv])
  · exact Or.inl (sphereVec1_ext (hu.trans hv.symm))

private theorem orth1_eq_id_or_neg
    (w : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    w = LinearIsometryEquiv.refl ℝ _ ∨ w = LinearIsometryEquiv.neg ℝ := by
  have he : ‖w (rToE1 1)‖ = 1 := by rw [w.norm_map, norm_rToE1, abs_one]
  have hgen : ∀ v : EuclideanSpace ℝ (Fin 1), v = (v 0) • rToE1 1 := fun v => by
    ext i; fin_cases i; simp [rToE1_apply]
  rcases sphereVec1_eq_pm ⟨w (rToE1 1), he⟩ with h1 | h1
  · left; ext v i; fin_cases i
    change (w v) 0 = v 0
    conv_lhs => rw [hgen v]
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, h1, mul_one]
  · right; ext v i; fin_cases i
    change (w v) 0 = -(v 0)
    conv_lhs => rw [hgen v]
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, h1, mul_neg_one]

theorem isThickSphericalBuilding_fin3 :
    IsThickSphericalBuilding (Fin 3) (fun x y => if x = y then 0 else Real.pi) := by
  let dZ : Fin 3 → Fin 3 → ℝ := fun x y => if x = y then 0 else Real.pi
  let W : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) := ⊤
  let A : Set (SphereVec 1 → Fin 3) := {ι | Function.Injective ι}
  refine ⟨1, W, A, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hsub : (Set.univ : Set (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))) ⊆
          {LinearIsometryEquiv.refl ℝ _, LinearIsometryEquiv.neg ℝ} := fun w _ => by
        rcases orth1_eq_id_or_neg w with rfl | rfl <;> simp
      have hfin : (Set.univ : Set (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))).Finite :=
        (Set.finite_singleton _ |>.insert _).subset hsub
      exact @Finite.of_injective _ _ (Set.finite_univ_iff.mp hfin) Subtype.val Subtype.val_injective
    · rw [eq_comm, eq_top_iff]
      intro w _
      rcases orth1_eq_id_or_neg w with rfl | rfl
      · exact Subgroup.one_mem _
      · refine Subgroup.subset_closure ⟨trivial, rToE1 1, ?_, fun v => ?_⟩
        · intro h
          have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) h
          simp [rToE1_apply] at this
        · ext i; fin_cases i
          change -(v 0) = (v - (2 * inner ℝ v (rToE1 1) / ‖rToE1 1‖ ^ 2) • rToE1 1) 0
          rw [norm_rToE1, abs_one, one_pow, div_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp [rToE1_apply]; ring
    · intro v hv
      have hneg := hv (LinearIsometryEquiv.neg ℝ) trivial
      ext i; fin_cases i
      have h0 : -(v 0) = v 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) hneg
      change v 0 = 0
      linarith
  · refine ⟨fun u => if u.1 0 = 1 then 0 else 1, fun u v huv => ?_⟩
    rcases sphereVec1_eq_pm u with hu | hu <;> rcases sphereVec1_eq_pm v with hv | hv
    · exact sphereVec1_ext (hu.trans hv.symm)
    · norm_num [hu, hv] at huv
    · norm_num [hu, hv] at huv
    · exact sphereVec1_ext (hu.trans hv.symm)
  · intro ι hι u v
    rcases sphereVec1_eq_or_neg u v with rfl | hneg
    · simp only [↓reduceIte, sphereDist]
      rw [real_inner_self_eq_norm_sq, u.2, one_pow, Real.arccos_one]
    · have hne : u ≠ v := by
        intro h; subst h
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hneg
        change u.1 0 = -(u.1 0) at h0
        rcases sphereVec1_eq_pm u with hu | hu <;> linarith
      have hine : ι u ≠ ι v := fun h => hne (hι h)
      simp only [hine, ↓reduceIte, sphereDist]
      rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, v.2, one_pow, Real.arccos_neg_one]
  · intro ι hι w _ u v huv
    have h1 := hι huv
    apply Subtype.ext
    exact w.injective (congrArg Subtype.val h1)
  · intro ι₁ hι₁ ι₂ hι₂
    refine ⟨?_, ?_⟩
    · intro u hu v _ huv t _ w ⟨c, hc, hw⟩
      rcases sphereVec1_eq_or_neg u v with rfl | hneg
      · have hw1 : w.1 = c • u.1 := by
          rw [hw]; ext i; fin_cases i; simp; ring
        have hc1 : c = 1 := by
          have := congrArg norm hw1
          rw [w.2, norm_smul, u.2, mul_one, Real.norm_of_nonneg hc.le] at this
          exact this.symm
        have hwu : w = u := Subtype.ext (by rw [hw1, hc1, one_smul])
        rw [hwu]; exact hu
      · exfalso; apply huv; rw [hneg, neg_add_cancel]
    · let epos : SphereVec 1 := ⟨rToE1 1, by rw [norm_rToE1, abs_one]⟩
      let eneg : SphereVec 1 := ⟨rToE1 (-1), by rw [norm_rToE1, abs_neg, abs_one]⟩
      have hcases : ∀ u : SphereVec 1, u = epos ∨ u = eneg := fun u => by
        rcases sphereVec1_eq_pm u with hu | hu
        · exact Or.inl (sphereVec1_ext hu)
        · exact Or.inr (sphereVec1_ext hu)
      have hneg_epos : applyOrth (LinearIsometryEquiv.neg ℝ) epos = eneg :=
        sphereVec1_ext (by change -(1 : ℝ) = -1; rfl)
      have hneg_eneg : applyOrth (LinearIsometryEquiv.neg ℝ) eneg = epos :=
        sphereVec1_ext (by change -(-1 : ℝ) = 1; norm_num)
      have hne_pm : epos ≠ eneg := fun h => by
        have h0 := congrArg (fun x : SphereVec 1 => x.1 0) h
        change (1 : ℝ) = -1 at h0; linarith
      by_cases h1 : ι₁ epos ∈ Set.range ι₂
      · rcases h1 with ⟨v, hv⟩
        rcases hcases v with rfl | rfl
        · refine ⟨LinearIsometryEquiv.refl ℝ _, trivial, fun u hu => ?_⟩
          rcases hcases u with rfl | rfl
          · exact hv
          · rcases hu with ⟨w, hw⟩
            rcases hcases w with rfl | rfl
            · exfalso; exact hne_pm (hι₁ (hv.symm.trans hw))
            · exact hw
        · refine ⟨LinearIsometryEquiv.neg ℝ, trivial, fun u hu => ?_⟩
          rcases hcases u with rfl | rfl
          · rw [hneg_epos]; exact hv
          · rcases hu with ⟨w, hw⟩
            rcases hcases w with rfl | rfl
            · rw [hneg_eneg]; exact hw
            · exfalso; exact hne_pm (hι₁ (hv.symm.trans hw))
      · by_cases h2 : ι₁ eneg ∈ Set.range ι₂
        · rcases h2 with ⟨v, hv⟩
          rcases hcases v with rfl | rfl
          · refine ⟨LinearIsometryEquiv.neg ℝ, trivial, fun u hu => ?_⟩
            rcases hcases u with rfl | rfl
            · exact absurd hu h1
            · rw [hneg_eneg]; exact hv
          · refine ⟨LinearIsometryEquiv.refl ℝ _, trivial, fun u hu => ?_⟩
            rcases hcases u with rfl | rfl
            · exact absurd hu h1
            · exact hv
        · refine ⟨LinearIsometryEquiv.refl ℝ _, trivial, fun u hu => ?_⟩
          rcases hcases u with rfl | rfl
          · exact absurd hu h1
          · exact absurd hu h2
  · intro x y
    let epos : SphereVec 1 := ⟨rToE1 1, by rw [norm_rToE1, abs_one]⟩
    let eneg : SphereVec 1 := ⟨rToE1 (-1), by rw [norm_rToE1, abs_neg, abs_one]⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨z, hz⟩ : ∃ z : Fin 3, z ≠ x := by
        fin_cases x
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      refine ⟨fun u => if u.1 0 = 1 then x else z, ?_, ?_, ?_⟩
      · intro u v huv
        rcases sphereVec1_eq_pm u with hu | hu <;> rcases sphereVec1_eq_pm v with hv | hv
        · exact sphereVec1_ext (hu.trans hv.symm)
        · norm_num [hu, hv] at huv; exact absurd huv.symm hz
        · norm_num [hu, hv] at huv; exact absurd huv hz
        · exact sphereVec1_ext (hu.trans hv.symm)
      · exact ⟨epos, by norm_num [epos, rToE1_apply]⟩
      · exact ⟨epos, by norm_num [epos, rToE1_apply]⟩
    · refine ⟨fun u => if u.1 0 = 1 then x else y, ?_, ?_, ?_⟩
      · intro u v huv
        rcases sphereVec1_eq_pm u with hu | hu <;> rcases sphereVec1_eq_pm v with hv | hv
        · exact sphereVec1_ext (hu.trans hv.symm)
        · norm_num [hu, hv] at huv; exact absurd huv hxy
        · norm_num [hu, hv] at huv; exact absurd huv.symm hxy
        · exact sphereVec1_ext (hu.trans hv.symm)
      · exact ⟨epos, by norm_num [epos, rToE1_apply]⟩
      · exact ⟨eneg, by norm_num [eneg, rToE1_apply]⟩
  · intro ι _ v₀ _ α hα
    dsimp only
    intro _
    have hPempty : modelChamber W v₀ ∩ {u : SphereVec 1 | inner ℝ u.1 α = 0} = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hu⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hu
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_trivial] at hu
      have hα0 : α 0 ≠ 0 := fun h => hα.1 (by ext i; fin_cases i; exact h)
      rcases sphereVec1_eq_pm u with h1 | h1 <;>
        rcases mul_eq_zero.mp hu with ha | hb <;> first | exact hα0 ha | linarith
    have hΔ_eq : modelChamber W v₀ = {v₀} := by
      ext u; simp only [modelChamber, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hu
        have hpos_wall : IsWallNormal W (rToE1 1) := by
          refine ⟨fun h => by have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h; simp [rToE1_apply] at this,
            LinearIsometryEquiv.neg ℝ, trivial, fun v => by
              ext i; fin_cases i
              change -(v 0) = (v - (2 * inner ℝ v (rToE1 1) / ‖rToE1 1‖ ^ 2) • rToE1 1) 0
              rw [norm_rToE1, abs_one, one_pow, div_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              simp [rToE1_apply]; ring⟩
        have hneg_wall : IsWallNormal W (rToE1 (-1)) := by
          refine ⟨fun h => by have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h; simp [rToE1_apply] at this,
            LinearIsometryEquiv.neg ℝ, trivial, fun v => by
              ext i; fin_cases i
              change -(v 0) = (v - (2 * inner ℝ v (rToE1 (-1)) / ‖rToE1 (-1)‖ ^ 2) • rToE1 (-1)) 0
              rw [norm_rToE1, abs_neg, abs_one, one_pow, div_one,
                EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              simp [rToE1_apply]; ring⟩
        rcases sphereVec1_eq_pm v₀ with hv | hv <;> rcases sphereVec1_eq_pm u with hu1 | hu1
        · exact sphereVec1_ext (hu1.trans hv.symm)
        · have h := hu _ hpos_wall (by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp [rToE1_apply, hv])
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
          simp [rToE1_apply, hu1] at h
          linarith
        · have h := hu _ hneg_wall (by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp [rToE1_apply, hv])
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
          simp [rToE1_apply, hu1] at h
          linarith
        · exact sphereVec1_ext (hu1.trans hv.symm)
      · rintro rfl; intro β _ hβ; exact hβ
    let ι₁ : SphereVec 1 → Fin 3 := fun u => if u = v₀ then 0 else 1
    let ι₂ : SphereVec 1 → Fin 3 := fun u => if u = v₀ then 1 else 2
    let ι₃ : SphereVec 1 → Fin 3 := fun u => if u = v₀ then 2 else 0
    have hinj : ∀ (a b : Fin 3), a ≠ b → Function.Injective (fun u : SphereVec 1 => if u = v₀ then a else b) := by
      intro a b hab u v huv
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀
      · rw [hu, hv]
      · simp [hu, hv] at huv; exact absurd huv hab
      · simp [hu, hv] at huv; exact absurd huv.symm hab
      · rcases sphereVec1_eq_or_neg u v₀ with rfl | h1
        · exact absurd rfl hu
        · rcases sphereVec1_eq_or_neg v v₀ with rfl | h2
          · exact absurd rfl hv
          · exact Subtype.ext (h1.trans h2.symm)
    refine ⟨ι₁, hinj 0 1 (by decide), ι₂, hinj 1 2 (by decide), ι₃, hinj 2 0 (by decide),
      by simp [hPempty], by simp [hPempty], by simp [hPempty], ?_, ?_, ?_⟩
    · simp only [hΔ_eq, Set.image_singleton, ι₁, ι₂, ↓reduceIte]; intro h
      have := Set.singleton_eq_singleton_iff.mp h; exact absurd this (by decide)
    · simp only [hΔ_eq, Set.image_singleton, ι₁, ι₃, ↓reduceIte]; intro h
      have := Set.singleton_eq_singleton_iff.mp h; exact absurd this (by decide)
    · simp only [hΔ_eq, Set.image_singleton, ι₂, ι₃, ↓reduceIte]; intro h
      have := Set.singleton_eq_singleton_iff.mp h; exact absurd this (by decide)
  · intro x y z
    dsimp only [dZ]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
      simp_all

/-! ### 5. Stage 2 Non-Vacuity Witnesses (`HasFlatRankLE ℝ 2` and `IsFlatHalfPlane`) -/

/-- `ℝ` also has flat rank at most `2`, witnessing that the geometric and flat-rank hypotheses
of `Paper.Theorem_2_1_Stmt` are simultaneously satisfiable on `Multiplicative ℤ ↷ ℝ`. -/
theorem hasFlatRankLE_real_two : HasFlatRankLE ℝ 2 := fun d f hf =>
  le_trans (hasFlatRankLE_real d f hf) (by norm_num)

/-- The canonical inclusion `HalfPlane → EuclideanSpace ℝ (Fin 2)` is an isometric embedding
(`IsFlatHalfPlane`). -/
theorem isFlatHalfPlane_subtype_val :
    IsFlatHalfPlane (Subtype.val : HalfPlane → EuclideanSpace ℝ (Fin 2)) :=
  Isometry.of_dist_eq fun _ _ => rfl

end SubgroupsCAT0Tits.NonVacuity
