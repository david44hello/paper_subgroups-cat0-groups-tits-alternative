-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Paper.Statements
public import SubgroupsCAT0Tits.Proofs.HigherRankHelpers
public import SubgroupsCAT0Tits.Proofs.StabilizeReturn
public import SubgroupsCAT0Tits.Proofs.Equators
public import SubgroupsCAT0Tits.Proofs.MissingDist

import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3.1 / Theorem 1.2: Higher-Rank Subgroups of CAT(0) Groups

Proves the higher-rank and rank-one-factor Tits alternative (Theorem 3.1 / Theorem 1.2) of the paper:
- `theorem_3_1_part1 : Paper.Theorem_3_1_Part1_Stmt` (Theorem 3.1(1), `thm:higher_rank` part 1,
  using ONLY published classical inputs `HigherRankPart1Inputs`)
- `theorem_3_1_part2 : Paper.Theorem_3_1_Part2_Stmt` (Theorem 1.2 / Theorem 3.1(2),
  `thm:intro_higher` / `thm:higher_rank` part 2)
-/

@[expose] public section

namespace SubgroupsCAT0Tits

open Filter Topology MeasureTheory ProbabilityTheory
open SubgroupsCAT0Tits.Boundary SubgroupsCAT0Tits.Building
open SubgroupsCAT0Tits.WeylBuilding SubgroupsCAT0Tits.WalkBasics

/-! ### Section 1: Small Glue Helpers -/

section GlueHelpers

private lemma not_eq_Icc_of_finite {a b : ℝ} (hab : a < b) {R : Set ℝ} (hR : R.Finite) :
    R ≠ Set.Icc a b := by
  intro heq
  rw [heq] at hR
  exact (Set.Icc_infinite hab) hR

/-- Transport a `FullWeylData` along a distance-preserving bijection `e : Z₁ ≃ Z₂`. -/
private def fullWeylData_transport {Z₁ Z₂ : Type*} {dZ₁ : Z₁ → Z₁ → ℝ} {dZ₂ : Z₂ → Z₂ → ℝ}
    {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z₁)}
    (F : FullWeylData dZ₁ W A) (e : Z₁ ≃ Z₂) (he : ∀ x y : Z₁, dZ₂ (e x) (e y) = dZ₁ x y) :
    FullWeylData dZ₂ W ((fun ι => e ∘ ι) '' A) := by
  let A₂ : Set (SphereVec d → Z₂) := (fun ι => e ∘ ι) '' A
  let Δ := modelChamber W F.v₀
  have hA₂ : IsKleinerLeebThickAtlas dZ₂ W A₂ := isKleinerLeebThickAtlas_transport F.hA e he
  have hCh_back : ∀ C : BuildingChambers A₂ Δ, e.symm '' C.1 ∈ BuildingChambers A Δ := by
    rintro ⟨C, ι₂, ⟨ι₁, hι₁, rfl⟩, rfl⟩
    refine ⟨ι₁, hι₁, ?_⟩
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e (ι₁ u), ⟨u, hu, rfl⟩, by simp⟩
  have hCh_fwd : ∀ C : BuildingChambers A Δ, e '' C.1 ∈ BuildingChambers A₂ Δ := by
    rintro ⟨C, ι₁, hι₁, rfl⟩
    refine ⟨e ∘ ι₁, ⟨ι₁, hι₁, rfl⟩, ?_⟩
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨ι₁ u, ⟨u, hu, rfl⟩, rfl⟩
  let back : BuildingChambers A₂ Δ → BuildingChambers A Δ := fun C => ⟨e.symm '' C.1, hCh_back C⟩
  let fwd : BuildingChambers A Δ → BuildingChambers A₂ Δ := fun C => ⟨e '' C.1, hCh_fwd C⟩
  have hback_inj : Function.Injective back := by
    intro C D hCD
    apply Subtype.ext
    have h1 : e.symm '' C.1 = e.symm '' D.1 := congrArg Subtype.val hCD
    ext x
    have := Set.ext_iff.mp h1 (e.symm x)
    simpa using this
  have hback_fwd : ∀ C, back (fwd C) = C := fun C => by
    apply Subtype.ext; ext x; simp [back, fwd]
  have hfwd_back : ∀ C, fwd (back C) = C := fun C => by
    apply Subtype.ext; ext x; simp [back, fwd]
  let hδ₂ : BuildingChambers A₂ Δ → BuildingChambers A₂ Δ → W := fun C D => F.δ (back C) (back D)
  refine
    { hA := hA₂
      v₀ := F.v₀
      hv₀ := F.hv₀
      t := F.t
      op := F.op
      M := F.M
      cs := F.cs
      n := F.n
      u := F.u
      θ := fun x => F.θ (e.symm x)
      δ := hδ₂
      ht_reg := F.ht_reg
      hΔ_acute := F.hΔ_acute
      hop_inv := F.hop_inv
      hop_iso := F.hop_iso
      ht_max := F.ht_max
      hAut_fin := F.hAut_fin
      hθ_lip := fun x y => by
        have h := F.hθ_lip (e.symm x) (e.symm y)
        have hd : dZ₂ x y = dZ₁ (e.symm x) (e.symm y) := by
          simpa using he (e.symm x) (e.symm y)
        rwa [hd]
      hθ_orb := by
        rintro _ ⟨ι₁, hι₁, rfl⟩ x
        simpa using F.hθ_orb ι₁ hι₁ x
      hθ_chart := by
        rintro _ ⟨ι₁, hι₁, rfl⟩ x
        simpa using F.hθ_chart ι₁ hι₁ x
      hθ_anti := by
        rintro _ ⟨ι₁, hι₁, rfl⟩ x
        simpa using F.hθ_anti ι₁ hι₁ x
      hCh_uniq := by
        intro C D ⟨x, ⟨hxC, hxD⟩, hθx⟩
        apply hback_inj
        exact F.hCh_uniq (back C) (back D) ⟨e.symm x, ⟨⟨x, hxC, rfl⟩, ⟨x, hxD, rfl⟩⟩, hθx⟩
      hWD1 := fun C D => by
        dsimp [hδ₂]
        rw [F.hWD1]
        exact ⟨fun h => hback_inj h, fun h => by rw [h]⟩
      hWD2a := fun C D E i h => F.hWD2a (back C) (back D) (back E) i h
      hWD2b := fun C D E i h1 h2 => F.hWD2b (back C) (back D) (back E) i h1 h2
      hWD3 := fun C D i => by
        obtain ⟨E₁, h1, h2⟩ := F.hWD3 (back C) (back D) i
        exact ⟨fwd E₁, by simpa [hδ₂, hback_fwd] using h1, by simpa [hδ₂, hback_fwd] using h2⟩
      hthick := fun C i => by
        obtain ⟨D₁, D₂, h1, h2, h3, h4, h5⟩ := F.hthick (back C) i
        refine ⟨fwd D₁, fwd D₂, fun h => h1 (by rw [← hback_fwd D₁, h]),
          fun h => h2 (by rw [← hback_fwd D₂, h]),
          fun h => h3 (by rw [← hback_fwd D₁, ← hback_fwd D₂, h]),
          by simpa [hδ₂, hback_fwd] using h4, by simpa [hδ₂, hback_fwd] using h5⟩
      hpanel := fun i => by
        rcases F.hpanel i with ⟨hd1, hall⟩ | ⟨p, hp⟩
        · exact Or.inl ⟨hd1, fun C D => hall (back C) (back D)⟩
        · refine Or.inr ⟨p, fun C D => ?_⟩
          have h := hp (back C) (back D)
          dsimp [hδ₂]
          rw [h]
          constructor
          · intro hx x hxC hθx
            have hm := hx (e.symm x) ⟨x, hxC, rfl⟩ hθx
            rcases hm with ⟨y, hyD, hyx⟩
            have : y = x := e.symm.injective hyx
            rwa [← this]
          · intro hx y ⟨x, hxC, hxy⟩ hθx
            subst hxy
            exact ⟨x, hx x hxC hθx, rfl⟩
      hface := fun J hJ => by
        obtain ⟨p, hp⟩ := F.hface J hJ
        refine ⟨p, fun C D hCD x hxC hθx => ?_⟩
        have hm := hp (back C) (back D) hCD (e.symm x) ⟨x, hxC, rfl⟩ hθx
        rcases hm with ⟨y, hyD, hyx⟩
        have : y = x := e.symm.injective hyx
        rwa [← this]
      hopp := fun w₀ hw₀ C D => by
        dsimp [hδ₂]
        rw [F.hopp w₀ hw₀ (back C) (back D)]
        constructor
        · intro h x hxC hθx y hyD hθy
          have hd : dZ₂ x y = dZ₁ (e.symm x) (e.symm y) := by
            simpa using he (e.symm x) (e.symm y)
          rw [hd]
          exact h (e.symm x) ⟨x, hxC, rfl⟩ hθx (e.symm y) ⟨y, hyD, rfl⟩ hθy
        · intro h x ⟨x', hx', hx'eq⟩ hθx y ⟨y', hy', hy'eq⟩ hθy
          subst hx'eq; subst hy'eq
          have hd : dZ₁ (e.symm x') (e.symm y') = dZ₂ x' y' := by
            simpa using (he (e.symm x') (e.symm y')).symm
          rw [hd]
          exact h x' hx' hθx y' hy' hθy
      hant := by
        rintro ξ _ ⟨ι₁, hι₁, rfl⟩
        have h := F.hant (e.symm ξ) ι₁ hι₁
        have hEq : {x : SphereVec d | dZ₂ ξ (e (ι₁ x)) = Real.pi} =
            {x : SphereVec d | dZ₁ (e.symm ξ) (ι₁ x) = Real.pi} := by
          ext x
          have hd : dZ₂ ξ (e (ι₁ x)) = dZ₁ (e.symm ξ) (ι₁ x) := by
            simpa using he (e.symm ξ) (ι₁ x)
          simp [hd]
        refine ⟨by simpa [hEq] using h.1, fun x => ?_⟩
        have hd : dZ₂ ξ (e (ι₁ x)) = dZ₁ (e.symm ξ) (ι₁ x) := by
          simpa using he (e.symm ξ) (ι₁ x)
        dsimp only [Function.comp_apply]
        rw [hd, h.2 x]
        congr 1
        let eAnt : {y : SphereVec d | dZ₁ (e.symm ξ) (ι₁ y) = Real.pi} ≃
            {y : SphereVec d | dZ₂ ξ ((e ∘ ι₁) y) = Real.pi} :=
          Equiv.subtypeEquivRight fun y => by
            have hdy : dZ₂ ξ (e (ι₁ y)) = dZ₁ (e.symm ξ) (ι₁ y) := by
              simpa using he (e.symm ξ) (ι₁ y)
            simp [hdy]
        exact eAnt.iInf_congr (fun _ => rfl)
      hrigid := fun φ hφ => by
        let φ₁ : Z₁ ≃ Z₁ := (e.trans φ).trans e.symm
        have hφ₁ : ∀ x y : Z₁, dZ₁ (φ₁ x) (φ₁ y) = dZ₁ x y := fun x y => by
          dsimp [φ₁]
          have h1 : dZ₁ (e.symm (φ (e x))) (e.symm (φ (e y))) = dZ₂ (φ (e x)) (φ (e y)) := by
            simpa using (he (e.symm (φ (e x))) (e.symm (φ (e y)))).symm
          rw [h1, hφ, he]
        obtain ⟨hCh₁, φ_Δ, hφ_Δ_iso, hφ_Δ_θ, hφ_Δ_δ⟩ := F.hrigid φ₁ hφ₁
        have hφ_img : ∀ C : BuildingChambers A₂ Δ, e.symm '' (φ '' C.1) = φ₁ '' (back C).1 := fun C => by
          ext x
          simp only [Set.mem_image, back, φ₁, Equiv.trans_apply]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨e.symm z, ⟨z, hz, rfl⟩, by simp⟩
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            exact ⟨φ z, ⟨z, hz, rfl⟩, by simp⟩
        have hCh₂ : ∀ C : BuildingChambers A₂ Δ, φ '' C.1 ∈ BuildingChambers A₂ Δ := fun C => by
          have h1 : φ₁ '' (back C).1 ∈ BuildingChambers A Δ := hCh₁ (back C)
          have h2 : e '' (φ₁ '' (back C).1) ∈ BuildingChambers A₂ Δ := hCh_fwd ⟨_, h1⟩
          have h3 : e '' (φ₁ '' (back C).1) = φ '' C.1 := by
            rw [← hφ_img C]; ext z; simp
          rwa [h3] at h2
        refine ⟨hCh₂, φ_Δ, hφ_Δ_iso, fun x => ?_, fun hrefl C D hC hD => ?_⟩
        · have h := hφ_Δ_θ (e.symm x)
          simpa [φ₁] using h
        · dsimp [hδ₂]
          have h1 := hφ_Δ_δ hrefl (back C) (back D) (hCh₁ (back C)) (hCh₁ (back D))
          have hc_eq : back ⟨φ '' C.1, hC⟩ = ⟨φ₁ '' (back C).1, hCh₁ (back C)⟩ :=
            Subtype.ext (hφ_img C)
          have hd_eq : back ⟨φ '' D.1, hD⟩ = ⟨φ₁ '' (back D).1, hCh₁ (back D)⟩ :=
            Subtype.ext (hφ_img D)
          rw [hc_eq, hd_eq]
          exact h1
      hn_li := F.hn_li
      hn_wall := F.hn_wall
      hsimple_refl := F.hsimple_refl
      hΔ_iff := F.hΔ_iff
      hu_orth := F.hu_orth
      hu_pos := F.hu_pos
      hStab := F.hStab
      hres_proj := fun a η η' hd2 hpi ⟨_, ⟨ι₁, hι₁, rfl⟩, hη, hη'⟩ => by
        have hpi₁ : dZ₁ (e.symm η) (e.symm η') = Real.pi := by
          have h0 : dZ₂ η η' = dZ₁ (e.symm η) (e.symm η') := by
            simpa using he (e.symm η) (e.symm η')
          exact h0.symm.trans hpi
        have hex₁ : ∃ ι₀ ∈ A, ι₀ (F.u a) = e.symm η ∧
            ι₀ ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = e.symm η' :=
          ⟨ι₁, hι₁, by rw [← hη]; simp, by rw [← hη']; simp⟩
        obtain ⟨h1, h2⟩ := F.hres_proj a (e.symm η) (e.symm η') hd2 hpi₁ hex₁
        refine ⟨fun C D hC => ?_, fun w₀ wJ hw₀ hwJ hwJ_max D₁ hD₁ => ?_⟩
        · have hmem : ∀ E : BuildingChambers A₂ Δ, η ∈ E.1 ↔ e.symm η ∈ (back E).1 := fun E => by
            simp [back]
          rw [hmem C] at hC
          rw [hmem D]
          exact h1 (back C) (back D) hC
        · have hD₁' : e.symm η ∈ (back D₁).1 := ⟨η, hD₁, rfl⟩
          obtain ⟨D₁', hD₁'_mem, hlen, hadd⟩ := h2 w₀ wJ hw₀ hwJ hwJ_max (back D₁) hD₁'
          refine ⟨fwd D₁', ⟨e.symm η', hD₁'_mem, by simp⟩,
            by simpa [hδ₂, hback_fwd] using hlen, fun D₂ hD₂ => ?_⟩
          simpa [hδ₂, hback_fwd] using hadd (back D₂) ⟨η, hD₂, rfl⟩
      hopp_apt := fun w₀ hw₀ D₁' D₂ hδ => by
        obtain ⟨ι₁, hι₁, h1, h2, h3⟩ := F.hopp_apt w₀ hw₀ (back D₁') (back D₂) hδ
        refine ⟨e ∘ ι₁, ⟨ι₁, hι₁, rfl⟩, ?_, ?_, fun C hC => ?_⟩
        · intro z hz
          obtain ⟨u, hu⟩ := h1 ⟨z, hz, rfl⟩
          exact ⟨u, by simpa using congrArg e hu⟩
        · intro z hz
          obtain ⟨u, hu⟩ := h2 ⟨z, hz, rfl⟩
          exact ⟨u, by simpa using congrArg e hu⟩
        · intro z hz
          obtain ⟨u, hu⟩ := h3 (back C) hC ⟨z, hz, rfl⟩
          exact ⟨u, by simpa using congrArg e hu⟩ }

/-- Version of `positive_orthant_eq_of_cat1_unique` where `σ₂` only needs to be isometric on the
nonnegative orthant `{x : SphereVec r | ∀ a, 0 ≤ x.1 a}`. -/
private theorem positive_orthant_eq_of_cat1_unique_nonneg {Z : Type*} {dZ : Z → Z → ℝ}
    (h_uniq : ∀ (a b q₁ q₂ : Z) (r : ℝ),
      dZ a b < Real.pi → 0 ≤ r → r ≤ dZ a b →
      dZ a q₁ = r → dZ q₁ b = dZ a b - r →
      dZ a q₂ = r → dZ q₂ b = dZ a b - r → q₁ = q₂)
    {r : ℕ} (σ₁ σ₂ : SphereVec r → Z)
    (hσ₁ : ∀ x y, (∀ a, 0 ≤ x.1 a) → (∀ a, 0 ≤ y.1 a) → dZ (σ₁ x) (σ₁ y) = sphereDist x y)
    (hσ₂ : ∀ x y, (∀ a, 0 ≤ x.1 a) → (∀ a, 0 ≤ y.1 a) → dZ (σ₂ x) (σ₂ y) = sphereDist x y)
    (hbasis : ∀ a : Fin r,
      σ₁ ⟨EuclideanSpace.single a 1, by simp⟩ = σ₂ ⟨EuclideanSpace.single a 1, by simp⟩) :
    ∀ x : SphereVec r, (∀ a : Fin r, 0 ≤ x.1 a) → σ₁ x = σ₂ x := by
  suffices h : ∀ (k : ℕ), k ≤ r →
      ∀ x : SphereVec r, (∀ a : Fin r, 0 ≤ x.1 a) →
        (∀ a : Fin r, k ≤ a.1 → x.1 a = 0) → σ₁ x = σ₂ x by
    intro x hx
    exact h r le_rfl x hx (fun a ha => absurd a.2 (not_lt.mpr ha))
  intro k
  induction k with
  | zero =>
    intro _ x _ hx0
    exfalso
    have hx_zero : x.1 = 0 := by ext a; exact hx0 a (Nat.zero_le _)
    have h1 := x.2
    rw [hx_zero, norm_zero] at h1
    norm_num at h1
  | succ k ih =>
    intro hk x hx_nn hx_supp
    let idx_k : Fin r := ⟨k, hk⟩
    by_cases hxk0 : x.1 idx_k = 0
    · refine ih (Nat.le_of_succ_le hk) x hx_nn fun a ha => ?_
      rcases eq_or_lt_of_le ha with heq | hlt
      · have : a = idx_k := Fin.ext heq.symm
        rwa [this]
      · exact hx_supp a hlt
    · have hxk_pos : 0 < x.1 idx_k := lt_of_le_of_ne (hx_nn idx_k) (Ne.symm hxk0)
      let y_vec : EuclideanSpace ℝ (Fin r) := x.1 - x.1 idx_k • EuclideanSpace.single idx_k 1
      by_cases hy0 : y_vec = 0
      · have hx_eq : x.1 = x.1 idx_k • EuclideanSpace.single idx_k 1 := sub_eq_zero.mp hy0
        have hnorm : x.1 idx_k = 1 := by
          have h1 := x.2
          rw [hx_eq, norm_smul, Real.norm_of_nonneg hxk_pos.le] at h1
          simpa using h1
        have hx_std : x = ⟨EuclideanSpace.single idx_k 1, by simp⟩ := by
          apply Subtype.ext; rw [hx_eq, hnorm, one_smul]
        rw [hx_std]
        exact hbasis idx_k
      · have hy_pos : 0 < ‖y_vec‖ := norm_pos_iff.mpr hy0
        let y : SphereVec r := ⟨‖y_vec‖⁻¹ • y_vec, by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
            inv_mul_cancel₀ hy_pos.ne']⟩
        have hy_nn : ∀ a : Fin r, 0 ≤ y.1 a := by
          intro a
          dsimp [y, y_vec]
          by_cases ha : a = idx_k
          · subst ha; simp
          · simp [ha]
            exact mul_nonneg (inv_nonneg.mpr hy_pos.le) (hx_nn a)
        have hy_supp : ∀ a : Fin r, k ≤ a.1 → y.1 a = 0 := by
          intro a ha
          dsimp [y, y_vec]
          rcases eq_or_lt_of_le ha with heq | hlt
          · have : a = idx_k := Fin.ext heq.symm
            subst this; simp
          · have hne : a ≠ idx_k := fun h => by subst h; exact Nat.lt_irrefl _ hlt
            simp [hne, hx_supp a hlt]
        have hσ_y : σ₁ y = σ₂ y := ih (Nat.le_of_succ_le hk) y hy_nn hy_supp
        let ek : SphereVec r := ⟨EuclideanSpace.single idx_k 1, by simp⟩
        have hek_nn : ∀ a : Fin r, 0 ≤ ek.1 a := fun a => by
          change 0 ≤ EuclideanSpace.single idx_k (1 : ℝ) a
          simp [EuclideanSpace.single]; split_ifs <;> norm_num
        have hσ_ek : σ₁ ek = σ₂ ek := hbasis idx_k
        have hy_ek_orth : inner ℝ y.1 ek.1 = 0 := by
          have hyk : y.1 idx_k = 0 := hy_supp idx_k le_rfl
          simp [ek, EuclideanSpace.inner_single_right, hyk]
        have hxy_inner : inner ℝ y.1 x.1 = ‖y_vec‖ := by
          have h1 : x.1 = y_vec + x.1 idx_k • ek.1 := by dsimp [y_vec, ek]; abel
          rw [h1, inner_add_right, inner_smul_right, hy_ek_orth, mul_zero, add_zero]
          dsimp [y]
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
            ← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul]
        have hxek_inner : inner ℝ x.1 ek.1 = x.1 idx_k := by
          simp [ek, EuclideanSpace.inner_single_right]
        have hsq_sum : ‖y_vec‖ ^ 2 + (x.1 idx_k) ^ 2 = 1 := by
          have h1 : x.1 = y_vec + x.1 idx_k • ek.1 := by dsimp [y_vec, ek]; abel
          have hy_vec_orth : inner ℝ y_vec ek.1 = 0 := by
            have := hy_ek_orth
            dsimp [y] at this
            rw [inner_smul_left, RCLike.conj_to_real] at this
            exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hy_pos.ne')
          have h2 : ‖x.1‖ ^ 2 = 1 := by rw [x.2, one_pow]
          rw [h1, norm_add_sq_real, inner_smul_right, hy_vec_orth, mul_zero, mul_zero, add_zero,
            norm_smul, Real.norm_of_nonneg hxk_pos.le, ek.2, mul_one] at h2
          exact h2
        let θ_ang : ℝ := sphereDist y x
        have hcos_θ : Real.cos θ_ang = ‖y_vec‖ := by
          rw [cos_sphereDist, hxy_inner]
        have hθ_nonneg : 0 ≤ θ_ang := sphereDist_nonneg y x
        have hθ_le_half : θ_ang ≤ Real.pi / 2 := by
          dsimp [θ_ang, sphereDist]
          rw [hxy_inner]
          exact Real.arccos_le_pi_div_two.mpr hy_pos.le
        have hsin_θ : Real.sin θ_ang = x.1 idx_k := by
          have hsin_nn : 0 ≤ Real.sin θ_ang :=
            Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg (by linarith [Real.pi_pos])
          have hsq : Real.sin θ_ang ^ 2 = (x.1 idx_k) ^ 2 := by
            have := Real.sin_sq_add_cos_sq θ_ang
            rw [hcos_θ] at this; linarith
          nlinarith
        have hx_ek_dist : sphereDist x ek = Real.pi / 2 - θ_ang := by
          dsimp [sphereDist]
          rw [hxek_inner, ← hsin_θ, ← Real.cos_pi_div_two_sub]
          exact Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
        have hy_ek_dist : sphereDist y ek = Real.pi / 2 := by
          dsimp [sphereDist]; rw [hy_ek_orth, Real.arccos_zero]
        refine h_uniq (σ₁ y) (σ₁ ek) (σ₁ x) (σ₂ x) θ_ang ?_ hθ_nonneg ?_ ?_ ?_ ?_ ?_
        · rw [hσ₁ y ek hy_nn hek_nn, hy_ek_dist]; linarith [Real.pi_pos]
        · rw [hσ₁ y ek hy_nn hek_nn, hy_ek_dist]; exact hθ_le_half
        · rw [hσ₁ y x hy_nn hx_nn]
        · rw [hσ₁ x ek hx_nn hek_nn, hσ₁ y ek hy_nn hek_nn, hy_ek_dist, hx_ek_dist]
        · rw [hσ_y, hσ₂ y x hy_nn hx_nn]
        · rw [hσ₁ y ek hy_nn hek_nn, hy_ek_dist, hσ_ek, hσ₂ x ek hx_nn hek_nn, hx_ek_dist]

/-- If every two distinct points of `GeodesicRay o` have Tits angle `π`, then the constancy
angle `θ_M` of any minimal closed invariant `M ⊆ hitSupport ν` equals `π`. -/
private lemma theta_eq_pi_of_discrete_tits {Y H : Type} [MetricSpace Y] [ProperSpace Y]
    [Group H] [Countable H] [MulAction H Y]
    {hcat : IsCAT0 Y} {hiso : ∀ h : H, Isometry (fun y : Y => h • y)}
    {o : Y} {μ : CountableProb H} {ℓ : ℝ}
    (rw : RandomWalkHittingData hcat hiso o μ ℓ)
    (hdisc : ∀ p q : GeodesicRay o, p ≠ q → titsAngle p q = Real.pi)
    {M : Set (GeodesicRay o)} (hM_ne : M.Nonempty) {θ_M : ℝ}
    (hconst :
      letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
      ∀ p ∈ M, ∀ᵐ ξ ∂rw.ν, titsAngle p ξ = θ_M) :
    θ_M = Real.pi := by
  let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
  have _ : IsProbabilityMeasure rw.ν := rw.prob
  obtain ⟨p, hpM⟩ := hM_ne
  have h1 : ∀ᵐ pair ∂(rw.ν.prod rw.ν), titsAngle p pair.1 = θ_M :=
    Measure.quasiMeasurePreserving_fst.ae (hconst p hpM)
  have h2 : ∀ᵐ pair ∂(rw.ν.prod rw.ν), titsAngle p pair.2 = θ_M :=
    Measure.quasiMeasurePreserving_snd.ae (hconst p hpM)
  obtain ⟨⟨ξ, ζ⟩, hpi, hξ, hζ⟩ := (rw.antipodal_ae.and (h1.and h2)).exists
  by_cases hxp : p = ξ
  · have hzp : p ≠ ζ := by
      intro hpeq
      rw [← hxp, ← hpeq, titsAngle_self] at hpi
      linarith [Real.pi_pos]
    rw [← hζ, hdisc p ζ hzp]
  · rw [← hξ, hdisc p ξ hxp]

/-- Cast `titsAngle_eq_pi_of_dim_one` to any `m : ℕ` with `m = 1`. -/
private lemma titsAngle_eq_pi_of_dim_eq_one {Y : Type*} [MetricSpace Y] {o : Y} {m : ℕ}
    (hm : m = 1)
    {W : Subgroup (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))}
    {A : Set (SphereVec m → GeodesicRay o)}
    (hA : IsKleinerLeebThickAtlas titsAngle W A) :
    ∀ x y : GeodesicRay o, x ≠ y → titsAngle x y = Real.pi := by
  subst hm
  exact titsAngle_eq_pi_of_dim_one hA

/-- Tits angle between two rays in `GeodesicRay o` that are asymptotic to product rays
`s ↦ P_emb (s • u_init) (r₀ (s * u_last))` in `ℝ^j × W` equals `sphereDist u v`. -/
private lemma titsAngle_half_flat_rays {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) (o : Y) {j : ℕ}
    (W : Set Y) (w₀ : W) (P_emb : EuclideanSpace ℝ (Fin j) → W → Y)
    (hP_dist : ∀ u v : EuclideanSpace ℝ (Fin j), ∀ x y : W,
      dist (P_emb u x) (P_emb v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2)
    (r₀ : GeodesicRay w₀)
    (u v : SphereVec (j + 1)) (hu_last : 0 ≤ u.1 (Fin.last j)) (hv_last : 0 ≤ v.1 (Fin.last j))
    (ξ_u ξ_v : GeodesicRay o)
    (hξ_u : ∃ C : ℝ, ∀ s : NNReal,
      dist (P_emb ((s : ℝ) • (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => u.1 a.castSucc))
        (r₀ (Real.toNNReal ((s : ℝ) * u.1 (Fin.last j))))) (ξ_u s) ≤ C)
    (hξ_v : ∃ C : ℝ, ∀ s : NNReal,
      dist (P_emb ((s : ℝ) • (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => v.1 a.castSucc))
        (r₀ (Real.toNNReal ((s : ℝ) * v.1 (Fin.last j))))) (ξ_v s) ≤ C) :
    titsAngle ξ_u ξ_v = sphereDist u v := by
  let u_init : EuclideanSpace ℝ (Fin j) :=
    (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => u.1 a.castSucc)
  let v_init : EuclideanSpace ℝ (Fin j) :=
    (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => v.1 a.castSucc)
  let ρ_u : NNReal → Y := fun s =>
    P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u.1 (Fin.last j))))
  let ρ_v : NNReal → Y := fun s =>
    P_emb ((s : ℝ) • v_init) (r₀ (Real.toNNReal ((s : ℝ) * v.1 (Fin.last j))))
  have hdist_ρ : ∀ s : NNReal, dist (ρ_u s) (ρ_v s) = (s : ℝ) * ‖u.1 - v.1‖ := by
    intro s
    have hsq : dist (ρ_u s) (ρ_v s) ^ 2 = ((s : ℝ) * ‖u.1 - v.1‖) ^ 2 := by
      dsimp [ρ_u, ρ_v]
      rw [hP_dist]
      have h1 : dist ((s : ℝ) • u_init) ((s : ℝ) • v_init) ^ 2 =
          (s : ℝ) ^ 2 * dist u_init v_init ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg s.coe_nonneg, mul_pow]
      have h2 : dist (r₀ (Real.toNNReal ((s : ℝ) * u.1 (Fin.last j)))).1
          (r₀ (Real.toNNReal ((s : ℝ) * v.1 (Fin.last j)))).1 ^ 2 =
          (s : ℝ) ^ 2 * (u.1 (Fin.last j) - v.1 (Fin.last j)) ^ 2 := by
        change dist (r₀ (Real.toNNReal ((s : ℝ) * u.1 (Fin.last j))))
          (r₀ (Real.toNNReal ((s : ℝ) * v.1 (Fin.last j)))) ^ 2 = _
        rw [r₀.dist_eq, Real.coe_toNNReal _ (mul_nonneg s.coe_nonneg hu_last),
          Real.coe_toNNReal _ (mul_nonneg s.coe_nonneg hv_last), sq_abs, ← mul_sub, mul_pow]
      have h3 : ‖u.1 - v.1‖ ^ 2 =
          dist u_init v_init ^ 2 + (u.1 (Fin.last j) - v.1 (Fin.last j)) ^ 2 := by
        rw [← dist_eq_norm, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_castSucc]
        simp [u_init, v_init, Real.dist_eq]
      rw [h1, h2, mul_pow, h3]; ring
    have hnn1 : 0 ≤ dist (ρ_u s) (ρ_v s) := dist_nonneg
    have hnn2 : 0 ≤ (s : ℝ) * ‖u.1 - v.1‖ := mul_nonneg s.coe_nonneg (norm_nonneg _)
    nlinarith
  have hnorm_uv : ‖u.1 - v.1‖ / 2 = Real.sin (sphereDist u v / 2) := by
    have hcos : inner ℝ u.1 v.1 = Real.cos (sphereDist u v) := by
      dsimp only [sphereDist]
      rw [Real.cos_arccos]
      · have h := abs_real_inner_le_norm u.1 v.1
        rw [u.2, v.2, mul_one, abs_le] at h; exact h.1
      · have h := abs_real_inner_le_norm u.1 v.1
        rw [u.2, v.2, mul_one, abs_le] at h; exact h.2
    have hsq : ‖u.1 - v.1‖ ^ 2 = 2 - 2 * Real.cos (sphereDist u v) := by
      rw [norm_sub_sq_real, u.2, v.2, hcos]; ring
    have hhalf : Real.sin (sphereDist u v / 2) ^ 2 = (1 - Real.cos (sphereDist u v)) / 2 := by
      have := Real.cos_two_mul (sphereDist u v / 2)
      have h1 := Real.sin_sq_add_cos_sq (sphereDist u v / 2)
      have h2 : 2 * (sphereDist u v / 2) = sphereDist u v := by ring
      rw [h2] at this
      linarith
    have hsin_nn : 0 ≤ Real.sin (sphereDist u v / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [sphereDist_nonneg u v])
        (by dsimp only [sphereDist]; linarith [Real.arccos_le_pi (inner ℝ u.1 v.1), Real.pi_pos])
    have hsq_eq : (‖u.1 - v.1‖ / 2) ^ 2 = Real.sin (sphereDist u v / 2) ^ 2 := by
      rw [div_pow, hsq, hhalf]; ring
    nlinarith [norm_nonneg (u.1 - v.1)]
  obtain ⟨Cu, hCu⟩ := hξ_u
  obtain ⟨Cv, hCv⟩ := hξ_v
  have hCu_nn : 0 ≤ Cu := le_trans dist_nonneg (hCu 0)
  have hCv_nn : 0 ≤ Cv := le_trans dist_nonneg (hCv 0)
  have hsup : (⨆ t : Set.Ioi (0 : ℝ),
      dist (ξ_u ⟨t.1, t.2.le⟩) (ξ_v ⟨t.1, t.2.le⟩) / (2 * t.1)) = ‖u.1 - v.1‖ / 2 := by
    have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
        dist (ξ_u ⟨t.1, t.2.le⟩) (ξ_v ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      have htpos : (0 : ℝ) < t.1 := t.2
      let t' : NNReal := ⟨t.1, t.2.le⟩
      have hle : dist (ξ_u t') (ξ_v t') ≤ t.1 + t.1 := by
        calc dist (ξ_u t') (ξ_v t')
            ≤ dist (ξ_u t') o + dist o (ξ_v t') := dist_triangle _ _ _
          _ = dist o (ξ_u t') + dist o (ξ_v t') := by rw [dist_comm (ξ_u t') o]
          _ = (t' : ℝ) + (t' : ℝ) := by rw [ray_dist_zero, ray_dist_zero]
          _ = t.1 + t.1 := rfl
      exact (div_le_one (by linarith)).mpr (by linarith)
    apply le_antisymm
    · refine ciSup_le fun t => ?_
      have htpos : (0 : ℝ) < t.1 := t.2
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let M : ℝ := max (t.1 + 1) ((Cu + Cv) / ε + 1)
      have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hM_ge : t.1 ≤ M := le_trans (by linarith) (le_max_left _ _)
      have hmono := titsAngle_ratio_mono hcat ξ_u ξ_v (s := t) (t := ⟨M, hM_pos⟩) hM_ge
      have htri : dist (ξ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩) ≤
          dist (ρ_u ⟨M, hM_pos.le⟩) (ρ_v ⟨M, hM_pos.le⟩) + (Cu + Cv) := by
        have h1 := dist_triangle (ξ_u ⟨M, hM_pos.le⟩) (ρ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩)
        have h2 := dist_triangle (ρ_u ⟨M, hM_pos.le⟩) (ρ_v ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩)
        have h3 := hCu ⟨M, hM_pos.le⟩
        have h4 := hCv ⟨M, hM_pos.le⟩
        rw [dist_comm] at h3
        linarith
      have hdiv : dist (ξ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩) / (2 * M) ≤
          ‖u.1 - v.1‖ / 2 + (Cu + Cv) / (2 * M) := by
        have hρ := hdist_ρ ⟨M, hM_pos.le⟩
        rw [hρ] at htri
        have hEq : (M * ‖u.1 - v.1‖ + (Cu + Cv)) / (2 * M) =
            ‖u.1 - v.1‖ / 2 + (Cu + Cv) / (2 * M) := by field_simp [hM_pos.ne']
        exact (div_le_div_of_nonneg_right htri (by linarith)).trans_eq hEq
      have hsmall : (Cu + Cv) / (2 * M) ≤ ε := by
        have hM2 : (Cu + Cv) / ε ≤ M := le_trans (by linarith) (le_max_right _ _)
        rw [div_le_iff₀ (by linarith)]
        have hmul : Cu + Cv ≤ M * ε := (div_le_iff₀ hε).mp hM2
        nlinarith
      linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      let M : ℝ := max 1 ((Cu + Cv) / ε + 1)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hle_sup : dist (ξ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩) / (2 * M) ≤
          ⨆ t : Set.Ioi (0 : ℝ),
            dist (ξ_u ⟨t.1, t.2.le⟩) (ξ_v ⟨t.1, t.2.le⟩) / (2 * t.1) :=
        le_ciSup hbdd ⟨M, hM_pos⟩
      have htri : dist (ρ_u ⟨M, hM_pos.le⟩) (ρ_v ⟨M, hM_pos.le⟩) ≤
          dist (ξ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩) + (Cu + Cv) := by
        have h1 := dist_triangle (ρ_u ⟨M, hM_pos.le⟩) (ξ_u ⟨M, hM_pos.le⟩) (ρ_v ⟨M, hM_pos.le⟩)
        have h2 := dist_triangle (ξ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩) (ρ_v ⟨M, hM_pos.le⟩)
        have h3 := hCu ⟨M, hM_pos.le⟩
        have h4 := hCv ⟨M, hM_pos.le⟩
        rw [dist_comm] at h4
        linarith
      have hρ := hdist_ρ ⟨M, hM_pos.le⟩
      rw [hρ] at htri
      have hdiv : ‖u.1 - v.1‖ / 2 ≤
          dist (ξ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩) / (2 * M) + (Cu + Cv) / (2 * M) := by
        have hEq : (M * ‖u.1 - v.1‖) / (2 * M) = ‖u.1 - v.1‖ / 2 := by field_simp [hM_pos.ne']
        have hEq2 : (dist (ξ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩) + (Cu + Cv)) / (2 * M) =
            dist (ξ_u ⟨M, hM_pos.le⟩) (ξ_v ⟨M, hM_pos.le⟩) / (2 * M) + (Cu + Cv) / (2 * M) :=
          add_div _ _ _
        rw [← hEq, ← hEq2]
        exact div_le_div_of_nonneg_right htri (by linarith)
      have hsmall : (Cu + Cv) / (2 * M) ≤ ε := by
        have hM2 : (Cu + Cv) / ε ≤ M := le_trans (by linarith) (le_max_right _ _)
        rw [div_le_iff₀ (by linarith)]
        have hmul : Cu + Cv ≤ M * ε := (div_le_iff₀ hε).mp hM2
        nlinarith
      linarith
  dsimp only [titsAngle]
  rw [hsup, hnorm_uv, Real.arcsin_sin]
  · ring
  · linarith [sphereDist_nonneg u v, Real.pi_pos]
  · dsimp only [sphereDist]; linarith [Real.arccos_le_pi (inner ℝ u.1 v.1), Real.pi_pos]

end GlueHelpers

/-! ### Section 2: Proof of Theorem 3.1(1) (`thm:higher_rank` part 1) -/

/-- **Theorem 3.1(1) (`thm:higher_rank` part 1):**
A finitely generated subgroup `H ≤ Γ₀` admitting a symmetric generating finite-first-moment
random walk with strictly positive linear drift on a factor `X_i` that either has flat rank
`≤ 1` or has thick spherical building Tits boundary (without round sphere join factor) contains
a nonabelian free subgroup `F₂`. -/
theorem theorem_3_1_part1 : Paper.Theorem_3_1_Part1_Stmt := by
  intro h1 Γ X _ _ _ _ _ hact S H hfg i μ hsym hgen hmom hpos hcase
  let _ : MetricSpace (S.X_i i) := S.instMetric i
  let _ : ProperSpace (S.X_i i) := S.instProper i
  let _ : MulAction H (S.X_i i) := S.factorAction H i
  have _ : Countable H := countable_of_fg hfg
  let Y := S.X_i i
  let o : Y := S.o_i i
  have hcat : IsCAT0 Y := S.cat0_i i
  have hiso_H : ∀ h : H, Isometry (fun y : Y => h • y) := fun h => S.act_i_isom i h.1
  rcases hpos with ⟨ℓ, hℓ, hlin⟩
  rcases hcase with hflat1 | hbuild
  · -- ========================================================================
    -- Branch 1: Flat rank at most 1 (`HasFlatRankLE (S.X_i i) 1`)
    -- ========================================================================
    let _ : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
    let rw := randomWalkHittingData h1.rw_inputs hcat hiso_H o μ ℓ hsym hgen hmom hℓ hlin
    have _ : IsProbabilityMeasure rw.ν := rw.prob
    have hdisc : ∀ p q : GeodesicRay o, p ≠ q → titsAngle p q = Real.pi :=
      h1.kleiner_rank_one Y o hcat ⟨S.Γ₀, inferInstance, S.act_i i, S.cocompact_i i⟩ hflat1
    obtain ⟨M, hM_sub, hM_ne, hM_cl, hM_inv, hM_min⟩ :=
      exists_minimal_closed_invariant hcat hiso_H (hitSupport rw.ν)
        (hitSupport_nonempty hcat rw.ν) (isClosed_hitSupport rw.ν) rw.hitSupport_invariant
    obtain ⟨θ_M, hθ_lo, hθ_hi, hconst_ae, _, _⟩ :=
      rw.lemma_constancy M hM_sub hM_ne hM_cl hM_inv hM_min
    have hθ_eq : θ_M = Real.pi := theta_eq_pi_of_discrete_tits rw hdisc hM_ne hconst_ae
    obtain ⟨R, _, _, _, hR_ae, hR_free⟩ :=
      proposition_missing_dist rw M hM_sub hM_ne hM_cl hM_inv θ_M hθ_lo hθ_hi hconst_ae
    obtain ⟨⟨ξ, ζ⟩, _, hR_eq⟩ := hR_ae.exists
    have hR_sub : R ⊆ ({0, Real.pi} : Set ℝ) := by
      intro r hr
      rw [← hR_eq] at hr
      rcases hr.2 with ⟨q, _, hξq, _⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hq : ξ = q
      · left; rw [← hξq, hq, titsAngle_self]
      · right; rw [← hξq, hdisc ξ q hq]
    have hR_fin : R.Finite :=
      ((Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton Real.pi)).subset hR_sub
    have hθ_gt : Real.pi / 2 < θ_M := by rw [hθ_eq]; linarith [Real.pi_pos]
    exact hR_free hθ_gt (not_eq_Icc_of_finite (by linarith) hR_fin)
  · -- ========================================================================
    -- Branch 2: Thick spherical building boundary (`IsThickSphericalBuilding`)
    -- ========================================================================
    rcases hbuild with ⟨d, W, A, hA⟩
    have hd_pos : 0 < d := hA.1
    let _ : MulAction S.Γ₀ Y := S.act_i i
    have hiso_Γ : ∀ g : S.Γ₀, Isometry (fun y : Y => (S.act_i i).smul g y) := S.act_i_isom i
    let F : FullWeylData titsAngle W A :=
      FullWeylData.ofFull hA (h1.building_inputs.weyl_theory_full (GeodesicRay o) titsAngle)
    let B₀ : Building.BuildingData hcat hiso_Γ o := F.toBuildingData hcat hiso_Γ o
    let Γ₀' : Subgroup S.Γ₀ := B₀.G0
    have _ : Γ₀'.Normal := B₀.G0_normal
    have _ : Γ₀'.FiniteIndex := B₀.G0_finiteIndex
    -- Pass to the finite-index normal type-preserving subgroup `H₀ = H ∩ Γ₀' ◁ H`.
    let H₀ : Subgroup H := Γ₀'.subgroupOf H
    have hH₀_norm : H₀.Normal :=
      ⟨fun n hn g => B₀.G0_normal.conj_mem n.1 hn g.1⟩
    have hH₀_fin : H₀.FiniteIndex := by
      have : Finite (S.Γ₀ ⧸ Γ₀') := Subgroup.finite_quotient_of_finiteIndex
      let ψ : H ⧸ H₀ → S.Γ₀ ⧸ Γ₀' :=
        Quotient.lift (fun k : H => (k.1 : S.Γ₀ ⧸ Γ₀')) (fun a b hab => by
          have h1 : a⁻¹ * b ∈ H₀ := QuotientGroup.leftRel_apply.mp hab
          exact QuotientGroup.eq.mpr h1)
      have hψ_inj : Function.Injective ψ := by
        intro x y hxy
        induction x using QuotientGroup.induction_on with
        | H a =>
          induction y using QuotientGroup.induction_on with
          | H b =>
            have h1 : (a.1 : S.Γ₀ ⧸ Γ₀') = (b.1 : S.Γ₀ ⧸ Γ₀') := hxy
            have h2 : a.1⁻¹ * b.1 ∈ Γ₀' := QuotientGroup.eq.mp h1
            exact QuotientGroup.eq.mpr h2
      have : Finite (H ⧸ H₀) := Finite.of_injective ψ hψ_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    have _ : H₀.FiniteIndex := hH₀_fin
    have hfg_H₀ : Group.FG H₀ := by
      have := hfg
      exact Subgroup.fg_of_index_ne_zero H₀
    have _ : Countable H₀ := countable_of_fg hfg_H₀
    -- First-return walk `μ₀` on `H₀` with positive drift `ℓ₀ > 0` on `Y`.
    obtain ⟨μ₀, hsym₀, hgen₀, hmom₀, ⟨ℓ₀, hℓ₀, hlin₀⟩⟩ :=
      first_return_walk h1.rw_inputs H₀ hH₀_norm hH₀_fin hcat o hiso_H μ hsym hgen hmom ℓ hℓ hlin
    -- View `H₀` also as a subgroup `H₀_sub ≤ Γ₀'` for `stabilize_in_factor_centralizing` and
    -- `half_flat_limit_package`.
    let φ_sub : H₀ →* Γ₀' :=
      { toFun := fun h => ⟨h.1.1, h.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hφ_inj : Function.Injective φ_sub := fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun x : Γ₀' => x.1) hab))
    let H₀_sub : Subgroup Γ₀' := φ_sub.range
    let eH₀ : H₀ ≃* H₀_sub := MulEquiv.ofBijective φ_sub.rangeRestrict
      ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ_sub.rangeRestrict_surjective⟩
    have hfg_H₀_sub : Group.FG H₀_sub := fg_of_mulEquiv eH₀ hfg_H₀
    let _ : MulAction Γ₀' Y :=
      { smul := fun g y => (S.act_i i).smul g.1 y
        one_smul := fun y => (S.act_i i).one_smul y
        mul_smul := fun a b y => (S.act_i i).mul_smul a.1 b.1 y }
    have hiso_Γ' : ∀ g : Γ₀', Isometry (fun y : Y => g • y) := fun g => S.act_i_isom i g.1
    have hiso_H₀ : ∀ h : H₀, Isometry (fun y : Y => h • y) := fun h => S.act_i_isom i h.1.1
    have hθ_pres_Γ' : ∀ (g : Γ₀') (ξ : GeodesicRay o),
        F.θ (boundaryAct hcat hiso_Γ' o g ξ) = F.θ ξ := by
      intro g ξ
      have heq : boundaryAct hcat hiso_Γ' o g ξ = boundaryAct hcat hiso_Γ o g.1 ξ :=
        boundaryAct_unique hcat hiso_Γ o g.1 ξ _ ⟨dist o (g.1 • o), fun t =>
          dist_boundaryAct_le hcat hiso_Γ' o g ξ t⟩
      rw [heq]
      exact B₀.G0_actCh_preserves_theta g ξ
    have hθ_pres_H₀ : ∀ (h : H₀) (ξ : GeodesicRay o),
        F.θ (boundaryAct hcat hiso_H₀ o h ξ) = F.θ ξ := by
      intro h ξ
      have heq : boundaryAct hcat hiso_H₀ o h ξ = boundaryAct hcat hiso_Γ' o (φ_sub h) ξ :=
        boundaryAct_unique hcat hiso_Γ' o (φ_sub h) ξ _ ⟨dist o (h.1.1 • o), fun t =>
          dist_boundaryAct_le hcat hiso_H₀ o h ξ t⟩
      rw [heq]
      exact hθ_pres_Γ' (φ_sub h) ξ
    -- Stage `j` invariant (`j < d`): `j`-flat `F_j` whose coordinate endpoints are fixed by `H₀`
    -- and whose positive orthant has types matching `gsVec F.u idx`.
    let Stage (j : ℕ) (hj : j < d) : Prop :=
      ∃ (idx : Fin j → Fin d) (hidx : Function.Injective idx)
        (F_j : EuclideanSpace ℝ (Fin j) → Y) (hF_j : IsFlat j F_j)
        (η η' : Fin j → GeodesicRay o),
        (∀ a : Fin j,
          η a = rayOfFlat hcat o F_j hF_j ⟨EuclideanSpace.single a 1, by simp⟩ ∧
          η' a = rayOfFlat hcat o F_j hF_j ⟨-EuclideanSpace.single a 1, by simp⟩) ∧
        (∀ (a : Fin j) (h : H₀), BoundaryFixes h (η a) ∧ BoundaryFixes h (η' a)) ∧
        (∀ x : SphereVec j, (∀ a : Fin j, 0 ≤ x.1 a) →
          ∃ w ∈ W, (F.θ (rayOfFlat hcat o F_j hF_j x)).1 = applyOrth w
            ⟨∑ a : Fin j, x.1 a • (gsVec F.u idx a).1, by
              rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos hidx).1, x.2]⟩)
    -- Induction step: from `Stage j hj`, either `ContainsFreeSubgroup2 H₀` or `Stage (j + 1) hj1`.
    have hstep : ∀ (j : ℕ) (hj : j < d), Stage j hj →
        ContainsFreeSubgroup2 H₀ ∨ ∃ hj1 : j + 1 < d, Stage (j + 1) hj1 := by
      intro j hj hst
      rcases hst with ⟨idx, hidx, F_j, hF_j, η, η', hη_eq, hH₀_fix, hσ_type⟩
      have hF_end : ∀ a : Fin j,
          LineHasEndpoints (fun s : ℝ => F_j (s • EuclideanSpace.single a 1)) (η a) (η' a) := by
        intro a
        rw [(hη_eq a).1, (hη_eq a).2]
        exact lineHasEndpoints_flat_coord hcat o F_j hF_j a
      -- Step 1: Iterated parallel-set splitting `P_j ≅ ℝ^j × W_j`
      obtain ⟨W_set, hW_cc, w₀, actW, hisoW, P_emb, Φ,
        hP_zero, hP_F, hP_dist, hmomW, hdriftW, hΦ_asym, hΦ_angle, hΦ_equivar⟩ :=
        iterated_parallel_set_split h1.parallel_inputs hcat o hiso_H₀ μ₀ hsym₀ hmom₀ ℓ₀ hlin₀
          j F_j hF_j η η' hF_end hH₀_fix
      let _ : MulAction H₀ W_set := actW
      have _ : ProperSpace W_set := isClosedConvex_properSpace hW_cc
      have hcatW : IsCAT0 W_set := isClosedConvex_isCAT0 hcat hW_cc
      -- Step 2: Iterated equator thick spherical building on `Z_j = IteratedLink η η' ≃ GeodesicRay w₀`
      let e_j := Classical.choice (exists_iterated_equator_equiv F.hu_orth F.hu_pos hidx)
      let emb_j := equatorEmb (Set.range fun a : Fin j => (gsVec F.u idx a).1) e_j
      let Z_j := Subtype (IteratedLink titsAngle η η')
      let W_j := iteratedEquatorGroup W (gsVec F.u idx) emb_j
      let A_j := iteratedEquatorAtlas titsAngle η η' (gsVec F.u idx) emb_j A
      have hiter := iterated_equator_building h1.building_inputs o hcat F hj idx hidx η η'
        (rayOfFlat hcat o F_j hF_j)
        (fun x y => titsAngle_rayOfFlat hcat o F_j hF_j x y)
        (fun a => (hη_eq a).1.symm)
        (fun a => (hη_eq a).2.symm)
        hσ_type e_j
      rcases hiter with ⟨_hW_j_refl, hA_j, hrestrict, hext⟩
      let F_j_weyl : FullWeylData (fun p q : Z_j => titsAngle p.1 q.1) W_j A_j :=
        FullWeylData.ofFull hA_j
          (h1.building_inputs.weyl_theory_full Z_j (fun p q : Z_j => titsAngle p.1 q.1))
      have hΦ_symm_angle : ∀ p q : Z_j, titsAngle (Φ.symm p) (Φ.symm q) = titsAngle p.1 q.1 := by
        intro p q
        have h := hΦ_angle (Φ.symm p) (Φ.symm q)
        have hp : (Φ (Φ.symm p)).1 = p.1 := congrArg Subtype.val (Φ.apply_symm_apply p)
        have hq : (Φ (Φ.symm q)).1 = q.1 := congrArg Subtype.val (Φ.apply_symm_apply q)
        rw [hp, hq] at h
        exact h.symm
      let F_W : FullWeylData titsAngle W_j ((fun ι => Φ.symm ∘ ι) '' A_j) :=
        fullWeylData_transport F_j_weyl Φ.symm hΦ_symm_angle
      let B_W : Building.BuildingData hcatW hisoW w₀ := F_W.toBuildingData hcatW hisoW w₀
      -- Every `h : H₀` induces a type-preserving isometry of `Z_j` agreeing with `boundaryAct` on `W_set`.
      have hH₀_Z_act : ∀ h : H₀,
          ∃ φ_j : Z_j ≃ Z_j,
            (∀ p : Z_j, (φ_j p).1 = boundaryAct hcat hiso_H₀ o h p.1) ∧
            (∀ p q : Z_j, titsAngle (φ_j p).1 (φ_j q).1 = titsAngle p.1 q.1) ∧
            (∀ p : Z_j, F_j_weyl.θ (φ_j p) = F_j_weyl.θ p) := by
        intro h
        refine hrestrict F_j_weyl (boundaryEquiv hcat hiso_H₀ o h)
          (fun x y => titsAngle_boundaryAct hcat hiso_H₀ o h x y)
          (fun x => hθ_pres_H₀ h x)
          (fun a => ?_)
        obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := hH₀_fix a h
        exact ⟨((isBoundaryTranslate_iff_boundaryAct hcat hiso_H₀ h (η a) (η a)).mp
            ⟨C₁, fun s => by rw [dist_comm]; exact hC₁ s⟩).symm,
          ((isBoundaryTranslate_iff_boundaryAct hcat hiso_H₀ h (η' a) (η' a)).mp
            ⟨C₂, fun s => by rw [dist_comm]; exact hC₂ s⟩).symm⟩
      have hθW_inv : ∀ (h : H₀) (ξ : GeodesicRay w₀),
          B_W.θ (boundaryAct hcatW hisoW w₀ h ξ) = B_W.θ ξ := by
        intro h ξ
        obtain ⟨φ_j, hφ_val, _, hφ_θ⟩ := hH₀_Z_act h
        have hEq : (Φ (boundaryAct hcatW hisoW w₀ h ξ) : Z_j) = φ_j (Φ ξ) := by
          apply Subtype.ext
          rw [hΦ_equivar h ξ, hφ_val (Φ ξ)]
        change F_j_weyl.θ (Φ (boundaryAct hcatW hisoW w₀ h ξ)) = F_j_weyl.θ (Φ ξ)
        rw [hEq]
        exact hφ_θ (Φ ξ)
      -- Step 3: Hitting measure on `∂W_set` and constancy lemma
      let _ : MeasurableSpace (GeodesicRay w₀) := borel (GeodesicRay w₀)
      let rw_j := randomWalkHittingData h1.rw_inputs hcatW hisoW w₀ μ₀ ℓ₀
        hsym₀ hgen₀ hmomW hℓ₀ hdriftW
      have _ : IsProbabilityMeasure rw_j.ν := rw_j.prob
      obtain ⟨M, hM_sub, hM_ne, hM_cl, hM_inv, hM_min⟩ :=
        exists_minimal_closed_invariant hcatW hisoW (hitSupport rw_j.ν)
          (hitSupport_nonempty hcatW rw_j.ν) (isClosed_hitSupport rw_j.ν) rw_j.hitSupport_invariant
      obtain ⟨θ_M, hθ_lo, hθ_hi, hconst_ae, _, hle_θ⟩ :=
        rw_j.lemma_constancy M hM_sub hM_ne hM_cl hM_inv hM_min
      by_cases hgt : Real.pi / 2 < θ_M
      · -- Case 1: `θ_M > π / 2` -> `F₂ ≤ H₀` via missing-distance criterion!
        left
        obtain ⟨s₀, hs₀⟩ := eq_const_on_hitSupport_of_continuous_invariant rw_j B_W.θ
          B_W.lemma_3_1_1 hθW_inv
        obtain ⟨R, _, _, _, hR_ae, hR_free⟩ :=
          proposition_missing_dist rw_j M hM_sub hM_ne hM_cl hM_inv θ_M hθ_lo hθ_hi hconst_ae
        have hsupp_ae : ∀ᵐ ξ ∂rw_j.ν, ξ ∈ hitSupport rw_j.ν := by
          rw [ae_iff]
          exact measure_hitSupport_compl_eq_zero hcatW rw_j.ν
        have hfst_supp : ∀ᵐ pair ∂(rw_j.ν.prod rw_j.ν), pair.1 ∈ hitSupport rw_j.ν :=
          Measure.quasiMeasurePreserving_fst.ae hsupp_ae
        obtain ⟨⟨ξ, ζ⟩, hξ_supp, _, hR_eq⟩ := (hfst_supp.and hR_ae).exists
        have hR_sub : R ⊆ {r : ℝ | ∃ a b : GeodesicRay w₀,
            B_W.θ a = s₀ ∧ B_W.θ b = s₀ ∧ titsAngle a b = r} := by
          intro r hr
          rw [← hR_eq] at hr
          rcases hr.2 with ⟨q, hqM, hξq, _⟩
          exact ⟨ξ, q, hs₀ ξ hξ_supp, hs₀ q (hM_sub hqM), hξq⟩
        have hR_fin : R.Finite := (B_W.finite_angles_of_types s₀ s₀).subset hR_sub
        exact hR_free hgt (not_eq_Icc_of_finite (by linarith) hR_fin)
      · -- Case 2: `θ_M = π / 2` -> construct Stage `j + 1`!
        right
        have hθ_half : θ_M = Real.pi / 2 := le_antisymm (le_of_not_gt hgt) hθ_lo
        -- First deduce `j + 1 < d` (since `d - j = 1` would force `θ_M = π`).
        have hj1 : j + 1 < d := by
          by_contra hnot
          have hdj1 : d - j = 1 := by omega
          have hdisc := titsAngle_eq_pi_of_dim_eq_one hdj1 F_W.hA
          have hpi := theta_eq_pi_of_discrete_tits rw_j hdisc hM_ne hconst_ae
          linarith [Real.pi_pos]
        -- Balser–Lytchak circumcenter `c ∈ C = ⋂_{p ∈ M} B(p, π/2)` fixed by `H₀`.
        have hM_diam : ∀ p ∈ M, ∀ q ∈ M, titsAngle p q ≤ Real.pi / 2 := fun p hp q hq => by
          rw [← hθ_half, titsAngle_symm]
          exact hle_θ q (hM_sub hq) p hp
        let C : Set (GeodesicRay w₀) := {q | ∀ p ∈ M, titsAngle p q ≤ Real.pi / 2}
        obtain ⟨hC_ne, hC_cl, hC_conv, hC_rad⟩ :=
          closed_ball_inter_pi_convex w₀ hcatW h1.building_inputs F_W.hA M hM_ne hM_diam
        obtain ⟨c, _, hc_fix⟩ :=
          h1.building_inputs.balser_lytchak_center F_W.hA C hC_ne hC_cl hC_conv hC_rad
        have hc_H₀ : ∀ h : H₀, boundaryAct hcatW hisoW w₀ h c = c := by
          intro h
          refine hc_fix (boundaryEquiv hcatW hisoW w₀ h)
            (fun x y => titsAngle_boundaryAct hcatW hisoW w₀ h x y) ?_
          intro q
          constructor
          · intro hq p hpM
            have hpinv : boundaryAct hcatW hisoW w₀ h⁻¹ p ∈ M := hM_inv h⁻¹ p hpM
            have h1 := hq _ hpinv
            have h2 := titsAngle_boundaryAct hcatW hisoW w₀ h (boundaryAct hcatW hisoW w₀ h⁻¹ p) q
            rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one] at h2
            change titsAngle p (boundaryAct hcatW hisoW w₀ h q) ≤ Real.pi / 2
            rwa [h2]
          · intro hq p hpM
            have hph : boundaryAct hcatW hisoW w₀ h p ∈ M := hM_inv h p hpM
            have h1 := hq _ hph
            have h2 := titsAngle_boundaryAct hcatW hisoW w₀ h p q
            change titsAngle (boundaryAct hcatW hisoW w₀ h p)
              (boundaryAct hcatW hisoW w₀ h q) ≤ Real.pi / 2 at h1
            rwa [h2] at h1
        -- Fixed vertex `v_Z = ι' (F_j_weyl.u b)` in `Z_j` fixed by `H₀`.
        obtain ⟨b, ι', hι', _, hv_fix⟩ := exists_fixed_vertex_of_fixed_point F_j_weyl (Φ c)
        let v_Z : Z_j := ι' (F_j_weyl.u b)
        let r₀ : GeodesicRay w₀ := Φ.symm v_Z
        have hr₀_vZ : Φ r₀ = v_Z := Φ.apply_symm_apply v_Z
        have hvZ_H₀ : ∀ h : H₀, boundaryAct hcat hiso_H₀ o h v_Z.1 = v_Z.1 := by
          intro h
          obtain ⟨φ_j, hφ_val, hφ_iso, hφ_θ⟩ := hH₀_Z_act h
          have hφ_c : φ_j (Φ c) = Φ c := by
            apply Subtype.ext
            rw [hφ_val (Φ c), ← hΦ_equivar h c, hc_H₀ h]
          have hφ_v : φ_j v_Z = v_Z := hv_fix φ_j hφ_iso hφ_θ hφ_c
          rw [← hφ_val v_Z, hφ_v]
        -- View `r₀` as a ray `r₀_Y : GeodesicRay w₀.1` in `Y`, fixed by `H₀_sub`.
        let r₀_Y : GeodesicRay w₀.1 :=
          { toFun := fun s => (r₀ s).1
            map_zero' := by rw [r₀.map_zero']
            dist_eq := fun s t => r₀.dist_eq s t }
        have hr₀_fix_H₀ : ∀ h : H₀, ∃ C_h : ℝ, ∀ s : NNReal,
            dist (r₀ s).1 (h • (r₀ s).1) ≤ C_h := by
          intro h
          obtain ⟨C₁, hC₁⟩ := hΦ_asym r₀
          rw [hr₀_vZ] at hC₁
          have hC₂ : ∀ s : NNReal, dist (v_Z.1 s) (h • v_Z.1 s) ≤ dist o (h • o) := fun s => by
            have := dist_boundaryAct_le hcat hiso_H₀ o h v_Z.1 s
            rwa [hvZ_H₀ h] at this
          refine ⟨2 * C₁ + dist o (h • o), fun s => ?_⟩
          have ht1 := dist_triangle (r₀ s).1 (v_Z.1 s) (h • (r₀ s).1)
          have ht2 := dist_triangle (v_Z.1 s) (h • v_Z.1 s) (h • (r₀ s).1)
          have h3 : dist (h • v_Z.1 s) (h • (r₀ s).1) ≤ C₁ := by
            rw [(hiso_H₀ h).dist_eq, dist_comm]; exact hC₁ s
          linarith [hC₁ s, hC₂ s]
        have hr₀_fix_sub : ∀ h : H₀_sub, ∃ C_h : ℝ, ∀ s : NNReal,
            dist (r₀ s).1 (h.1 • (r₀ s).1) ≤ C_h := by
          intro h
          obtain ⟨h', hh'⟩ := h.2
          have hval : h.1.1 = h'.1.1 := congrArg Subtype.val hh'.symm
          obtain ⟨C_h, hC_h⟩ := hr₀_fix_H₀ h'
          refine ⟨C_h, fun s => ?_⟩
          change dist (r₀ s).1 ((S.act_i i).smul h.1.1 (r₀ s).1) ≤ C_h
          rw [hval]
          exact hC_h s
        have hr₀_Y_fix :
            letI : MulAction H₀_sub Y :=
              { smul := fun h x => (S.act_i i).smul h.1.1 x
                one_smul := fun x => (S.act_i i).one_smul x
                mul_smul := fun a b x => (S.act_i i).mul_smul a.1.1 b.1.1 x }
            ∀ h : H₀_sub, BoundaryFixes h r₀_Y := by
          intro h
          obtain ⟨C_h, hC_h⟩ := hr₀_fix_sub h
          exact ⟨C_h, fun s => hC_h s⟩
        -- Centralizing stabilization in factor `X_i`
        obtain ⟨h_seq, t_seq, σ_line, ht_nn, ht_top, hcent, _hσ_line, hσ_unif⟩ :=
          stabilize_in_factor_centralizing hact S i Γ₀' H₀_sub hfg_H₀_sub w₀.1 r₀_Y hr₀_Y_fix
        -- Half-`(j+1)`-flat limit extraction
        have hη_end_P : ∀ a : Fin j, LineHasEndpoints
            (fun s : ℝ => P_emb (s • EuclideanSpace.single a 1) w₀) (η a) (η' a) := by
          intro a
          simpa [hP_F] using hF_end a
        have hη_fix_sub : ∀ (a : Fin j) (h : H₀_sub),
            BoundaryFixes h.1 (η a) ∧ BoundaryFixes h.1 (η' a) := by
          intro a h
          obtain ⟨h', hh'⟩ := h.2
          have hval : h.1.1 = h'.1.1 := congrArg Subtype.val hh'.symm
          obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := hH₀_fix a h'
          refine ⟨⟨C₁, fun s => ?_⟩, ⟨C₂, fun s => ?_⟩⟩
          · change dist (η a s) ((S.act_i i).smul h.1.1 (η a s)) ≤ C₁
            rw [hval]; exact hC₁ s
          · change dist (η' a s) ((S.act_i i).smul h.1.1 (η' a s)) ≤ C₂
            rw [hval]; exact hC₂ s
        obtain ⟨ψ, F_new, hF_new, _hψ_mono, hpos_conv, hnew_fix⟩ :=
          half_flat_limit_package hcat hiso_Γ' o H₀_sub W_set w₀ P_emb hP_zero hP_dist
            η η' hη_end_P hη_fix_sub r₀ hr₀_fix_sub h_seq t_seq σ_line ht_nn ht_top hcent hσ_unif
        -- Vertex extension in the ambient building `F` via `iterated_equator_building` part 4
        obtain ⟨b_new, hb_new, _w₀', ι_new, hι_new, _hemb_last, hι_new_old, hι_new_last, hι_new_type⟩ :=
          hext F_j_weyl b ι' hι'
        let idx_new : Fin (j + 1) → Fin d := Fin.snoc idx b_new
        have hidx_new : Function.Injective idx_new := fin_snoc_injective hidx hb_new
        have hgs_ortho := (gsVec_spec F.hu_orth F.hu_pos hidx_new).1
        -- Define `σ₁ : SphereVec (j + 1) → GeodesicRay o` from `ι_new`
        let σ₁ : SphereVec (j + 1) → GeodesicRay o := fun u =>
          ι_new ⟨∑ a : Fin (j + 1), u.1 a • (gsVec F.u idx_new a).1, by
            rw [norm_sum_orthonormal hgs_ortho, u.2]⟩
        -- Define `σ₂ : SphereVec (j + 1) → GeodesicRay o` via asymptotic rays of the half-flat
        have hρ_unit : ∀ u : SphereVec (j + 1), (∀ a, 0 ≤ u.1 a) →
            ∃ ξ_u : GeodesicRay o, ∀ s : NNReal,
              dist (ξ_u s)
                (P_emb ((s : ℝ) • (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => u.1 a.castSucc))
                  (r₀ (Real.toNNReal ((s : ℝ) * u.1 (Fin.last j))))) ≤
              dist o (P_emb 0 (r₀ 0)) := by
          intro u hu_nn
          let u_init : EuclideanSpace ℝ (Fin j) :=
            (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => u.1 a.castSucc)
          have hlast_nn : 0 ≤ u.1 (Fin.last j) := hu_nn (Fin.last j)
          let ρ : NNReal → Y := fun s =>
            P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u.1 (Fin.last j))))
          have hρ_iso : ∀ s₁ s₂ : NNReal, dist (ρ s₁) (ρ s₂) = |(s₁ : ℝ) - (s₂ : ℝ)| := by
            intro s₁ s₂
            have hsq : dist (ρ s₁) (ρ s₂) ^ 2 = ((s₁ : ℝ) - (s₂ : ℝ)) ^ 2 := by
              dsimp [ρ]
              rw [hP_dist]
              have h1 : dist ((s₁ : ℝ) • u_init) ((s₂ : ℝ) • u_init) ^ 2 =
                  ((s₁ : ℝ) - (s₂ : ℝ)) ^ 2 * ‖u_init‖ ^ 2 := by
                rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              have h2 : dist (r₀ (Real.toNNReal ((s₁ : ℝ) * u.1 (Fin.last j)))).1
                  (r₀ (Real.toNNReal ((s₂ : ℝ) * u.1 (Fin.last j)))).1 ^ 2 =
                  ((s₁ : ℝ) - (s₂ : ℝ)) ^ 2 * (u.1 (Fin.last j)) ^ 2 := by
                change dist (r₀ (Real.toNNReal ((s₁ : ℝ) * u.1 (Fin.last j))))
                  (r₀ (Real.toNNReal ((s₂ : ℝ) * u.1 (Fin.last j)))) ^ 2 = _
                rw [r₀.dist_eq, Real.coe_toNNReal _ (mul_nonneg s₁.coe_nonneg hlast_nn),
                  Real.coe_toNNReal _ (mul_nonneg s₂.coe_nonneg hlast_nn), sq_abs,
                  ← sub_mul, mul_pow]
              have h3 : ‖u_init‖ ^ 2 + (u.1 (Fin.last j)) ^ 2 = 1 := by
                have hu1 : ‖u.1‖ ^ 2 = 1 := by rw [u.2, one_pow]
                rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
                  Fin.sum_univ_castSucc] at hu1
                rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
                simpa [u_init, Real.norm_eq_abs, sq_abs] using hu1
              rw [h1, h2]; nlinarith
            have hnn : 0 ≤ dist (ρ s₁) (ρ s₂) := dist_nonneg
            have habs : |(s₁ : ℝ) - (s₂ : ℝ)| ^ 2 = ((s₁ : ℝ) - (s₂ : ℝ)) ^ 2 := sq_abs _
            nlinarith [abs_nonneg ((s₁ : ℝ) - (s₂ : ℝ))]
          obtain ⟨ξ_u, hξ_u⟩ := exists_asymptotic_ray_of_unit hcat o ρ hρ_iso
          refine ⟨ξ_u, fun s => ?_⟩
          have h0 : ρ 0 = P_emb 0 (r₀ 0) := by simp [ρ]
          rw [← h0]
          exact hξ_u s
        let σ₂ : SphereVec (j + 1) → GeodesicRay o := fun u =>
          if hu : ∀ a : Fin (j + 1), 0 ≤ u.1 a then Classical.choose (hρ_unit u hu)
          else σ₁ u
        have hσ₂_asym : ∀ (u : SphereVec (j + 1)) (hu : ∀ a, 0 ≤ u.1 a),
            ∃ C : ℝ, ∀ s : NNReal,
              dist (P_emb ((s : ℝ) • (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => u.1 a.castSucc))
                (r₀ (Real.toNNReal ((s : ℝ) * u.1 (Fin.last j))))) (σ₂ u s) ≤ C := by
          intro u hu
          refine ⟨dist o (P_emb 0 (r₀ 0)), fun s => ?_⟩
          have hσ₂_eq : σ₂ u = Classical.choose (hρ_unit u hu) := by
            dsimp only [σ₂]; split_ifs with h
            · rfl
            · exact absurd hu h
          rw [hσ₂_eq, dist_comm]
          exact Classical.choose_spec (hρ_unit u hu) s
        have hσ₁_iso : ∀ x y : SphereVec (j + 1),
            (∀ a, 0 ≤ x.1 a) → (∀ a, 0 ≤ y.1 a) → titsAngle (σ₁ x) (σ₁ y) = sphereDist x y := by
          intro x y _ _
          dsimp [σ₁]
          rw [F.hA.2.2.2.1 ι_new hι_new]
          dsimp [sphereDist]
          congr 1
          exact inner_sum_orthonormal hgs_ortho x.1 y.1
        have hσ₂_iso : ∀ x y : SphereVec (j + 1),
            (∀ a, 0 ≤ x.1 a) → (∀ a, 0 ≤ y.1 a) → titsAngle (σ₂ x) (σ₂ y) = sphereDist x y := by
          intro x y hx hy
          exact titsAngle_half_flat_rays hcat o W_set w₀ P_emb hP_dist r₀ x y
            (hx (Fin.last j)) (hy (Fin.last j)) (σ₂ x) (σ₂ y) (hσ₂_asym x hx) (hσ₂_asym y hy)
        have hσ_basis : ∀ a : Fin (j + 1),
            σ₁ ⟨EuclideanSpace.single a 1, by simp⟩ = σ₂ ⟨EuclideanSpace.single a 1, by simp⟩ := by
          intro a
          induction a using Fin.lastCases with
          | last =>
            let ea : SphereVec (j + 1) := ⟨EuclideanSpace.single (Fin.last j) 1, by simp⟩
            have hea_nn : ∀ c : Fin (j + 1), 0 ≤ ea.1 c := fun c => by
              change 0 ≤ EuclideanSpace.single (Fin.last j) (1 : ℝ) c
              simp [EuclideanSpace.single]; split_ifs <;> norm_num
            have hσ₁_ea : σ₁ ea = v_Z.1 := by
              have h1 : σ₁ ea = ι_new (gsVec F.u idx_new (Fin.last j)) := by
                dsimp [σ₁, ea]
                congr 1
                apply Subtype.ext
                simp
              rw [h1]
              exact hι_new_last
            obtain ⟨C₂, hC₂⟩ := hσ₂_asym ea hea_nn
            obtain ⟨C₁, hC₁⟩ := hΦ_asym r₀
            rw [hr₀_vZ] at hC₁
            change σ₁ ea = σ₂ ea
            rw [hσ₁_ea]
            refine ray_eq_of_bdd_dist hcat ⟨C₁ + C₂, fun s => ?_⟩
            have hinit0 : (WithLp.equiv 2 (Fin j → ℝ)).symm (fun c : Fin j => ea.1 c.castSucc) = 0 := by
              ext c; simp [ea, EuclideanSpace.single, Fin.castSucc_ne_last]
            have hlast1 : ea.1 (Fin.last j) = 1 := by simp [ea, EuclideanSpace.single]
            have h2 := hC₂ s
            rw [hinit0, smul_zero, hlast1, mul_one, Real.toNNReal_coe, hP_zero] at h2
            have ht := dist_triangle (v_Z.1 s) (r₀ s).1 (σ₂ ea s)
            have h1 := hC₁ s
            rw [dist_comm] at h1
            linarith
          | cast c =>
            let ea : SphereVec (j + 1) := ⟨EuclideanSpace.single c.castSucc 1, by simp⟩
            have hea_nn : ∀ k : Fin (j + 1), 0 ≤ ea.1 k := fun k => by
              change 0 ≤ EuclideanSpace.single c.castSucc (1 : ℝ) k
              simp [EuclideanSpace.single]; split_ifs <;> norm_num
            have hσ₁_cast : σ₁ ea = η c := by
              have h1 : σ₁ ea = ι_new (gsVec F.u idx_new c.castSucc) := by
                dsimp [σ₁, ea]
                congr 1
                apply Subtype.ext
                simp
              rw [h1]
              have hgs_eq : gsVec F.u idx_new c.castSucc = gsVec F.u idx c :=
                gsVec_snoc_castSucc F.u idx b_new c
              rw [hgs_eq]
              exact (hι_new_old c).1
            obtain ⟨C₂, hC₂⟩ := hσ₂_asym ea hea_nn
            obtain ⟨C₁, hC₁⟩ := (hη_end_P c).1
            change σ₁ ea = σ₂ ea
            rw [hσ₁_cast]
            refine ray_eq_of_bdd_dist hcat ⟨C₁ + C₂, fun s => ?_⟩
            have hinit_c : (WithLp.equiv 2 (Fin j → ℝ)).symm (fun k : Fin j => ea.1 k.castSucc) =
                EuclideanSpace.single c 1 := by
              ext k; simp [ea, EuclideanSpace.single]
            have hlast0 : ea.1 (Fin.last j) = 0 := by
              simp [ea, EuclideanSpace.single, Fin.castSucc_ne_last]
            have h2 := hC₂ s
            rw [hinit_c, hlast0, mul_zero, Real.toNNReal_zero, r₀.map_zero'] at h2
            have ht := dist_triangle (η c s) (P_emb ((s : ℝ) • EuclideanSpace.single c 1) w₀) (σ₂ ea s)
            have h1 := hC₁ s
            rw [dist_comm] at h1
            linarith
        -- By CAT(1) unique geodesics, `σ₁ = σ₂` on the entire nonnegative orthant!
        have hσ_eq : ∀ u : SphereVec (j + 1), (∀ a, 0 ≤ u.1 a) → σ₁ u = σ₂ u :=
          positive_orthant_eq_of_cat1_unique_nonneg
            (fun a b q₁ q₂ r => h1.building_inputs.cat1_unique_geodesic o hcat a b q₁ q₂ r)
            σ₁ σ₂ hσ₁_iso hσ₂_iso hσ_basis
        -- Package Stage `j + 1`!
        let η_new : Fin (j + 1) → GeodesicRay o := fun a =>
          rayOfFlat hcat o F_new hF_new ⟨EuclideanSpace.single a 1, by simp⟩
        let η'_new : Fin (j + 1) → GeodesicRay o := fun a =>
          rayOfFlat hcat o F_new hF_new ⟨-EuclideanSpace.single a 1, by simp⟩
        refine ⟨hj1, idx_new, hidx_new, F_new, hF_new, η_new, η'_new,
          fun a => ⟨rfl, rfl⟩, ?_, ?_⟩
        · -- `H₀` fixes all `2(j + 1)` coordinate endpoints of `F_new`
          intro a h
          obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := hnew_fix a (eH₀ h)
          exact ⟨⟨C₁, fun s => hC₁ s⟩, ⟨C₂, fun s => hC₂ s⟩⟩
        · -- Positive-orthant type condition via cone-continuity of `B₀.θ` and `Γ₀'`-invariance!
          intro u hu_nn
          have hconv : Tendsto (fun n => boundaryAct hcat hiso_Γ' o (h_seq (ψ n)) (σ₂ u)) atTop
              (nhds (rayOfFlat hcat o F_new hF_new u)) :=
            hpos_conv u hu_nn (σ₂ u) (hσ₂_asym u hu_nn)
          have hθ_lim : Tendsto (fun n => B₀.θ (boundaryAct hcat hiso_Γ' o (h_seq (ψ n)) (σ₂ u)))
              atTop (nhds (B₀.θ (rayOfFlat hcat o F_new hF_new u))) :=
            B₀.lemma_3_1_1.continuousAt.tendsto.comp hconv
          have hθ_const : (fun n => B₀.θ (boundaryAct hcat hiso_Γ' o (h_seq (ψ n)) (σ₂ u))) =
              fun _ => B₀.θ (σ₂ u) := by
            funext n
            exact hθ_pres_Γ' (h_seq (ψ n)) (σ₂ u)
          rw [hθ_const] at hθ_lim
          have hθ_eq : F.θ (rayOfFlat hcat o F_new hF_new u) = F.θ (σ₁ u) := by
            have h1 := tendsto_nhds_unique hθ_lim tendsto_const_nhds
            rw [hσ_eq u hu_nn]
            exact h1
          rw [hθ_eq]
          exact hι_new_type u
    -- Run finite induction from `j = 0` up to `d - 1` to obtain `ContainsFreeSubgroup2 H₀`.
    have hbase : Stage 0 hd_pos := by
      refine ⟨Fin.elim0, fun a => Fin.elim0 a, fun _ => o, ?_, Fin.elim0, Fin.elim0,
        fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun x _ => ?_⟩
      · intro u v
        have huv : u = v := Subsingleton.elim u v
        simp [huv]
      · exfalso
        have hx0 : x.1 = 0 := Subsingleton.elim _ _
        have h1 := x.2
        rw [hx0, norm_zero] at h1
        norm_num at h1
    have hind : ∀ k : ℕ, k ≤ d → ∀ j : ℕ, j + k = d → (hj : j < d) →
        Stage j hj → ContainsFreeSubgroup2 H₀ := by
      intro k
      induction k with
      | zero =>
        intro _ j hjk hj _
        omega
      | succ k ih =>
        intro hk j hjk hj hst
        rcases hstep j hj hst with hfree | ⟨hj1, hst1⟩
        · exact hfree
        · exact ih (Nat.le_of_succ_le hk) (j + 1) (by omega) hj1 hst1
    have hfree_H₀ : ContainsFreeSubgroup2 H₀ := hind d le_rfl 0 (zero_add d) hd_pos hbase
    exact containsFreeSubgroup2_of_subgroup hfree_H₀

/-! ### Section 3: Proof of Theorem 1.2 / Theorem 3.1(2) (`thm:higher_rank` part 2) -/

/-- **Theorem 1.2 / Theorem 3.1(2) (`thm:intro_higher` / `thm:higher_rank` part 2):**
Every subgroup `H ≤ Γ` of a geometric CAT(0) group whose minimal splitting factors each have
flat rank at most `1` or no rank-one isometries is virtually abelian or contains `F₂`. -/
theorem theorem_3_1_part2 : Paper.Theorem_3_1_Part2_Stmt :=
  theorem_3_1_part2_of_part1 theorem_3_1_part1 lemma_zero_drift_eucl

end SubgroupsCAT0Tits
