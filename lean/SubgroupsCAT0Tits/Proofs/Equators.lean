-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Proofs.BuildingTopology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Equators of Opposite Vertices and Iterated Gram–Schmidt Induction

This module proves the spherical building equator machinery for Sections 3.2–3.3 of the paper:
1. `FullWeylData`, `buildingData_of_full`, `isKleinerLeebThickAtlas_transport`,
   `isKleinerLeebThickAtlas_conjOrth`, and `dist_eq_pi_of_dim_one` / `titsAngle_eq_pi_of_dim_one`;
2. `exists_fixed_vertex_of_fixed_point`: any point fixed by a family of type-preserving
   building isometries determines a vertex fixed by every isometry in the family;
3. `lemma_equator_building` (`lem:equator_building` parts (1)–(3)): for opposite vertices `η, η'`
   in a thick spherical building `(Z, dZ)` (`2 ≤ d`), the equator `Link_Z(η, η')` is a thick
   spherical building of dimension `dim Z - 1` without round-sphere join factor, and type-preserving
   isometries fixing `η, η'` restrict to type-preserving isometries of `Link_Z(η, η')`;
4. `gsVec` and `iterated_equator_building` (`lem:gram_schmidt_type` + iterated equator induction).
-/

@[expose] public section

namespace SubgroupsCAT0Tits

open Filter Topology SubgroupsCAT0Tits.Boundary SubgroupsCAT0Tits.WeylBuilding
open SubgroupsCAT0Tits.Building

/-! ### 1. Bundled Full Weyl Data, Transport, Conjugation, and `dim = 1` Helper -/

section FullWeylAndTransport

/-- Bundled witness unpacked from `SphericalBuildingWeylTheoryFull Z dZ` for a Kleiner–Leeb
thick spherical building atlas `(dZ, W, A)`. -/
structure FullWeylData {Z : Type*} (dZ : Z → Z → ℝ) {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)) where
  hA : IsKleinerLeebThickAtlas dZ W A
  v₀ : SphereVec d
  hv₀ : IsRegularVec W v₀
  t : modelChamber W v₀
  op : modelChamber W v₀ → modelChamber W v₀
  M : CoxeterMatrix (Fin d)
  cs : CoxeterSystem M W
  n : Fin d → SphereVec d
  u : Fin d → SphereVec d
  θ : Z → modelChamber W v₀
  δ : BuildingChambers A (modelChamber W v₀) → BuildingChambers A (modelChamber W v₀) → W
  ht_reg : IsRegularVec W t.1
  hΔ_acute : ∀ x y : modelChamber W v₀, 0 ≤ inner ℝ x.1.1 y.1.1
  hop_inv : ∀ s, op (op s) = s
  hop_iso : ∀ x y, sphereDist (op x).1 (op y).1 = sphereDist x.1 y.1
  ht_max : ∀ (w : W) (s : modelChamber W v₀),
    inner ℝ t.1.1 (applyOrth w.1 s.1).1 ≤ inner ℝ t.1.1 s.1.1 ∧
    (inner ℝ t.1.1 (applyOrth w.1 s.1).1 = inner ℝ t.1.1 s.1.1 → applyOrth w.1 s.1 = s.1)
  hAut_fin : Finite {f : modelChamber W v₀ ≃ modelChamber W v₀ |
    ∀ x y, sphereDist (f x).1 (f y).1 = sphereDist x.1 y.1}
  hθ_lip : ∀ x y, sphereDist (θ x).1 (θ y).1 ≤ dZ x y
  hθ_orb : ∀ ι ∈ A, ∀ x : SphereVec d, ∃ w ∈ W, (θ (ι x)).1 = applyOrth w x
  hθ_chart : ∀ ι ∈ A, ∀ x : modelChamber W v₀, θ (ι x.1) = x
  hθ_anti : ∀ ι ∈ A, ∀ x : SphereVec d, θ (ι ⟨-x.1, by simp [x.2]⟩) = op (θ (ι x))
  hCh_uniq : ∀ C D : BuildingChambers A (modelChamber W v₀), (∃ x ∈ C.1 ∩ D.1, θ x = t) → C = D
  hWD1 : ∀ C D, δ C D = 1 ↔ C = D
  hWD2a : ∀ C D E i, δ D E = cs.simple i → δ C E = δ C D * cs.simple i ∨ δ C E = δ C D
  hWD2b : ∀ C D E i, ¬ cs.IsRightDescent (δ C D) i → δ D E = cs.simple i →
    δ C E = δ C D * cs.simple i
  hWD3 : ∀ C D i, ∃ E, δ D E = cs.simple i ∧ δ C E = δ C D * cs.simple i
  hthick : ∀ C i, ∃ D₁ D₂, D₁ ≠ C ∧ D₂ ≠ C ∧ D₁ ≠ D₂ ∧
    δ C D₁ = cs.simple i ∧ δ C D₂ = cs.simple i
  hpanel : ∀ i : Fin d,
    (d = 1 ∧ ∀ C D, δ C D = 1 ∨ δ C D = cs.simple i) ∨
    ∃ p : modelChamber W v₀, ∀ C D,
      (δ C D = 1 ∨ δ C D = cs.simple i) ↔ ∀ x ∈ C.1, θ x = p → x ∈ D.1
  hface : ∀ J : Set (Fin d), J ≠ Set.univ →
    ∃ p : modelChamber W v₀, ∀ C D, δ C D ∈ Subgroup.closure (cs.simple '' J) →
      ∀ x ∈ C.1, θ x = p → x ∈ D.1
  hopp : ∀ w₀ : W, (∀ w : W, cs.length w ≤ cs.length w₀) →
    ∀ C D, δ C D = w₀ ↔
      ∀ x ∈ C.1, θ x = t → ∀ y ∈ D.1, θ y = op t → dZ x y = Real.pi
  hant : ∀ ξ : Z, ∀ ι ∈ A,
    let Antσ := {x : SphereVec d | dZ ξ (ι x) = Real.pi}
    Antσ.Nonempty ∧ ∀ x : SphereVec d, dZ ξ (ι x) = Real.pi - ⨅ a : Antσ, sphereDist x a.1
  hrigid : ∀ φ : Z ≃ Z, (∀ x y : Z, dZ (φ x) (φ y) = dZ x y) →
    (∀ C : BuildingChambers A (modelChamber W v₀), (φ '' C.1) ∈ BuildingChambers A (modelChamber W v₀)) ∧
    ∃ φ_Δ : modelChamber W v₀ ≃ modelChamber W v₀,
      (∀ x y : modelChamber W v₀, sphereDist (φ_Δ x).1 (φ_Δ y).1 = sphereDist x.1 y.1) ∧
      (∀ x : Z, θ (φ x) = φ_Δ (θ x)) ∧
      (φ_Δ = Equiv.refl _ →
        ∀ (C D : BuildingChambers A (modelChamber W v₀))
          (hC : φ '' C.1 ∈ BuildingChambers A (modelChamber W v₀))
          (hD : φ '' D.1 ∈ BuildingChambers A (modelChamber W v₀)),
          δ ⟨φ '' C.1, hC⟩ ⟨φ '' D.1, hD⟩ = δ C D)
  hn_li : LinearIndependent ℝ (fun a => (n a).1)
  hn_wall : ∀ a : Fin d, IsWallNormal W (n a).1
  hsimple_refl : ∀ a : Fin d, ∀ v, (cs.simple a).1 v =
    v - (2 * inner ℝ v (n a).1 / ‖(n a).1‖ ^ 2) • (n a).1
  hΔ_iff : ∀ x : SphereVec d, x ∈ modelChamber W v₀ ↔ ∀ b : Fin d, 0 ≤ inner ℝ x.1 (n b).1
  hu_orth : ∀ a b : Fin d, a ≠ b → inner ℝ (u a).1 (n b).1 = 0
  hu_pos : ∀ a : Fin d, 0 < inner ℝ (u a).1 (n a).1
  hStab : ∀ a : Fin d,
    {w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) |
      w ∈ W ∧ w (u a).1 = (u a).1} =
    (Subgroup.closure (Subtype.val '' (cs.simple '' {b : Fin d | b ≠ a})) : Set _)
  hres_proj : ∀ (a : Fin d) (η η' : Z),
    2 ≤ d → dZ η η' = Real.pi →
    (∃ ι₀ ∈ A, ι₀ (u a) = η ∧ ι₀ ⟨-(u a).1, by simp [(u a).2]⟩ = η') →
    let J : Set (Fin d) := {b | b ≠ a}
    let WJ : Subgroup W := Subgroup.closure (cs.simple '' J)
    (∀ C D : BuildingChambers A (modelChamber W v₀), η ∈ C.1 → (η ∈ D.1 ↔ δ C D ∈ WJ)) ∧
    (∀ (w₀ wJ : W),
      (∀ w : W, cs.length w ≤ cs.length w₀) →
      wJ ∈ WJ → (∀ w ∈ WJ, cs.length w ≤ cs.length wJ) →
      ∀ D₁ : BuildingChambers A (modelChamber W v₀), η ∈ D₁.1 →
        ∃ D₁' : BuildingChambers A (modelChamber W v₀), η' ∈ D₁'.1 ∧
          cs.length (δ D₁' D₁) + cs.length wJ = cs.length w₀ ∧
          ∀ D₂ : BuildingChambers A (modelChamber W v₀), η ∈ D₂.1 →
            cs.length (δ D₁' D₂) = cs.length (δ D₁' D₁) + cs.length (δ D₁ D₂))
  hopp_apt : ∀ (w₀ : W), (∀ w : W, cs.length w ≤ cs.length w₀) →
    ∀ D₁' D₂ : BuildingChambers A (modelChamber W v₀), δ D₁' D₂ = w₀ →
      ∃ ι ∈ A, D₁'.1 ⊆ Set.range ι ∧ D₂.1 ⊆ Set.range ι ∧
        ∀ C : BuildingChambers A (modelChamber W v₀),
          cs.length (δ D₁' C) + cs.length (δ C D₂) = cs.length w₀ →
          C.1 ⊆ Set.range ι

/-- Nonemptiness of `FullWeylData` from `SphericalBuildingWeylTheoryFull` (avoids nested `Classical.choose` blowup). -/
lemma nonempty_fullWeylData {Z : Type*} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)}
    (hA : IsKleinerLeebThickAtlas dZ W A)
    (hfull : SphericalBuildingWeylTheoryFull Z dZ) :
    Nonempty (FullWeylData dZ W A) := by
  obtain ⟨v₀, hv₀, t, op, M, cs, n, u, θ, δ,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ := hfull d W A hA
  exact ⟨{
    hA := hA
    v₀ := v₀
    hv₀ := hv₀
    t := t
    op := op
    M := M
    cs := cs
    n := n
    u := u
    θ := θ
    δ := δ
    ht_reg := h1
    hΔ_acute := h2
    hop_inv := h3
    hop_iso := h4
    ht_max := h5
    hAut_fin := h6
    hθ_lip := h7
    hθ_orb := h8
    hθ_chart := h9
    hθ_anti := h10
    hCh_uniq := h11
    hWD1 := h12
    hWD2a := h13
    hWD2b := h14
    hWD3 := h15
    hthick := h16
    hpanel := h17
    hface := h18
    hopp := h19
    hant := h20
    hrigid := h21
    hn_li := h22
    hn_wall := h23
    hsimple_refl := h24
    hΔ_iff := h25
    hu_orth := h26
    hu_pos := h27
    hStab := h28
    hres_proj := h29
    hopp_apt := h30
  }⟩

/-- Unpack `SphericalBuildingWeylTheoryFull` into a `FullWeylData` bundle. -/
noncomputable def FullWeylData.ofFull {Z : Type*} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)}
    (hA : IsKleinerLeebThickAtlas dZ W A)
    (hfull : SphericalBuildingWeylTheoryFull Z dZ) : FullWeylData dZ W A :=
  Classical.choice (nonempty_fullWeylData hA hfull)

/-- Convert a `FullWeylData` on `(GeodesicRay o, titsAngle)` directly into `BuildingData`,
preserving `d`, `W`, `A`, `v₀`, `t`, `op`, `M`, `cs`, `θ`, `δ` definitionally. -/
def FullWeylData.toBuildingData {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → GeodesicRay o)}
    (F : FullWeylData titsAngle W A) : Building.BuildingData hcat hiso o where
  d := d
  W := W
  A := A
  hA := F.hA
  v₀ := F.v₀
  hv₀ := F.hv₀
  t := F.t
  op := F.op
  M := F.M
  cs := F.cs
  θ := F.θ
  δ := F.δ
  ht_reg := F.ht_reg
  hΔ_acute := F.hΔ_acute
  hop_inv := F.hop_inv
  hop_iso := F.hop_iso
  ht_max := F.ht_max
  hAut_fin := F.hAut_fin
  hθ_lip := F.hθ_lip
  hθ_orb := F.hθ_orb
  hθ_chart := F.hθ_chart
  hθ_anti := F.hθ_anti
  hCh_uniq := F.hCh_uniq
  hWD1 := F.hWD1
  hWD2a := F.hWD2a
  hWD2b := F.hWD2b
  hWD3 := F.hWD3
  hthick := F.hthick
  hpanel := F.hpanel
  hface := F.hface
  hopp := F.hopp
  hant := F.hant
  hrigid := F.hrigid

/-- Construct `Building.BuildingData` directly from a Kleiner–Leeb thick atlas and
`SphericalBuildingWeylTheoryFull`, unlocking `B.G0`, `B.G0_normal`, `B.G0_finiteIndex`,
`B.lemma_3_1_1 : Continuous B.θ`, `B.finite_angles_of_types`, etc. -/
noncomputable def buildingData_of_full {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → GeodesicRay o)}
    (hA : IsKleinerLeebThickAtlas titsAngle W A)
    (hfull : SphericalBuildingWeylTheoryFull (GeodesicRay o) titsAngle) :
    Building.BuildingData hcat hiso o :=
  (FullWeylData.ofFull hA hfull).toBuildingData hcat hiso o

namespace FullWeylData

variable {Z : Type*} {dZ : Z → Z → ℝ} {d : ℕ}
variable {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
variable {A : Set (SphereVec d → Z)} (F : FullWeylData dZ W A)

abbrev Δ := modelChamber W F.v₀
abbrev Ch := BuildingChambers A F.Δ

lemma isWeylBuilding : IsWeylBuilding F.cs F.δ where
  dist_eq_one_iff := F.hWD1
  dist_step_right := fun h => F.hWD2a _ _ _ _ h
  dist_step_right_of_not_isRightDescent := fun hnd h => F.hWD2b _ _ _ _ hnd h
  exists_step_right := F.hWD3

lemma isThickWeylBuilding : IsThickWeylBuilding F.cs F.δ := F.hthick

include F in
lemma finite_W : Finite W := F.hA.2.1.1

lemma nonempty_Ch : Nonempty F.Ch := by
  obtain ⟨ι, hι⟩ := F.hA.2.2.1
  exact ⟨⟨ι '' F.Δ, ι, hι, rfl⟩⟩

include F in
lemma dist_self (x : Z) : dZ x x = 0 := by
  obtain ⟨ι, hι, ⟨u, rfl⟩, _⟩ := F.hA.2.2.2.2.2.2.1 x x
  rw [F.hA.2.2.2.1 ι hι u u, (sphereDist_eq_zero_iff u u).mpr rfl]

include F in
lemma dist_symm (x y : Z) : dZ x y = dZ y x := by
  obtain ⟨ι, hι, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := F.hA.2.2.2.2.2.2.1 x y
  rw [F.hA.2.2.2.1 ι hι u v, F.hA.2.2.2.1 ι hι v u, sphereDist_symm]

include F in
lemma chart_injective {ι} (hι : ι ∈ A) : Function.Injective ι := by
  intro x y hxy
  have h0 : sphereDist x y = 0 := by
    rw [← F.hA.2.2.2.1 ι hι x y, hxy, F.dist_self]
  exact (sphereDist_eq_zero_iff x y).mp h0

lemma u_mem_Δ (a : Fin d) : F.u a ∈ F.Δ := by
  rw [F.hΔ_iff]
  intro b
  by_cases h : a = b
  · subst h; exact (F.hu_pos a).le
  · rw [F.hu_orth a b h]

lemma span_n_eq_top : Submodule.span ℝ (Set.range fun a : Fin d => (F.n a).1) = ⊤ := by
  have : Nonempty (Fin d) := ⟨⟨0, by have := F.hA.1; omega⟩⟩
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp
  have hb := (basisOfLinearIndependentOfCardEqFinrank F.hn_li hcard).span_eq
  rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at hb

lemma eq_zero_of_inner_n_eq_zero {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ b : Fin d, inner ℝ x (F.n b).1 = 0) : x = 0 := by
  have horth : ∀ y : EuclideanSpace ℝ (Fin d), inner ℝ x y = 0 := by
    intro y
    have hy : y ∈ Submodule.span ℝ (Set.range fun a : Fin d => (F.n a).1) := by
      rw [F.span_n_eq_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, rfl⟩; exact hx b
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
  have h0 : inner ℝ x x = 0 := horth x
  exact inner_self_eq_zero.mp h0

/-- Dual basis expansion of any vector `x ∈ ℝ^d` in the dual vertices `F.u`. -/
lemma dual_basis_expand (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ b : Fin d, (inner ℝ x (F.n b).1 / inner ℝ (F.u b).1 (F.n b).1) • (F.u b).1 := by
  refine sub_eq_zero.mp (F.eq_zero_of_inner_n_eq_zero fun k => ?_)
  rw [inner_sub_left, sum_inner]
  have hterm : ∀ b : Fin d,
      inner ℝ ((inner ℝ x (F.n b).1 / inner ℝ (F.u b).1 (F.n b).1) • (F.u b).1) (F.n k).1 =
        if b = k then inner ℝ x (F.n k).1 else 0 := by
    intro b
    rw [inner_smul_left, RCLike.conj_to_real]
    by_cases hbk : b = k
    · subst hbk
      simp only [↓reduceIte]
      exact div_mul_cancel₀ _ (F.hu_pos b).ne'
    · simp only [hbk, ↓reduceIte, F.hu_orth b k hbk, mul_zero]
  simp_rw [hterm]
  simp

/-- Two elements of `F.Δ` in the same `W`-orbit are equal (by `t`-maximality). -/
lemma eq_of_mem_Δ_of_orbit {x y : F.Δ} {w : W} (hw : applyOrth w.1 x.1 = y.1) : x = y := by
  have h1 : inner ℝ F.t.1.1 y.1.1 ≤ inner ℝ F.t.1.1 x.1.1 := by
    have := (F.ht_max w x).1; rwa [hw] at this
  have hw_inv : applyOrth (w⁻¹ : W).1 y.1 = x.1 := by
    apply Subtype.ext
    change w.1.symm y.1.1 = x.1.1
    rw [← congrArg Subtype.val hw]
    exact w.1.symm_apply_apply x.1.1
  have h2 : inner ℝ F.t.1.1 x.1.1 ≤ inner ℝ F.t.1.1 y.1.1 := by
    have := (F.ht_max w⁻¹ y).1; rwa [hw_inv] at this
  have heq : inner ℝ F.t.1.1 (applyOrth w.1 x.1).1 = inner ℝ F.t.1.1 x.1.1 := by
    rw [hw]; exact le_antisymm h1 h2
  have hfix := (F.ht_max w x).2 heq
  exact Subtype.ext (hfix.symm.trans hw)

end FullWeylData

/-- Transport a Kleiner–Leeb thick spherical building atlas along an isometric bijection. -/
theorem isKleinerLeebThickAtlas_transport {Z₁ Z₂ : Type*}
    {dZ₁ : Z₁ → Z₁ → ℝ} {dZ₂ : Z₂ → Z₂ → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z₁)}
    (hA : IsKleinerLeebThickAtlas dZ₁ W A)
    (e : Z₁ ≃ Z₂) (he : ∀ x y : Z₁, dZ₂ (e x) (e y) = dZ₁ x y) :
    IsKleinerLeebThickAtlas dZ₂ W ((fun ι => e ∘ ι) '' A) := by
  rcases hA with ⟨hd, hW, hAne, hiso, hSB0, hSB2, hSB1, hthick, htri⟩
  refine ⟨hd, hW, hAne.image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ι, hι, rfl⟩ u v
    exact (he (ι u) (ι v)).trans (hiso ι hι u v)
  · rintro _ ⟨ι, hι, rfl⟩ w hw
    exact ⟨fun u => ι (applyOrth w u), hSB0 ι hι w hw, rfl⟩
  · rintro _ ⟨ι₁, hι₁, rfl⟩ _ ⟨ι₂, hι₂, rfl⟩
    obtain ⟨hconv, w, hw, htrans⟩ := hSB2 ι₁ hι₁ ι₂ hι₂
    have hpre : (e ∘ ι₁) ⁻¹' Set.range (e ∘ ι₂) = ι₁ ⁻¹' Set.range ι₂ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨v, hv⟩; exact ⟨v, e.injective hv⟩
      · rintro ⟨v, hv⟩; exact ⟨v, congrArg e hv⟩
    refine ⟨hpre ▸ hconv, w, hw, fun u hu => ?_⟩
    have hu' : ι₁ u ∈ Set.range ι₂ := by
      rcases hu with ⟨v, hv⟩; exact ⟨v, e.injective hv⟩
    exact congrArg e (htrans u hu')
  · intro x y
    obtain ⟨ι, hι, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hSB1 (e.symm x) (e.symm y)
    refine ⟨e ∘ ι, ⟨ι, hι, rfl⟩, ⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · simp [hu]
    · simp [hv]
  · rintro _ ⟨ι, hι, rfl⟩ v₀ hv₀ α hα
    dsimp only
    intro hwall
    obtain ⟨ι₁, hι₁, ι₂, hι₂, ι₃, hι₃, h1, h2, h3, h12, h13, h23⟩ :=
      hthick ι hι v₀ hv₀ α hα hwall
    refine ⟨e ∘ ι₁, ⟨ι₁, hι₁, rfl⟩, e ∘ ι₂, ⟨ι₂, hι₂, rfl⟩, e ∘ ι₃, ⟨ι₃, hι₃, rfl⟩, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [Set.image_comp, Set.image_comp]; exact Set.image_mono h1
    · rw [Set.image_comp, Set.image_comp]; exact Set.image_mono h2
    · rw [Set.image_comp, Set.image_comp]; exact Set.image_mono h3
    · intro h; rw [Set.image_comp, Set.image_comp] at h
      exact h12 (Set.image_injective.mpr e.injective h)
    · intro h; rw [Set.image_comp, Set.image_comp] at h
      exact h13 (Set.image_injective.mpr e.injective h)
    · intro h; rw [Set.image_comp, Set.image_comp] at h
      exact h23 (Set.image_injective.mpr e.injective h)
  · intro x y z
    have hxy : dZ₂ x y = dZ₁ (e.symm x) (e.symm y) := by simpa using he (e.symm x) (e.symm y)
    have hyz : dZ₂ y z = dZ₁ (e.symm y) (e.symm z) := by simpa using he (e.symm y) (e.symm z)
    have hxz : dZ₂ x z = dZ₁ (e.symm x) (e.symm z) := by simpa using he (e.symm x) (e.symm z)
    rw [hxy, hyz, hxz]
    exact htri (e.symm x) (e.symm y) (e.symm z)

/-- Conjugate a Kleiner–Leeb thick atlas by an ambient linear isometry equivalence `U : ℝ^d ≃ₗᵢ ℝ^d`. -/
lemma isKleinerLeebThickAtlas_conjOrth {Z : Type*} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)}
    (hA : IsKleinerLeebThickAtlas dZ W A)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    let W' : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      { carrier := {w' | ∃ w ∈ W, ∀ x, U (w' x) = w (U x)}
        one_mem' := ⟨1, W.one_mem, fun x => rfl⟩
        mul_mem' := by
          rintro a b ⟨wa, hwa, ha⟩ ⟨wb, hwb, hb⟩
          exact ⟨wa * wb, W.mul_mem hwa hwb, fun x => by
            change U (a (b x)) = wa (wb (U x)); rw [ha, hb]⟩
        inv_mem' := by
          rintro a ⟨wa, hwa, ha⟩
          refine ⟨wa⁻¹, W.inv_mem hwa, fun x => ?_⟩
          apply wa.injective
          change wa (U (a.symm x)) = wa (wa.symm (U x))
          rw [← ha (a.symm x), a.apply_symm_apply, wa.apply_symm_apply] }
    IsKleinerLeebThickAtlas dZ W' ((fun ι => fun x => ι (applyOrth U x)) '' A) := by
  intro W'
  rcases hA with ⟨hd, ⟨hWfin, hWgen, hWfix⟩, hAne, hiso, hSB0, hSB2, hSB1, hthick, htri⟩
  have hconj_mem : ∀ w ∈ W, (U⁻¹ * w * U) ∈ W' := fun w hw =>
    ⟨w, hw, fun x => by
      change U (U.symm (w (U x))) = w (U x)
      exact U.apply_symm_apply _⟩
  have hconj_eq : ∀ w' ∈ W', ∃ w ∈ W, w' = U⁻¹ * w * U := by
    rintro w' ⟨w, hw, h⟩
    refine ⟨w, hw, LinearIsometryEquiv.ext fun x => ?_⟩
    apply U.injective
    change U (w' x) = U (U.symm (w (U x)))
    rw [h x, U.apply_symm_apply]
  have hwall_iff : ∀ α : EuclideanSpace ℝ (Fin d), IsWallNormal W' α ↔ IsWallNormal W (U α) := by
    intro α
    constructor
    · rintro ⟨hα, r', hr', hrefl⟩
      obtain ⟨r, hr, hr_eq⟩ := hr'
      refine ⟨fun h0 => hα (U.injective (by simpa using h0)), r, hr, fun v => ?_⟩
      have h1 := hr_eq (U.symm v)
      simp only [LinearIsometryEquiv.apply_symm_apply] at h1
      rw [← h1, hrefl (U.symm v), map_sub, map_smul, U.apply_symm_apply, U.norm_map]
      have hinner : inner ℝ (U.symm v) α = inner ℝ v (U α) := by
        simpa [U.apply_symm_apply] using (U.inner_map_map (U.symm v) α).symm
      rw [hinner]
    · rintro ⟨hα, r, hr, hrefl⟩
      refine ⟨fun h0 => hα (by rw [h0, map_zero]), U⁻¹ * r * U, hconj_mem r hr, fun v => ?_⟩
      change U.symm (r (U v)) = _
      rw [hrefl (U v), map_sub, map_smul, U.symm_apply_apply, U.symm_apply_apply, U.norm_map,
        U.inner_map_map]
  have hW'_fin : Finite W' := by
    let f : W' → W := fun w' => ⟨U * w'.1 * U⁻¹, by
      obtain ⟨w, hw, h⟩ := w'.2
      have : U * w'.1 * U⁻¹ = w := LinearIsometryEquiv.ext fun x => by
        change U (w'.1 (U.symm x)) = w x
        rw [h (U.symm x), U.apply_symm_apply]
      rwa [this]⟩
    refine Finite.of_injective f fun a b hab => Subtype.ext (LinearIsometryEquiv.ext fun x => ?_)
    have h1 := congrArg (fun g : W => g.1 (U x)) hab
    change U (a.1 (U.symm (U x))) = U (b.1 (U.symm (U x))) at h1
    rw [U.symm_apply_apply] at h1
    exact U.injective h1
  have hW'_gen : W' = Subgroup.closure {r | r ∈ W' ∧ IsOrthoReflection r} := by
    refine le_antisymm ?_ ((Subgroup.closure_le W').mpr fun r hr => hr.1)
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := hconj_eq w' hw'
    have hw_cl : w ∈ Subgroup.closure {r | r ∈ W ∧ IsOrthoReflection r} := by rwa [← hWgen]
    refine Subgroup.closure_induction
      (p := fun g _ => (U⁻¹ * g * U) ∈ Subgroup.closure {r | r ∈ W' ∧ IsOrthoReflection r})
      ?_ ?_ ?_ ?_ hw_cl
    · rintro r ⟨hrW, α, hα, hrefl⟩
      refine Subgroup.subset_closure ⟨hconj_mem r hrW, U.symm α,
        fun h0 => hα (U.symm.injective (by simpa using h0)), fun v => ?_⟩
      change U.symm (r (U v)) = _
      rw [hrefl (U v), map_sub, map_smul, U.symm_apply_apply, U.symm.norm_map]
      have hin : inner ℝ (U v) α = inner ℝ v (U.symm α) := by
        simpa [U.apply_symm_apply] using U.inner_map_map v (U.symm α)
      rw [hin]
    · have h1 : U⁻¹ * (1 : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] _) * U = 1 := by group
      rw [h1]; exact Subgroup.one_mem _
    · intro a b _ _ ha hb
      have hmul : U⁻¹ * (a * b) * U = (U⁻¹ * a * U) * (U⁻¹ * b * U) := by group
      rw [hmul]; exact Subgroup.mul_mem _ ha hb
    · intro a _ ha
      have hinv : U⁻¹ * a⁻¹ * U = (U⁻¹ * a * U)⁻¹ := by group
      rw [hinv]; exact Subgroup.inv_mem _ ha
  have hW'_fix : ∀ v : EuclideanSpace ℝ (Fin d), (∀ w' ∈ W', w' v = v) → v = 0 := by
    intro v hv
    have hUv : U v = 0 := hWfix (U v) fun w hw => by
      have h1 := hv _ (hconj_mem w hw)
      have h2 := congrArg U h1
      change U (U.symm (w (U v))) = U v at h2
      rwa [U.apply_symm_apply] at h2
    exact U.injective (by simpa using hUv)
  refine ⟨hd, ⟨hW'_fin, hW'_gen, hW'_fix⟩, hAne.image _, ?_, ?_, ?_, ?_, ?_, htri⟩
  · rintro _ ⟨ι, hι, rfl⟩ u v
    rw [hiso ι hι, sphereDist_applyOrth]
  · rintro _ ⟨ι, hι, rfl⟩ w' ⟨w, hw, hw_eq⟩
    refine ⟨fun x => ι (applyOrth w x), hSB0 ι hι w hw, ?_⟩
    funext x
    change ι (applyOrth w (applyOrth U x)) = ι (applyOrth U (applyOrth w' x))
    congr 1; apply Subtype.ext; exact (hw_eq x.1).symm
  · rintro _ ⟨ι₁, hι₁, rfl⟩ _ ⟨ι₂, hι₂, rfl⟩
    obtain ⟨hconv, w, hw, htrans⟩ := hSB2 ι₁ hι₁ ι₂ hι₂
    have hpre : (fun x => ι₁ (applyOrth U x)) ⁻¹' Set.range (fun x => ι₂ (applyOrth U x)) =
        applyOrth U ⁻¹' (ι₁ ⁻¹' Set.range ι₂) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨v, hv⟩; exact ⟨applyOrth U v, hv⟩
      · rintro ⟨v, hv⟩; exact ⟨applyOrth U.symm v, by simpa [applyOrth] using hv⟩
    refine ⟨?_, U⁻¹ * w * U, hconj_mem w hw, fun u hu => ?_⟩
    · rw [hpre]
      intro a ha b hb hne t ht x ⟨c, hc, hx⟩
      apply hconv (applyOrth U a) ha (applyOrth U b) hb
        (fun h0 => hne (U.injective (by simpa [applyOrth, map_add] using h0))) t ht
        (applyOrth U x) ⟨c, hc, by simp [applyOrth, hx]⟩
    · have hu' : ι₁ (applyOrth U u) ∈ Set.range ι₂ := by
        rcases hu with ⟨v, hv⟩; exact ⟨applyOrth U v, hv⟩
      have h1 := htrans (applyOrth U u) hu'
      have heq : applyOrth U (applyOrth (U⁻¹ * w * U) u) = applyOrth w (applyOrth U u) := by
        apply Subtype.ext
        change U (U.symm (w (U u.1))) = w (U u.1)
        exact U.apply_symm_apply _
      change ι₂ (applyOrth U (applyOrth (U⁻¹ * w * U) u)) = ι₁ (applyOrth U u)
      rw [heq]; exact h1
  · intro x y
    obtain ⟨ι, hι, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hSB1 x y
    exact ⟨fun z => ι (applyOrth U z), ⟨ι, hι, rfl⟩,
      ⟨applyOrth U.symm u, by simp [applyOrth]⟩, ⟨applyOrth U.symm v, by simp [applyOrth]⟩⟩
  · rintro _ ⟨ι, hι, rfl⟩ v₀ hv₀ α hα
    dsimp only
    intro hwall
    have hU_in : ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ (U x) y = inner ℝ x (U.symm y) := by
      intro x y; simpa [U.apply_symm_apply] using U.inner_map_map x (U.symm y)
    have hv₀' : IsRegularVec W (applyOrth U v₀) := fun β hβ => by
      have hβ' : IsWallNormal W' (U.symm β) := (hwall_iff (U.symm β)).mpr (by simpa using hβ)
      have := hv₀ (U.symm β) hβ'
      simpa [applyOrth, hU_in] using this
    have hα' : IsWallNormal W (U α) := (hwall_iff α).mp hα
    have hΔ_img : applyOrth U '' modelChamber W' v₀ = modelChamber W (applyOrth U v₀) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩ β hβ hpos
        have hβ' : IsWallNormal W' (U.symm β) := (hwall_iff (U.symm β)).mpr (by simpa using hβ)
        have hpos' : 0 ≤ inner ℝ v₀.1 (U.symm β) := by
          simpa [applyOrth, hU_in] using hpos
        simpa [applyOrth, hU_in] using hx (U.symm β) hβ' hpos'
      · intro hz
        refine ⟨applyOrth U.symm z, ?_, by apply Subtype.ext; simp [applyOrth]⟩
        intro β hβ hpos
        have hpos' : 0 ≤ inner ℝ (applyOrth U v₀).1 (U β) := by
          simpa [applyOrth, U.inner_map_map] using hpos
        have := hz (U β) ((hwall_iff β).mp hβ) hpos'
        have h2 : inner ℝ (U.symm z.1) β = inner ℝ z.1 (U β) := by
          simpa [U.apply_symm_apply] using (U.inner_map_map (U.symm z.1) β).symm
        simpa [applyOrth, h2] using this
    have hP_img : applyOrth U '' (modelChamber W' v₀ ∩ {u | inner ℝ u.1 α = 0}) =
        modelChamber W (applyOrth U v₀) ∩ {u | inner ℝ u.1 (U α) = 0} := by
      ext z
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨hΔ_img ▸ ⟨x, hx1, rfl⟩, by simpa [applyOrth, U.inner_map_map] using hx2⟩
      · rintro ⟨hz1, hz2⟩
        rw [← hΔ_img] at hz1
        rcases hz1 with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨hx, by simpa [applyOrth, U.inner_map_map] using hz2⟩, rfl⟩
    have hwall' : (∀ β, IsWallNormal W β →
        (∀ u ∈ modelChamber W (applyOrth U v₀) ∩ {u | inner ℝ u.1 (U α) = 0}, inner ℝ u.1 β = 0) →
        ∃ c : ℝ, β = c • U α) ∨ d = 1 := by
      rcases hwall with hw | hd1
      · left
        intro β hβ hzero
        have hβ' : IsWallNormal W' (U.symm β) := (hwall_iff (U.symm β)).mpr (by simpa using hβ)
        obtain ⟨c, hc⟩ := hw (U.symm β) hβ' fun u hu => by
          have := hzero (applyOrth U u) (hP_img ▸ ⟨u, hu, rfl⟩)
          simpa [applyOrth, hU_in] using this
        exact ⟨c, by have := congrArg U hc; simpa using this⟩
      · exact Or.inr hd1
    obtain ⟨ι₁, hι₁, ι₂, hι₂, ι₃, hι₃, h1, h2, h3, h12, h13, h23⟩ :=
      hthick ι hι (applyOrth U v₀) hv₀' (U α) hα' hwall'
    have himg : ∀ (ψ : SphereVec d → Z) (S : Set (SphereVec d)),
        (fun x => ψ (applyOrth U x)) '' S = ψ '' (applyOrth U '' S) := fun ψ S => by
      rw [Set.image_image]
    refine ⟨fun x => ι₁ (applyOrth U x), ⟨ι₁, hι₁, rfl⟩,
            fun x => ι₂ (applyOrth U x), ⟨ι₂, hι₂, rfl⟩,
            fun x => ι₃ (applyOrth U x), ⟨ι₃, hι₃, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [himg, himg, hP_img, hΔ_img]; exact h1
    · rw [himg, himg, hP_img, hΔ_img]; exact h2
    · rw [himg, himg, hP_img, hΔ_img]; exact h3
    · rw [himg, himg, hΔ_img]; exact h12
    · rw [himg, himg, hΔ_img]; exact h13
    · rw [himg, himg, hΔ_img]; exact h23

/-- In a 0-dimensional spherical building (`d = 1`), any two distinct points lie at distance `π`. -/
theorem dist_eq_pi_of_dim_one {Z : Type*} {dZ : Z → Z → ℝ}
    {W : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))}
    {A : Set (SphereVec 1 → Z)}
    (hA : IsKleinerLeebThickAtlas dZ W A) :
    ∀ x y : Z, x ≠ y → dZ x y = Real.pi := by
  intro x y hxy
  obtain ⟨ι, hι, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hA.2.2.2.2.2.2.1 x y
  have huv : u ≠ v := fun h => hxy (congrArg ι h)
  have hnorm1 : ∀ z : SphereVec 1, z.1 0 = 1 ∨ z.1 0 = -1 := by
    intro z
    have hsq : (z.1 0) ^ 2 = 1 := by
      have h2 : ‖z.1‖ ^ 2 = 1 := by rw [z.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] using h2
    exact sq_eq_one_iff.mp hsq
  have hneg : v.1 = -u.1 := by
    ext i
    fin_cases i
    rcases hnorm1 u with hu | hu <;> rcases hnorm1 v with hv | hv
    · exfalso; apply huv; ext j; fin_cases j; simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
    · exfalso; apply huv; ext j; fin_cases j; simp [hu, hv]
  rw [hA.2.2.2.1 ι hι u v, (sphereDist_eq_pi_iff u v).mpr hneg]

/-- Specialization of `dist_eq_pi_of_dim_one` to `(GeodesicRay o, titsAngle)`. -/
theorem titsAngle_eq_pi_of_dim_one {Y : Type*} [MetricSpace Y] {o : Y}
    {W : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))}
    {A : Set (SphereVec 1 → GeodesicRay o)}
    (hA : IsKleinerLeebThickAtlas titsAngle W A) :
    ∀ x y : GeodesicRay o, x ≠ y → titsAngle x y = Real.pi :=
  dist_eq_pi_of_dim_one hA

end FullWeylAndTransport

/-! ### 2. Weyl-Building Chamber Extension and Fixed Vertex Lemma -/

section FixedVertex

/-- In any Weyl-distance building, if `ℓ(δ(C₀, C₁) * v) = ℓ(δ(C₀, C₁)) + ℓ(v)`, then there exists
a chamber `D` with `δ(C₁, D) = v` and `δ(C₀, D) = δ(C₀, C₁) * v`. -/
lemma exists_chamber_mul_of_length_add {B W C : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (δ : C → C → W) [IsWeylBuilding cs δ]
    (C₀ C₁ : C) (v : W)
    (hadd : cs.length (δ C₀ C₁ * v) = cs.length (δ C₀ C₁) + cs.length v) :
    ∃ D : C, δ C₁ D = v ∧ δ C₀ D = δ C₀ C₁ * v := by
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced v
  induction ω using List.reverseRecOn with
  | nil =>
    exact ⟨C₁, dist_self cs δ C₁, by simp⟩
  | append_singleton ω i ih =>
    have hred' : cs.IsReduced ω := by simpa using hred.take ω.length
    have hlen_ωi : cs.length (cs.wordProd (ω ++ [i])) = cs.length (cs.wordProd ω) + 1 := by
      rw [hred.eq, hred'.eq, List.length_append, List.length_singleton]
    have hadd' : cs.length (δ C₀ C₁ * cs.wordProd ω) =
        cs.length (δ C₀ C₁) + cs.length (cs.wordProd ω) := by
      have hle1 : cs.length (δ C₀ C₁ * cs.wordProd ω) ≤
          cs.length (δ C₀ C₁) + cs.length (cs.wordProd ω) := cs.length_mul_le _ _
      have hle2 : cs.length (δ C₀ C₁ * cs.wordProd (ω ++ [i])) ≤
          cs.length (δ C₀ C₁ * cs.wordProd ω) + 1 := by
        rw [cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc]
        simpa [cs.length_simple] using cs.length_mul_le (δ C₀ C₁ * cs.wordProd ω) (cs.simple i)
      omega
    obtain ⟨E, hC₁E, hC₀E⟩ := ih hred' hadd'
    obtain ⟨D, hED, hC₀D⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) C₀ E i
    have hnot_desc : ¬ cs.IsRightDescent (δ C₁ E) i := by
      rw [hC₁E, cs.not_isRightDescent_iff]
      simpa [cs.wordProd_append, cs.wordProd_singleton] using hlen_ωi
    have hC₁D : δ C₁ D = cs.wordProd (ω ++ [i]) := by
      rw [IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnot_desc hED,
        hC₁E, cs.wordProd_append, cs.wordProd_singleton]
    exact ⟨D, hC₁D, by rw [hC₀D, hC₀E, mul_assoc, ← cs.wordProd_singleton, ← cs.wordProd_append]⟩

/-- Any two chambers in a `FullWeylData` building lie in a common apartment. -/
lemma exists_apartment_of_two_chambers {Z : Type*} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (F : FullWeylData dZ W A)
    (C₀ C₁ : F.Ch) :
    ∃ ι ∈ A, C₀.1 ⊆ Set.range ι ∧ C₁.1 ⊆ Set.range ι := by
  have : IsWeylBuilding F.cs F.δ := F.isWeylBuilding
  have : Finite W := F.finite_W
  have : Nonempty F.Ch := F.nonempty_Ch
  obtain ⟨w₀, hw₀, _⟩ := existsUnique_longest F.cs F.δ F.isThickWeylBuilding
  let v : W := (F.δ C₀ C₁)⁻¹ * w₀
  have hadd : F.cs.length (F.δ C₀ C₁ * v) = F.cs.length (F.δ C₀ C₁) + F.cs.length v := by
    have h1 := length_add_inv_mul_longest F.cs F.δ F.isThickWeylBuilding hw₀ (F.δ C₀ C₁)
    dsimp [v]
    rw [mul_inv_cancel_left]
    exact h1.symm
  obtain ⟨D, hC₁D, hC₀D⟩ := exists_chamber_mul_of_length_add F.cs F.δ C₀ C₁ v hadd
  have hC₀D' : F.δ C₀ D = w₀ := by
    rw [hC₀D]; dsimp [v]; exact mul_inv_cancel_left _ _
  obtain ⟨ι, hι, hC₀sub, _, hgal⟩ := F.hopp_apt w₀ hw₀ C₀ D hC₀D'
  have hC₁sub : C₁.1 ⊆ Set.range ι := hgal C₁ (by
    rw [hC₁D]; exact length_add_inv_mul_longest F.cs F.δ F.isThickWeylBuilding hw₀ (F.δ C₀ C₁))
  exact ⟨ι, hι, hC₀sub, hC₁sub⟩

/-- **Fixed vertex of a fixed point:** Given any point `c : Z` in a thick spherical building,
there exist `a : Fin d`, `ι ∈ A`, and a vertex `v = ι (F.u a)` (hence `F.θ v = ⟨F.u a, ...⟩`)
such that EVERY isometry `φ : Z ≃ Z` preserving `dZ` and `F.θ` and fixing `c` also fixes `v`. -/
theorem exists_fixed_vertex_of_fixed_point {Z : Type*} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (F : FullWeylData dZ W A) (c : Z) :
    ∃ (a : Fin d) (ι : SphereVec d → Z) (_hι : ι ∈ A),
      let v := ι (F.u a)
      F.θ v = ⟨F.u a, F.u_mem_Δ a⟩ ∧
      ∀ φ : Z ≃ Z, (∀ x y : Z, dZ (φ x) (φ y) = dZ x y) →
        (∀ x : Z, F.θ (φ x) = F.θ x) → φ c = c → φ v = v := by
  let s : F.Δ := F.θ c
  have hs_nn : ∀ b : Fin d, 0 ≤ inner ℝ s.1.1 (F.n b).1 := (F.hΔ_iff s.1).mp s.2
  have hex_a : ∃ a : Fin d, 0 < inner ℝ s.1.1 (F.n a).1 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ b : Fin d, inner ℝ s.1.1 (F.n b).1 = 0 :=
      fun b => le_antisymm (hall b) (hs_nn b)
    have hs0 : s.1.1 = 0 := F.eq_zero_of_inner_n_eq_zero hzero
    have h1 := s.1.2
    rw [hs0, norm_zero] at h1
    norm_num at h1
  obtain ⟨a, ha_pos⟩ := hex_a
  -- Find a chart `ι ∈ A` with `ι s.1 = c`.
  obtain ⟨ι', hι', ⟨x₀, hx₀⟩, _⟩ := F.hA.2.2.2.2.2.2.1 c c
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := F.hθ_orb ι' hι' x₀
  rw [hx₀] at hw₀_eq
  let ι : SphereVec d → Z := fun x => ι' (applyOrth w₀⁻¹ x)
  have hι : ι ∈ A := F.hA.2.2.2.2.1 ι' hι' w₀⁻¹ (W.inv_mem hw₀)
  have hι_s : ι s.1 = c := by
    dsimp [ι]
    have h1 : applyOrth w₀⁻¹ s.1 = x₀ := by
      apply Subtype.ext; change w₀.symm s.1.1 = x₀.1
      rw [show s.1.1 = w₀ x₀.1 from congrArg Subtype.val hw₀_eq]
      simp
    rw [h1, hx₀]
  refine ⟨a, ι, hι, F.hθ_chart ι hι ⟨F.u a, F.u_mem_Δ a⟩, ?_⟩
  intro φ hφ_iso hφ_θ hφ_c
  let C₀ : F.Ch := ⟨ι '' F.Δ, ι, hι, rfl⟩
  have hC₁_mem : φ '' C₀.1 ∈ F.Ch := (F.hrigid φ hφ_iso).1 C₀
  let C₁ : F.Ch := ⟨φ '' C₀.1, hC₁_mem⟩
  obtain ⟨ι₂, hι₂, hC₁_eq⟩ := hC₁_mem
  have hφ_chart : ∀ x : F.Δ, φ (ι x.1) = ι₂ x.1 := by
    intro x
    have hmem : φ (ι x.1) ∈ ι₂ '' F.Δ := by
      rw [← hC₁_eq]; exact ⟨ι x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
    rcases hmem with ⟨y, hy, hy_eq⟩
    have hθy : (⟨y, hy⟩ : F.Δ) = x := by
      rw [← F.hθ_chart ι₂ hι₂ ⟨y, hy⟩, hy_eq, hφ_θ, F.hθ_chart ι hι x]
    rw [← hy_eq, congrArg (fun z : F.Δ => ι₂ z.1) hθy]
  -- Find an apartment `ι₃' ∈ A` containing both `C₀` and `C₁`.
  obtain ⟨ι₃', hι₃', hC₀_sub, hC₁_sub⟩ := exists_apartment_of_two_chambers F C₀ C₁
  obtain ⟨_, w₁, hw₁, htrans₁⟩ := F.hA.2.2.2.2.2.1 ι hι ι₃' hι₃'
  let ι₃ : SphereVec d → Z := fun x => ι₃' (applyOrth w₁ x)
  have hι₃ : ι₃ ∈ A := F.hA.2.2.2.2.1 ι₃' hι₃' w₁ hw₁
  have hι₃_eq : ∀ x ∈ F.Δ, ι₃ x = ι x := fun x hx =>
    htrans₁ x (hC₀_sub ⟨x, hx, rfl⟩)
  have hC₁_sub₃ : ι₂ '' F.Δ ⊆ Set.range ι₃ := by
    rw [← hC₁_eq]
    intro z hz
    obtain ⟨y, rfl⟩ := hC₁_sub hz
    exact ⟨applyOrth w₁⁻¹ y, by simp [ι₃, applyOrth]⟩
  obtain ⟨_, w', hw', htrans₂⟩ := F.hA.2.2.2.2.2.1 ι₂ hι₂ ι₃ hι₃
  have hι₃_eq₂ : ∀ x ∈ F.Δ, ι₃ (applyOrth w' x) = ι₂ x := fun x hx =>
    htrans₂ x (hC₁_sub₃ ⟨x, hx, rfl⟩)
  -- At `x = s.1`: `ι₃ (applyOrth w' s.1) = c = ι₃ s.1`, so `w' s.1 = s.1`.
  have hw'_fix_s : applyOrth w' s.1 = s.1 := by
    apply F.chart_injective hι₃
    rw [hι₃_eq₂ s.1 s.2, ← hφ_chart s, hι_s, hφ_c, ← hι_s, hι₃_eq s.1 s.2]
  -- Expand `s.1.1 = ∑ b, λ b • (F.u b).1` and apply `inner ℝ F.t.1.1 _`.
  let lam : Fin d → ℝ := fun b => inner ℝ s.1.1 (F.n b).1 / inner ℝ (F.u b).1 (F.n b).1
  have hlam_nn : ∀ b : Fin d, 0 ≤ lam b := fun b => div_nonneg (hs_nn b) (F.hu_pos b).le
  have hlam_a : 0 < lam a := div_pos ha_pos (F.hu_pos a)
  have hs_exp : s.1.1 = ∑ b : Fin d, lam b • (F.u b).1 := F.dual_basis_expand s.1.1
  have hws_eq : w' s.1.1 = s.1.1 := congrArg Subtype.val hw'_fix_s
  have hsum_eq : ∑ b : Fin d, lam b * inner ℝ F.t.1.1 (applyOrth w' (F.u b)).1 =
      ∑ b : Fin d, lam b * inner ℝ F.t.1.1 (F.u b).1 := by
    have hinner_eq : inner ℝ F.t.1.1 (w' s.1.1) = inner ℝ F.t.1.1 s.1.1 := by rw [hws_eq]
    conv_lhs at hinner_eq => rw [hs_exp, map_sum, inner_sum]
    conv_rhs at hinner_eq => rw [hs_exp, inner_sum]
    simpa [map_smul, inner_smul_right, applyOrth] using hinner_eq
  have hterm_le : ∀ b : Fin d,
      lam b * inner ℝ F.t.1.1 (applyOrth w' (F.u b)).1 ≤
      lam b * inner ℝ F.t.1.1 (F.u b).1 := fun b =>
    mul_le_mul_of_nonneg_left (F.ht_max ⟨w', hw'⟩ ⟨F.u b, F.u_mem_Δ b⟩).1 (hlam_nn b)
  have hterm_eq : ∀ b ∈ (Finset.univ : Finset (Fin d)),
      lam b * inner ℝ F.t.1.1 (applyOrth w' (F.u b)).1 =
      lam b * inner ℝ F.t.1.1 (F.u b).1 :=
    (Finset.sum_eq_sum_iff_of_le (fun b _ => hterm_le b)).mp hsum_eq
  have ha_inner : inner ℝ F.t.1.1 (applyOrth w' (F.u a)).1 = inner ℝ F.t.1.1 (F.u a).1 :=
    mul_left_cancel₀ hlam_a.ne' (hterm_eq a (Finset.mem_univ a))
  have hw'_fix_ua : applyOrth w' (F.u a) = F.u a :=
    (F.ht_max ⟨w', hw'⟩ ⟨F.u a, F.u_mem_Δ a⟩).2 ha_inner
  calc φ (ι (F.u a))
      = ι₂ (F.u a) := hφ_chart ⟨F.u a, F.u_mem_Δ a⟩
    _ = ι₃ (applyOrth w' (F.u a)) := (hι₃_eq₂ (F.u a) (F.u_mem_Δ a)).symm
    _ = ι₃ (F.u a) := by rw [hw'_fix_ua]
    _ = ι (F.u a) := hι₃_eq (F.u a) (F.u_mem_Δ a)

end FixedVertex

/-! ### 3. Linear Algebra Helpers and `lemma_equator_building` -/

section EquatorBuilding

/-- Lift a linear isometry `emb : ℝ^m →ₗᵢ ℝ^d` to the unit sphere `SphereVec m → SphereVec d`. -/
def embSphere {m d : ℕ}
    (emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : SphereVec m) : SphereVec d :=
  ⟨emb x.1, by simp [x.2]⟩

lemma sphereDist_embSphere {m d : ℕ}
    (emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x y : SphereVec m) :
    sphereDist (embSphere emb x) (embSphere emb y) = sphereDist x y := by
  simp [sphereDist, embSphere, emb.inner_map_map]

lemma embSphere_injective {m d : ℕ}
    (emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Function.Injective (embSphere emb) := fun _ _ h =>
  Subtype.ext (emb.injective (congrArg Subtype.val h))

/-- An orthogonal transformation of `ℝ^m` that fixes every vector orthogonal to a nonzero vector
`α` is either the identity or the orthogonal reflection across `α`. -/
lemma orth_fixing_hyperplane_eq_one_or_refl {m : ℕ}
    (w : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (α : EuclideanSpace ℝ (Fin m)) (hα : α ≠ 0)
    (hfix : ∀ y : EuclideanSpace ℝ (Fin m), inner ℝ y α = 0 → w y = y) :
    w = 1 ∨ ∀ v : EuclideanSpace ℝ (Fin m), w v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α := by
  have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  let α₀ : EuclideanSpace ℝ (Fin m) := ‖α‖⁻¹ • α
  have hα₀_norm : ‖α₀‖ = 1 := by
    dsimp [α₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hα₀_inner : inner ℝ α₀ α₀ = 1 := by
    rw [real_inner_self_eq_norm_sq, hα₀_norm, one_pow]
  let c : ℝ := inner ℝ (w α₀) α₀
  let z : EuclideanSpace ℝ (Fin m) := w α₀ - c • α₀
  have hz_orth_α₀ : inner ℝ z α₀ = 0 := by
    dsimp [z, c]; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hα₀_inner, mul_one,
      sub_self]
  have hz_orth : inner ℝ z α = 0 := by
    have hα_eq : α = ‖α‖ • α₀ := by
      dsimp [α₀]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    rw [hα_eq, inner_smul_right, hz_orth_α₀, mul_zero]
  have hw_z : w z = z := hfix z hz_orth
  have hz_zero : z = 0 := by
    have hzz : inner ℝ z z = 0 := by
      have h1 : inner ℝ (w α₀) z = inner ℝ α₀ z := by
        calc inner ℝ (w α₀) z = inner ℝ (w α₀) (w z) := by rw [hw_z]
          _ = inner ℝ α₀ z := w.inner_map_map α₀ z
      calc inner ℝ z z = inner ℝ (w α₀ - c • α₀) z := rfl
        _ = inner ℝ (w α₀) z - c * inner ℝ α₀ z := by
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        _ = inner ℝ α₀ z - c * inner ℝ α₀ z := by rw [h1]
        _ = 0 := by rw [real_inner_comm, hz_orth_α₀]; ring
    exact inner_self_eq_zero.mp hzz
  have hw_α₀ : w α₀ = c • α₀ := sub_eq_zero.mp hz_zero
  have hc_sq : c ^ 2 = 1 := by
    have h1 : ‖w α₀‖ = 1 := by rw [w.norm_map, hα₀_norm]
    rw [hw_α₀, norm_smul, hα₀_norm, mul_one, Real.norm_eq_abs] at h1
    nlinarith [sq_abs c]
  have hdecomp : ∀ v : EuclideanSpace ℝ (Fin m),
      w v = v - inner ℝ v α₀ • α₀ + (c * inner ℝ v α₀) • α₀ := by
    intro v
    let v_perp := v - inner ℝ v α₀ • α₀
    have hv_orth_α₀ : inner ℝ v_perp α₀ = 0 := by
      dsimp [v_perp]; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hα₀_inner, mul_one,
        sub_self]
    have hv_orth : inner ℝ v_perp α = 0 := by
      have hα_eq : α = ‖α‖ • α₀ := by
        dsimp [α₀]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [hα_eq, inner_smul_right, hv_orth_α₀, mul_zero]
    have hv_eq : v = v_perp + inner ℝ v α₀ • α₀ := by dsimp [v_perp]; abel
    conv_lhs => rw [hv_eq]
    rw [map_add, hfix v_perp hv_orth, map_smul, hw_α₀, smul_smul, mul_comm]
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
  · left
    ext v
    rw [hdecomp v, hc1, one_mul, sub_add_cancel]
    rfl
  · right
    intro v
    rw [hdecomp v, hcm1]
    have hterm : inner ℝ v α₀ • α₀ = (inner ℝ v α / ‖α‖ ^ 2) • α := by
      dsimp [α₀]
      rw [inner_smul_right, smul_smul]
      congr 1; field_simp
    have h2 : v - inner ℝ v α₀ • α₀ + (-1 * inner ℝ v α₀) • α₀ =
        v - (2 : ℝ) • (inner ℝ v α₀ • α₀) := by
      rw [neg_one_mul, neg_smul, two_smul]; abel
    rw [h2, hterm, smul_smul]
    congr 2; ring

/-- The linear isometry embedding `ℝ^{d-1} →ₗᵢ ℝ^d` induced by `e : (span {v})ᗮ ≃ₗᵢ ℝ^{d-1}`. -/
noncomputable def equatorEmb {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (e : (Submodule.span ℝ S)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Submodule.span ℝ S)ᗮ.subtypeₗᵢ.comp e.symm.toLinearIsometry

lemma equatorEmb_orth {d m : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (e : (Submodule.span ℝ S)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ S) (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (equatorEmb S e x) s = 0 := by
  have hmem : equatorEmb S e x ∈ (Submodule.span ℝ S)ᗮ := (e.symm x).2
  rw [real_inner_comm]
  exact hmem s (Submodule.subset_span hs)

lemma equatorEmb_e_apply {d m : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (e : (Submodule.span ℝ S)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (y : (Submodule.span ℝ S)ᗮ) :
    equatorEmb S e (e y) = y.1 := by
  simp [equatorEmb]

/-- Restrict any linear isometry equivalence `w : ℝ^d ≃ₗᵢ ℝ^d` fixing every vector in `S` to
an orthogonal transformation of `ℝ^m` via `e : (span S)ᗮ ≃ₗᵢ ℝ^m`. -/
noncomputable def restrictOrthFixing {d m : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (e : (Submodule.span ℝ S)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hw : ∀ s ∈ S, w s = s) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  let hw_span : ∀ u ∈ Submodule.span ℝ S, w u = u := fun u hu => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · exact hw
    · exact map_zero w
    · intro a b _ _ ha hb; rw [map_add, ha, hb]
    · intro c a _ ha; rw [map_smul, ha]
  let hw_orth : ∀ y : (Submodule.span ℝ S)ᗮ, w y.1 ∈ (Submodule.span ℝ S)ᗮ := fun y u hu => by
    rw [← hw_span u hu, w.inner_map_map]
    exact y.2 u hu
  let hw_symm_orth : ∀ y : (Submodule.span ℝ S)ᗮ, w.symm y.1 ∈ (Submodule.span ℝ S)ᗮ :=
    fun y u hu => by
      have hinv : w.symm u = u := by
        apply w.injective; rw [w.apply_symm_apply, hw_span u hu]
      rw [← hinv, w.symm.inner_map_map]
      exact y.2 u hu
  let w_sub : (Submodule.span ℝ S)ᗮ ≃ₗᵢ[ℝ] (Submodule.span ℝ S)ᗮ :=
    { toFun := fun y => ⟨w y.1, hw_orth y⟩
      invFun := fun y => ⟨w.symm y.1, hw_symm_orth y⟩
      left_inv := fun y => Subtype.ext (w.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (w.apply_symm_apply y.1)
      map_add' := fun a b => Subtype.ext (map_add w a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul w c a.1)
      norm_map' := fun y => w.norm_map y.1 }
  (e.symm.trans w_sub).trans e

lemma equatorEmb_restrictOrthFixing {d m : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (e : (Submodule.span ℝ S)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hw : ∀ s ∈ S, w s = s) (x : EuclideanSpace ℝ (Fin m)) :
    equatorEmb S e (restrictOrthFixing e w hw x) = w (equatorEmb S e x) := by
  simp [equatorEmb, restrictOrthFixing]; rfl

/-- The reflection group `W'` on the equator orthogonal to `v₀ ∈ S^{d-1}` (with embedding `emb`). -/
def equatorGroup {d m : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v : SphereVec d)
    (emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Subgroup (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) where
  carrier := {w' | ∃ w ∈ W, w v.1 = v.1 ∧ ∀ x, emb (w' x) = w (emb x)}
  one_mem' := ⟨1, W.one_mem, rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨wa, hwa, hva, ha⟩ ⟨wb, hwb, hvb, hb⟩
    exact ⟨wa * wb, W.mul_mem hwa hwb,
      by change wa (wb v.1) = v.1; rw [hvb, hva],
      fun x => by change emb (a (b x)) = wa (wb (emb x)); rw [ha, hb]⟩
  inv_mem' := by
    rintro a ⟨wa, hwa, hva, ha⟩
    refine ⟨wa⁻¹, W.inv_mem hwa, ?_, ?_⟩
    · apply wa.injective; change wa (wa.symm v.1) = wa v.1; rw [wa.apply_symm_apply, hva]
    · intro x; apply wa.injective
      change wa (emb (a.symm x)) = wa (wa.symm (emb x))
      rw [← ha (a.symm x), a.apply_symm_apply, wa.apply_symm_apply]

/-- The equator atlas `A'` of charts restricting `ι ∈ A` with `ι v = η`, `ι (-v) = η'`. -/
def equatorAtlas {Z : Type*} (dZ : Z → Z → ℝ) {d m : ℕ}
    (η η' : Z) (v : SphereVec d)
    (emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (A : Set (SphereVec d → Z)) :
    Set (SphereVec m → Subtype (BuildingLink dZ η η')) :=
  {ι' | ∃ ι ∈ A, ι v = η ∧ ι ⟨-v.1, by simp [v.2]⟩ = η' ∧
    ∀ x : SphereVec m, (ι' x).1 = ι (embSphere emb x)}

/-- Any chart `ι ∈ A` mapping `(v, -v) ↦ (η, η')` restricts to a chart in `equatorAtlas`. -/
def restrictChartToEquator {Z : Type*} {dZ : Z → Z → ℝ} {d m : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (hA : IsKleinerLeebThickAtlas dZ W A)
    {η η' : Z} {v : SphereVec d}
    {emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hemb_orth : ∀ x, inner ℝ (emb x) v.1 = 0)
    (ι : SphereVec d → Z) (hι : ι ∈ A)
    (hη : ι v = η) (hη' : ι ⟨-v.1, by simp [v.2]⟩ = η') :
    SphereVec m → Subtype (BuildingLink dZ η η') :=
  fun x => ⟨ι (embSphere emb x), by
    constructor
    · rw [← hη, hA.2.2.2.1 ι hι, sphereDist, real_inner_comm]; dsimp [embSphere]
      rw [hemb_orth x.1, Real.arccos_zero]
    · rw [← hη', hA.2.2.2.1 ι hι, sphereDist, inner_neg_left, real_inner_comm]; dsimp [embSphere]
      rw [hemb_orth x.1, neg_zero, Real.arccos_zero]⟩

lemma restrictChartToEquator_mem {Z : Type*} {dZ : Z → Z → ℝ} {d m : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (hA : IsKleinerLeebThickAtlas dZ W A)
    {η η' : Z} {v : SphereVec d}
    {emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hemb_orth : ∀ x, inner ℝ (emb x) v.1 = 0)
    (ι : SphereVec d → Z) (hι : ι ∈ A)
    (hη : ι v = η) (hη' : ι ⟨-v.1, by simp [v.2]⟩ = η') :
    restrictChartToEquator hA hemb_orth ι hι hη hη' ∈ equatorAtlas dZ η η' v emb A :=
  ⟨ι, hι, hη, hη', fun _ => rfl⟩

/-- **Geodesic uniqueness for positive orthants:** in any metric space `(Z, dZ)` with unique
geodesics of length `< π`, two isometric embeddings `σ₁, σ₂ : SphereVec r → Z` that agree on the
coordinate basis vectors `single a 1` agree on the entire nonnegative orthant `{x | ∀ a, 0 ≤ x.1 a}`. -/
theorem positive_orthant_eq_of_cat1_unique {Z : Type*} {dZ : Z → Z → ℝ}
    (h_uniq : ∀ (a b q₁ q₂ : Z) (r : ℝ),
      dZ a b < Real.pi → 0 ≤ r → r ≤ dZ a b →
      dZ a q₁ = r → dZ q₁ b = dZ a b - r →
      dZ a q₂ = r → dZ q₂ b = dZ a b - r → q₁ = q₂)
    {r : ℕ} (σ₁ σ₂ : SphereVec r → Z)
    (hσ₁ : ∀ x y, dZ (σ₁ x) (σ₁ y) = sphereDist x y)
    (hσ₂ : ∀ x y, dZ (σ₂ x) (σ₂ y) = sphereDist x y)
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
        · rw [hσ₁, hy_ek_dist]; linarith [Real.pi_pos]
        · rw [hσ₁, hy_ek_dist]; exact hθ_le_half
        · rw [hσ₁]
        · rw [hσ₁, hσ₁, hy_ek_dist, hx_ek_dist]
        · rw [hσ_y, hσ₂]
        · rw [hσ₁, hy_ek_dist, hσ_ek, hσ₂, hx_ek_dist]

/-- **Lemma `lem:equator_building` Part (1):** `W'` is a finite reflection group without nonzero
fixed vectors. -/
theorem lemma_equator_building_part1 {Z : Type*} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (F : FullWeylData dZ W A)
    (a : Fin d)
    (e : (Submodule.span ℝ {(F.u a).1})ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1))) :
    IsFiniteReflectionGroup (equatorGroup W (F.u a) (equatorEmb {(F.u a).1} e)) := by
  let emb := equatorEmb {(F.u a).1} e
  let W' := equatorGroup W (F.u a) emb
  have hS_fix : ∀ w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      w (F.u a).1 = (F.u a).1 → ∀ s ∈ ({(F.u a).1} : Set _), w s = s := by
    rintro w hw s rfl; exact hw
  have hnb_orth : ∀ b : Fin d, b ≠ a → (F.n b).1 ∈ (Submodule.span ℝ {(F.u a).1})ᗮ := by
    intro b hb
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact F.hu_orth a b (Ne.symm hb)
  have hsimple_fix : ∀ b : Fin d, b ≠ a → (F.cs.simple b).1 (F.u a).1 = (F.u a).1 := by
    intro b hb
    rw [F.hsimple_refl b, F.hu_orth a b (Ne.symm hb), mul_zero, zero_div, zero_smul, sub_zero]
  have hsimple_refl' : ∀ b : Fin d, ∀ hb : b ≠ a,
      let r' := restrictOrthFixing e (F.cs.simple b).1 (hS_fix _ (hsimple_fix b hb))
      r' ∈ W' ∧ IsOrthoReflection r' := by
    intro b hb r'
    have hr'_mem : r' ∈ W' :=
      ⟨(F.cs.simple b).1, (F.cs.simple b).2, hsimple_fix b hb,
        fun x => equatorEmb_restrictOrthFixing e _ _ x⟩
    let α' : EuclideanSpace ℝ (Fin (d - 1)) := e ⟨(F.n b).1, hnb_orth b hb⟩
    have hemb_α' : emb α' = (F.n b).1 := equatorEmb_e_apply e ⟨(F.n b).1, hnb_orth b hb⟩
    have hα'_ne : α' ≠ 0 := by
      intro h0
      have h1 : ‖(F.n b).1‖ = 0 := by rw [← hemb_α', h0, map_zero, norm_zero]
      rw [(F.n b).2] at h1; norm_num at h1
    refine ⟨hr'_mem, α', hα'_ne, fun x => ?_⟩
    apply emb.injective
    rw [equatorEmb_restrictOrthFixing, F.hsimple_refl b, map_sub, map_smul, hemb_α',
      ← hemb_α', emb.inner_map_map, emb.norm_map]
  -- (1a) `Finite W'`
  have hfin : Finite W' := by
    have : Finite W := F.finite_W
    let f : W' → W := fun w' => ⟨Classical.choose w'.2, (Classical.choose_spec w'.2).1⟩
    refine Finite.of_injective f fun x y hxy => Subtype.ext (LinearIsometryEquiv.ext fun v => ?_)
    have hw_eq : Classical.choose x.2 = Classical.choose y.2 := congrArg Subtype.val hxy
    have hx := (Classical.choose_spec x.2).2.2 v
    have hy := (Classical.choose_spec y.2).2.2 v
    rw [hw_eq] at hx
    exact emb.injective (hx.trans hy.symm)
  -- (1b) `W' = Subgroup.closure {r' | r' ∈ W' ∧ IsOrthoReflection r'}`
  have hgen : W' = Subgroup.closure {r' | r' ∈ W' ∧ IsOrthoReflection r'} := by
    refine le_antisymm ?_ ((Subgroup.closure_le W').mpr fun r hr => hr.1)
    intro w' hw'
    rcases hw' with ⟨w, hwW, hw_fix, hw_eq⟩
    have hw_cl : w ∈ Subgroup.closure (Subtype.val '' (F.cs.simple '' {b : Fin d | b ≠ a})) := by
      have hmem : w ∈ {g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] _ | g ∈ W ∧ g (F.u a).1 = (F.u a).1} :=
        ⟨hwW, hw_fix⟩
      rw [F.hStab a] at hmem
      exact hmem
    have hcl_fix : ∀ g ∈ Subgroup.closure (Subtype.val '' (F.cs.simple '' {b : Fin d | b ≠ a})),
        g (F.u a).1 = (F.u a).1 := fun g hg => by
      have hg' : g ∈ (Subgroup.closure (Subtype.val '' (F.cs.simple '' {b : Fin d | b ≠ a})) : Set _) := hg
      rw [← F.hStab a] at hg'
      exact hg'.2
    have hsub : ∀ g (hg : g ∈ Subgroup.closure (Subtype.val '' (F.cs.simple '' {b : Fin d | b ≠ a}))),
        restrictOrthFixing e g (hS_fix g (hcl_fix g hg)) ∈
          Subgroup.closure {r' | r' ∈ W' ∧ IsOrthoReflection r'} := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g hg => restrictOrthFixing e g (hS_fix g (hcl_fix g hg)) ∈
          Subgroup.closure {r' | r' ∈ W' ∧ IsOrthoReflection r'})
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact Subgroup.subset_closure (hsimple_refl' b hb)
      · have h1 : restrictOrthFixing e 1 (hS_fix 1 rfl) = 1 :=
          LinearIsometryEquiv.ext fun x => emb.injective (by rw [equatorEmb_restrictOrthFixing]; rfl)
        rw [h1]; exact Subgroup.one_mem _
      · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂
        have h12 := hS_fix _ (hcl_fix _ (Subgroup.mul_mem _ hg₁ hg₂))
        have h1 := hS_fix _ (hcl_fix _ hg₁)
        have h2 := hS_fix _ (hcl_fix _ hg₂)
        have hmul : restrictOrthFixing e (g₁ * g₂) h12 =
            restrictOrthFixing e g₁ h1 * restrictOrthFixing e g₂ h2 :=
          LinearIsometryEquiv.ext fun x => emb.injective (by
            change equatorEmb {(F.u a).1} e (restrictOrthFixing e (g₁ * g₂) h12 x) =
              equatorEmb {(F.u a).1} e (restrictOrthFixing e g₁ h1 (restrictOrthFixing e g₂ h2 x))
            rw [equatorEmb_restrictOrthFixing e (g₁ * g₂) h12 x,
              equatorEmb_restrictOrthFixing e g₁ h1,
              equatorEmb_restrictOrthFixing e g₂ h2]
            rfl)
        rw [hmul]; exact Subgroup.mul_mem _ ih₁ ih₂
      · intro g₁ hg₁ ih₁
        have h1i := hS_fix _ (hcl_fix _ (Subgroup.inv_mem _ hg₁))
        have h1 := hS_fix _ (hcl_fix _ hg₁)
        have hinv : restrictOrthFixing e g₁⁻¹ h1i = (restrictOrthFixing e g₁ h1)⁻¹ :=
          LinearIsometryEquiv.ext fun x => emb.injective (by
            have ha1 := equatorEmb_restrictOrthFixing e g₁⁻¹ h1i x
            have ha2 := equatorEmb_restrictOrthFixing e g₁ h1 ((restrictOrthFixing e g₁ h1).symm x)
            apply g₁.injective
            change g₁ (equatorEmb {(F.u a).1} e (restrictOrthFixing e g₁⁻¹ h1i x)) =
              g₁ (equatorEmb {(F.u a).1} e ((restrictOrthFixing e g₁ h1).symm x))
            rw [ha1, ← ha2]
            change g₁ (g₁.symm (emb x)) = emb (restrictOrthFixing e g₁ h1 ((restrictOrthFixing e g₁ h1).symm x))
            rw [g₁.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply])
        rw [hinv]; exact Subgroup.inv_mem _ ih₁
    have hw'_eq : w' = restrictOrthFixing e w (hS_fix w hw_fix) :=
      LinearIsometryEquiv.ext fun x => emb.injective (by
        rw [hw_eq, equatorEmb_restrictOrthFixing])
    rw [hw'_eq]
    exact hsub w hw_cl
  -- (1c) No nonzero `W'`-fixed vector
  have hfix : ∀ v : EuclideanSpace ℝ (Fin (d - 1)), (∀ w' ∈ W', w' v = v) → v = 0 := by
    intro v hv
    let y := emb v
    have hy_orth_n : ∀ b : Fin d, b ≠ a → inner ℝ y (F.n b).1 = 0 := by
      intro b hb
      let r' := restrictOrthFixing e (F.cs.simple b).1 (hS_fix _ (hsimple_fix b hb))
      have hr'_fix : r' v = v := hv r' (hsimple_refl' b hb).1
      have hrb_fix : (F.cs.simple b).1 y = y := by
        have h1 := equatorEmb_restrictOrthFixing e (F.cs.simple b).1 (hS_fix _ (hsimple_fix b hb)) v
        change emb (r' v) = (F.cs.simple b).1 y at h1
        rw [hr'_fix] at h1
        exact h1.symm
      rw [F.hsimple_refl b] at hrb_fix
      have hsub0 : (2 * inner ℝ y (F.n b).1 / ‖(F.n b).1‖ ^ 2) • (F.n b).1 = 0 :=
        sub_eq_self.mp hrb_fix
      have hnb_ne : (F.n b).1 ≠ 0 := by
        intro h0; have := (F.n b).2; rw [h0, norm_zero] at this; norm_num at this
      have hsc0 : 2 * inner ℝ y (F.n b).1 / ‖(F.n b).1‖ ^ 2 = 0 :=
        (smul_eq_zero.mp hsub0).resolve_right hnb_ne
      rw [(F.n b).2, one_pow, div_one] at hsc0
      linarith
    have hy_exp := F.dual_basis_expand y
    have hy_single : y = (inner ℝ y (F.n a).1 / inner ℝ (F.u a).1 (F.n a).1) • (F.u a).1 := by
      conv_lhs => rw [hy_exp]
      refine Finset.sum_eq_single a (fun b _ hba => ?_) (fun ha => absurd (Finset.mem_univ a) ha)
      rw [hy_orth_n b hba, zero_div, zero_smul]
    have hy_orth_ua : inner ℝ y (F.u a).1 = 0 := equatorEmb_orth e (Set.mem_singleton _) v
    rw [hy_single, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, (F.u a).2,
      one_pow, mul_one] at hy_orth_ua
    have hy0 : y = 0 := by rw [hy_single, hy_orth_ua, zero_smul]
    exact emb.injective (by simpa [y] using hy0)
  exact ⟨hfin, hgen, hfix⟩

/-- **Lemma `lem:equator_building` Part (2):** `(BuildingLink dZ η η', dZ, W', A')` is a
Kleiner–Leeb thick spherical building atlas of dimension `d - 1`. -/
theorem lemma_equator_building_part2 (heq : SphericalBuildingEquatorInputs)
    {Z : Type} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (F : FullWeylData dZ W A)
    (hd : 2 ≤ d) (a : Fin d) (η η' : Z) (hηη' : dZ η η' = Real.pi)
    (hη_apt : ∃ ι₀ ∈ A, ι₀ (F.u a) = η ∧ ι₀ ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = η')
    (e : (Submodule.span ℝ {(F.u a).1})ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1))) :
    let emb := equatorEmb {(F.u a).1} e
    IsKleinerLeebThickAtlas (fun p q : Subtype (BuildingLink dZ η η') => dZ p.1 q.1)
      (equatorGroup W (F.u a) emb) (equatorAtlas dZ η η' (F.u a) emb A) := by
  intro emb
  let W' := equatorGroup W (F.u a) emb
  let A' := equatorAtlas dZ η η' (F.u a) emb A
  have hemb_orth : ∀ x, inner ℝ (emb x) (F.u a).1 = 0 := fun x =>
    equatorEmb_orth e (Set.mem_singleton _) x
  have hS_fix : ∀ w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      w (F.u a).1 = (F.u a).1 → ∀ s ∈ ({(F.u a).1} : Set _), w s = s := by
    rintro w hw s rfl; exact hw
  have hθ_η : F.θ η = ⟨F.u a, F.u_mem_Δ a⟩ := by
    rcases hη_apt with ⟨ι₀, hι₀, hη₀, _⟩
    rw [← hη₀]
    exact F.hθ_chart ι₀ hι₀ ⟨F.u a, F.u_mem_Δ a⟩
  have hA'_ne : A'.Nonempty := by
    rcases hη_apt with ⟨ι₀, hι₀, hη₀, hη₀'⟩
    exact ⟨restrictChartToEquator F.hA hemb_orth ι₀ hι₀ hη₀ hη₀',
      restrictChartToEquator_mem F.hA hemb_orth ι₀ hι₀ hη₀ hη₀'⟩
  have hSB2' : ∀ ι₁' ∈ A', ∀ ι₂' ∈ A',
      IsSphericallyConvex (ι₁' ⁻¹' Set.range ι₂') ∧
      ∃ w' ∈ W', ∀ x : SphereVec (d - 1), ι₁' x ∈ Set.range ι₂' → ι₂' (applyOrth w' x) = ι₁' x := by
    rintro ι₁' ⟨ι₁, hι₁, hη₁, hη₁', h1_eq⟩ ι₂' ⟨ι₂, hι₂, hη₂, hη₂', h2_eq⟩
    obtain ⟨hconv, w, hw, htrans⟩ := F.hA.2.2.2.2.2.1 ι₁ hι₁ ι₂ hι₂
    have hpre : ι₁' ⁻¹' Set.range ι₂' = embSphere emb ⁻¹' (ι₁ ⁻¹' Set.range ι₂) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨embSphere emb y, by rw [← h2_eq y, hy, h1_eq x]⟩
      · rintro ⟨z, hz⟩
        have hz_orth : inner ℝ (F.u a).1 z.1 = 0 := by
          have hdist : sphereDist (F.u a) z = Real.pi / 2 := by
            calc sphereDist (F.u a) z = dZ (ι₂ (F.u a)) (ι₂ z) := (F.hA.2.2.2.1 ι₂ hι₂ _ _).symm
              _ = dZ η (ι₁' x).1 := by rw [hη₂, hz, h1_eq x]
              _ = Real.pi / 2 := (ι₁' x).2.1
          rw [← cos_sphereDist, hdist, Real.cos_pi_div_two]
        have hz_mem : z.1 ∈ (Submodule.span ℝ {(F.u a).1})ᗮ :=
          (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hz_orth
        let y : SphereVec (d - 1) := ⟨e ⟨z.1, hz_mem⟩, by simp [z.2]⟩
        refine ⟨y, Subtype.ext ?_⟩
        rw [h2_eq y, h1_eq x]
        have heq_z : embSphere emb y = z := Subtype.ext (equatorEmb_e_apply e ⟨z.1, hz_mem⟩)
        rw [heq_z, hz]
    have hw_fix : w (F.u a).1 = (F.u a).1 := by
      have h1 : ι₁ (F.u a) ∈ Set.range ι₂ := ⟨F.u a, by rw [hη₁, hη₂]⟩
      have h2 := htrans (F.u a) h1
      rw [hη₁, ← hη₂] at h2
      exact congrArg Subtype.val (F.chart_injective hι₂ h2)
    let w' := restrictOrthFixing e w (hS_fix w hw_fix)
    have hw'_mem : w' ∈ W' := ⟨w, hw, hw_fix, fun x => equatorEmb_restrictOrthFixing e w _ x⟩
    refine ⟨?_, w', hw'_mem, fun x hx => ?_⟩
    · rw [hpre]
      intro u hu v hv hne t ht z ⟨c, hc, hz⟩
      apply hconv (embSphere emb u) hu (embSphere emb v) hv
        (fun h0 => hne (emb.injective (by simpa [embSphere, map_add] using h0))) t ht
        (embSphere emb z) ⟨c, hc, by simp [embSphere, hz]⟩
    · have hx' : ι₁ (embSphere emb x) ∈ Set.range ι₂ := by
        rcases hx with ⟨y, hy⟩
        exact ⟨embSphere emb y, by rw [← h2_eq y, hy, h1_eq x]⟩
      apply Subtype.ext
      rw [h2_eq, h1_eq]
      have hemb_w' : embSphere emb (applyOrth w' x) = applyOrth w (embSphere emb x) := by
        apply Subtype.ext; exact equatorEmb_restrictOrthFixing e w _ x.1
      rw [hemb_w']
      exact htrans (embSphere emb x) hx'
  -- `(SB1)` for `A'`: any two points `q₁, q₂ ∈ Link_Z(η, η')` lie in a common chart `ι' ∈ A'`.
  have hSB1' : ∀ q₁ q₂ : Subtype (BuildingLink dZ η η'),
      ∃ ι' ∈ A', q₁ ∈ Set.range ι' ∧ q₂ ∈ Set.range ι' := by
    intro q₁ q₂
    have : IsWeylBuilding F.cs F.δ := F.isWeylBuilding
    have : Finite W := F.finite_W
    have : Nonempty F.Ch := F.nonempty_Ch
    obtain ⟨C₁, hηC₁, hL₁⟩ := heq.lunule_lemma F.hA F.v₀ F.hv₀ η η' hd hηη' q₁.1 q₁.2
    obtain ⟨C₂, hηC₂, hL₂⟩ := heq.lunule_lemma F.hA F.v₀ F.hv₀ η η' hd hηη' q₂.1 q₂.2
    let J : Set (Fin d) := {b | b ≠ a}
    obtain ⟨hres_mem, hres_gate⟩ := F.hres_proj a η η' hd hηη' hη_apt
    obtain ⟨w₀, hw₀, _⟩ := existsUnique_longest F.cs F.δ F.isThickWeylBuilding
    obtain ⟨wJ, ⟨hwJ_in, hwJ_desc⟩, _⟩ :=
      existsUnique_longest_in_parabolic F.cs F.δ F.isThickWeylBuilding J
    have hwJ_max : ∀ w ∈ Subgroup.closure (F.cs.simple '' J), F.cs.length w ≤ F.cs.length wJ := by
      intro w hw
      have h := length_le_longest_in_parabolic F.cs F.δ F.isThickWeylBuilding hwJ_in hwJ_desc hw
      omega
    have hC₁C₂_in : F.δ C₁ C₂ ∈ parabolic F.cs J := (hres_mem C₁ C₂ hηC₁).mp hηC₂
    let v : W := (F.δ C₁ C₂)⁻¹ * wJ
    have hlen_v : F.cs.length (F.δ C₁ C₂) + F.cs.length v = F.cs.length wJ :=
      length_le_longest_in_parabolic F.cs F.δ F.isThickWeylBuilding hwJ_in hwJ_desc hC₁C₂_in
    have hadd_v : F.cs.length (F.δ C₁ C₂ * v) = F.cs.length (F.δ C₁ C₂) + F.cs.length v := by
      dsimp [v]; rw [mul_inv_cancel_left]; exact hlen_v.symm
    obtain ⟨D₂, hC₂D₂, hC₁D₂⟩ := exists_chamber_mul_of_length_add F.cs F.δ C₁ C₂ v hadd_v
    have hC₁D₂' : F.δ C₁ D₂ = wJ := by rw [hC₁D₂]; dsimp [v]; exact mul_inv_cancel_left _ _
    have hηD₂ : η ∈ D₂.1 := (hres_mem C₁ D₂ hηC₁).mpr (by rw [hC₁D₂']; exact hwJ_in)
    obtain ⟨D₁', hη'D₁', hlen_D₁'C₁, hgate⟩ := hres_gate w₀ wJ hw₀ hwJ_in hwJ_max C₁ hηC₁
    have hlen_D₁'D₂ : F.cs.length (F.δ D₁' D₂) = F.cs.length w₀ := by
      rw [hgate D₂ hηD₂, hC₁D₂', hlen_D₁'C₁]
    have hD₁'D₂ : F.δ D₁' D₂ = w₀ := by
      have h := length_add_inv_mul_longest F.cs F.δ F.isThickWeylBuilding hw₀ (F.δ D₁' D₂)
      have h0 : F.cs.length ((F.δ D₁' D₂)⁻¹ * w₀) = 0 := by omega
      exact inv_mul_eq_one.mp (F.cs.length_eq_zero_iff.mp h0)
    obtain ⟨ι_raw, hι_raw, hD₁'_sub, _, hgal⟩ := F.hopp_apt w₀ hw₀ D₁' D₂ hD₁'D₂
    have hC₁_sub : C₁.1 ⊆ Set.range ι_raw := hgal C₁ (by rw [hC₁D₂', hlen_D₁'C₁])
    have hC₂_sub : C₂.1 ⊆ Set.range ι_raw := hgal C₂ (by
      rw [hgate C₂ hηC₂, hC₂D₂]; omega)
    have hη'_mem : η' ∈ Set.range ι_raw := hD₁'_sub hη'D₁'
    have hη_mem : η ∈ Set.range ι_raw := hC₁_sub hηC₁
    have hq₁_mem : q₁.1 ∈ Set.range ι_raw := hL₁ ι_raw hι_raw hC₁_sub hη'_mem
    have hq₂_mem : q₂.1 ∈ Set.range ι_raw := hL₂ ι_raw hι_raw hC₂_sub hη'_mem
    -- Precompose `ι_raw` by `w⁻¹ ∈ W` so that `ι (F.u a) = η` and `ι (-F.u a) = η'`.
    rcases hη_mem with ⟨x₀, hx₀⟩
    obtain ⟨w_rot, hw_rot, hw_rot_eq⟩ := F.hθ_orb ι_raw hι_raw x₀
    rw [hx₀, hθ_η] at hw_rot_eq
    let ι : SphereVec d → Z := fun x => ι_raw (applyOrth w_rot⁻¹ x)
    have hι : ι ∈ A := F.hA.2.2.2.2.1 ι_raw hι_raw w_rot⁻¹ (W.inv_mem hw_rot)
    have hι_range : Set.range ι = Set.range ι_raw := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨applyOrth w_rot⁻¹ x, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨applyOrth w_rot x, by simp [ι, applyOrth]⟩
    have hι_η : ι (F.u a) = η := by
      dsimp [ι]
      have h1 : applyOrth w_rot⁻¹ (F.u a) = x₀ := by
        apply Subtype.ext; change w_rot.symm (F.u a).1 = x₀.1
        rw [show (F.u a).1 = w_rot x₀.1 from congrArg Subtype.val hw_rot_eq]
        simp
      rw [h1, hx₀]
    have hι_η' : ι ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = η' := by
      rw [← hι_range] at hη'_mem
      rcases hη'_mem with ⟨y, hy⟩
      have hpi : sphereDist (F.u a) y = Real.pi := by
        rw [← F.hA.2.2.2.1 ι hι, hι_η, hy, hηη']
      have hy_neg : y = ⟨-(F.u a).1, by simp [(F.u a).2]⟩ :=
        Subtype.ext ((sphereDist_eq_pi_iff (F.u a) y).mp hpi)
      rwa [← hy_neg]
    let ι' := restrictChartToEquator F.hA hemb_orth ι hι hι_η hι_η'
    refine ⟨ι', restrictChartToEquator_mem F.hA hemb_orth ι hι hι_η hι_η', ?_, ?_⟩
    · rw [← hι_range] at hq₁_mem
      rcases hq₁_mem with ⟨z, hz⟩
      have hz_orth : inner ℝ (F.u a).1 z.1 = 0 := by
        have hdist : sphereDist (F.u a) z = Real.pi / 2 := by
          rw [← F.hA.2.2.2.1 ι hι, hι_η, hz]; exact q₁.2.1
        rw [← cos_sphereDist, hdist, Real.cos_pi_div_two]
      have hz_mem : z.1 ∈ (Submodule.span ℝ {(F.u a).1})ᗮ :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hz_orth
      refine ⟨⟨e ⟨z.1, hz_mem⟩, by simp [z.2]⟩, Subtype.ext ?_⟩
      change ι (embSphere emb ⟨e ⟨z.1, hz_mem⟩, _⟩) = q₁.1
      have : embSphere emb ⟨e ⟨z.1, hz_mem⟩, by simp [z.2]⟩ = z :=
        Subtype.ext (equatorEmb_e_apply e ⟨z.1, hz_mem⟩)
      rw [this, hz]
    · rw [← hι_range] at hq₂_mem
      rcases hq₂_mem with ⟨z, hz⟩
      have hz_orth : inner ℝ (F.u a).1 z.1 = 0 := by
        have hdist : sphereDist (F.u a) z = Real.pi / 2 := by
          rw [← F.hA.2.2.2.1 ι hι, hι_η, hz]; exact q₂.2.1
        rw [← cos_sphereDist, hdist, Real.cos_pi_div_two]
      have hz_mem : z.1 ∈ (Submodule.span ℝ {(F.u a).1})ᗮ :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hz_orth
      refine ⟨⟨e ⟨z.1, hz_mem⟩, by simp [z.2]⟩, Subtype.ext ?_⟩
      change ι (embSphere emb ⟨e ⟨z.1, hz_mem⟩, _⟩) = q₂.1
      have : embSphere emb ⟨e ⟨z.1, hz_mem⟩, by simp [z.2]⟩ = z :=
        Subtype.ext (equatorEmb_e_apply e ⟨z.1, hz_mem⟩)
      rw [this, hz]
  -- Thickness for `A'`, via `heq.half_apartment_thickness_join`.
  have hthick' : ∀ ι' ∈ A', ∀ v₀' : SphereVec (d - 1), IsRegularVec W' v₀' →
      ∀ α', IsWallNormal W' α' →
        let Δ' := modelChamber W' v₀'
        let P' := Δ' ∩ {x : SphereVec (d - 1) | inner ℝ x.1 α' = 0}
        ((∀ β', IsWallNormal W' β' → (∀ x ∈ P', inner ℝ x.1 β' = 0) → ∃ c : ℝ, β' = c • α') ∨
          d - 1 = 1) →
        ∃ ι₁' ∈ A', ∃ ι₂' ∈ A', ∃ ι₃' ∈ A',
          ι' '' P' ⊆ ι₁' '' Δ' ∧ ι' '' P' ⊆ ι₂' '' Δ' ∧ ι' '' P' ⊆ ι₃' '' Δ' ∧
          ι₁' '' Δ' ≠ ι₂' '' Δ' ∧ ι₁' '' Δ' ≠ ι₃' '' Δ' ∧ ι₂' '' Δ' ≠ ι₃' '' Δ' := by
    rintro ι' ⟨ι, hι, hη, hη', hι'_eq⟩ v₀' hv₀' α_raw hα_raw
    dsimp only
    intro _
    -- Orient `α'` so that `0 < inner ℝ v₀'.1 α'`.
    have hα_nz : inner ℝ v₀'.1 α_raw ≠ 0 := hv₀' α_raw hα_raw
    let α' : EuclideanSpace ℝ (Fin (d - 1)) :=
      if 0 ≤ inner ℝ v₀'.1 α_raw then α_raw else -α_raw
    have hα'_pos : 0 < inner ℝ v₀'.1 α' := by
      dsimp [α']
      split_ifs with h
      · exact lt_of_le_of_ne h (Ne.symm hα_nz)
      · rw [inner_neg_right]; linarith
    have hα'_wall : IsWallNormal W' α' := by
      dsimp [α']
      split_ifs
      · exact hα_raw
      · rcases hα_raw with ⟨hne, r', hr', hrefl⟩
        refine ⟨neg_ne_zero.mpr hne, r', hr', fun v => ?_⟩
        rw [hrefl v, inner_neg_right, norm_neg, mul_neg, neg_div, neg_smul, smul_neg, neg_neg]
    have hα'_zero_iff : ∀ x : SphereVec (d - 1), inner ℝ x.1 α_raw = 0 ↔ inner ℝ x.1 α' = 0 := by
      intro x; dsimp [α']; split_ifs <;> simp
    -- Lift `α'` to a wall normal `α = emb α'` of `W` orthogonal to `(F.u a).1`.
    let α : EuclideanSpace ℝ (Fin d) := emb α'
    have hα_orth : inner ℝ (F.u a).1 α = 0 := by
      rw [real_inner_comm]; exact hemb_orth α'
    have hα_wall : IsWallNormal W α := by
      rcases hα'_wall with ⟨hα'_ne, r', ⟨r, hrW, hr_fix, hr_eq⟩, hrefl'⟩
      refine ⟨fun h0 => hα'_ne (emb.injective (by simpa [α] using h0)), r, hrW, fun y => ?_⟩
      let c := inner ℝ y (F.u a).1
      let y_perp := y - c • (F.u a).1
      have hy_orth : inner ℝ (F.u a).1 y_perp = 0 := by
        dsimp [y_perp, c]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, (F.u a).2, one_pow,
          mul_one, real_inner_comm, sub_self]
      have hy_mem : y_perp ∈ (Submodule.span ℝ {(F.u a).1})ᗮ :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hy_orth
      let x := e ⟨y_perp, hy_mem⟩
      have hx_emb : emb x = y_perp := equatorEmb_e_apply e ⟨y_perp, hy_mem⟩
      have hy_dec : y = c • (F.u a).1 + emb x := by rw [hx_emb]; dsimp [y_perp]; abel
      have hinner_y : inner ℝ y α = inner ℝ x α' := by
        rw [hy_dec, inner_add_left, inner_smul_left, RCLike.conj_to_real, hα_orth, mul_zero,
          zero_add]
        exact emb.inner_map_map x α'
      conv_lhs => rw [hy_dec]
      rw [map_add, map_smul, hr_fix, ← hr_eq x, hrefl' x, map_sub, map_smul, ← add_sub_assoc,
        ← hy_dec, ← hinner_y, emb.norm_map]
    -- Apply `heq.half_apartment_thickness_join`.
    obtain ⟨ι₁, hι₁, ι₂, hι₂, ι₃, hι₃, hagree, h12, h13, h23, hunion⟩ :=
      heq.half_apartment_thickness_join F.hA ι hι α hα_wall hd
    have hneg_orth : inner ℝ (-(F.u a).1) α = 0 := by rw [inner_neg_left, hα_orth, neg_zero]
    have hη_eq : ∀ k, (k = ι₁ ∨ k = ι₂ ∨ k = ι₃) →
        k (F.u a) = η ∧ k ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = η' := by
      rintro k (rfl | rfl | rfl)
      · exact ⟨(hagree (F.u a) hα_orth).1.trans hη, (hagree _ hneg_orth).1.trans hη'⟩
      · exact ⟨(hagree (F.u a) hα_orth).2.1.trans hη, (hagree _ hneg_orth).2.1.trans hη'⟩
      · exact ⟨(hagree (F.u a) hα_orth).2.2.trans hη, (hagree _ hneg_orth).2.2.trans hη'⟩
    let ι₁' := restrictChartToEquator F.hA hemb_orth ι₁ hι₁ (hη_eq ι₁ (Or.inl rfl)).1 (hη_eq ι₁ (Or.inl rfl)).2
    let ι₂' := restrictChartToEquator F.hA hemb_orth ι₂ hι₂ (hη_eq ι₂ (Or.inr (Or.inl rfl))).1 (hη_eq ι₂ (Or.inr (Or.inl rfl))).2
    let ι₃' := restrictChartToEquator F.hA hemb_orth ι₃ hι₃ (hη_eq ι₃ (Or.inr (Or.inr rfl))).1 (hη_eq ι₃ (Or.inr (Or.inr rfl))).2
    have hι₁' : ι₁' ∈ A' := restrictChartToEquator_mem F.hA hemb_orth ι₁ hι₁ _ _
    have hι₂' : ι₂' ∈ A' := restrictChartToEquator_mem F.hA hemb_orth ι₂ hι₂ _ _
    have hι₃' : ι₃' ∈ A' := restrictChartToEquator_mem F.hA hemb_orth ι₃ hι₃ _ _
    -- Helper: if `ι_j, ι_k ∈ {ι₁, ι₂, ι₃}` have distinct half-apartments, their chamber images differ.
    have hne_ch : ∀ (φ ψ : SphereVec d → Z) (hφ : φ ∈ A) (hψ : ψ ∈ A)
        (hφ_set : φ ∈ ({ι₁, ι₂, ι₃} : Set _)) (hψ_set : ψ ∈ ({ι₁, ι₂, ι₃} : Set _))
        (hφ_η : φ (F.u a) = η) (hφ_η' : φ ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = η')
        (hψ_η : ψ (F.u a) = η) (hψ_η' : ψ ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = η')
        (hφ_wall : ∀ z : SphereVec d, inner ℝ z.1 α = 0 → φ z = ι z)
        (hψ_wall : ∀ z : SphereVec d, inner ℝ z.1 α = 0 → ψ z = ι z),
        φ '' HalfSphere α ≠ ψ '' HalfSphere α →
        restrictChartToEquator F.hA hemb_orth φ hφ hφ_η hφ_η' '' modelChamber W' v₀' ≠
        restrictChartToEquator F.hA hemb_orth ψ hψ hψ_η hψ_η' '' modelChamber W' v₀' := by
      intro φ ψ hφ hψ hφ_set hψ_set hφ_η hφ_η' hψ_η hψ_η' hφ_wall hψ_wall hne hch_eq
      let φ' := restrictChartToEquator F.hA hemb_orth φ hφ hφ_η hφ_η'
      let ψ' := restrictChartToEquator F.hA hemb_orth ψ hψ hψ_η hψ_η'
      have hφ' : φ' ∈ A' := restrictChartToEquator_mem F.hA hemb_orth φ hφ hφ_η hφ_η'
      have hψ' : ψ' ∈ A' := restrictChartToEquator_mem F.hA hemb_orth ψ hψ hψ_η hψ_η'
      obtain ⟨_, w', hw', htrans'⟩ := hSB2' φ' hφ' ψ' hψ'
      -- `w'` fixes every vector in `α'⊥`.
      have hw'_fix_wall : ∀ y : EuclideanSpace ℝ (Fin (d - 1)), inner ℝ y α' = 0 → w' y = y := by
        intro y hy
        by_cases hy0 : y = 0
        · rw [hy0, map_zero]
        · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          let u : SphereVec (d - 1) := ⟨‖y‖⁻¹ • y, by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
              inv_mul_cancel₀ hy_pos.ne']⟩
          have hu_orth : inner ℝ (embSphere emb u).1 α = 0 := by
            change inner ℝ (emb (‖y‖⁻¹ • y)) (emb α') = 0
            rw [emb.inner_map_map, inner_smul_left, RCLike.conj_to_real, hy, mul_zero]
          have hφψ_u : φ' u = ψ' u := Subtype.ext (by
            change φ (embSphere emb u) = ψ (embSphere emb u)
            rw [hφ_wall _ hu_orth, hψ_wall _ hu_orth])
          have htrans_u := htrans' u ⟨u, hφψ_u.symm⟩
          rw [hφψ_u] at htrans_u
          have hψ_inj : Function.Injective ψ' := fun x₁ x₂ hx =>
            embSphere_injective emb (F.chart_injective hψ (congrArg Subtype.val hx))
          have hw'u : w' u.1 = u.1 := congrArg Subtype.val (hψ_inj htrans_u)
          have hscale := congrArg (fun v => ‖y‖ • v) hw'u
          simpa [u, map_smul, smul_smul, mul_inv_cancel₀ hy_pos.ne'] using hscale
      -- Since `v₀' ∈ modelChamber W' v₀'`, `φ' v₀' ∈ ψ' '' modelChamber W' v₀'`, so `w' v₀' ∈ Δ'`.
      have hv₀'_mem : v₀' ∈ modelChamber W' v₀' := fun _ _ h => h
      have hφv₀'_in : φ' v₀' ∈ ψ' '' modelChamber W' v₀' := by
        rw [← hch_eq]; exact ⟨v₀', hv₀'_mem, rfl⟩
      rcases hφv₀'_in with ⟨z, hz_Δ, hz_eq⟩
      have htrans_v₀' := htrans' v₀' ⟨z, hz_eq⟩
      rw [← hz_eq] at htrans_v₀'
      have hψ_inj : Function.Injective ψ' := fun x₁ x₂ hx =>
        embSphere_injective emb (F.chart_injective hψ (congrArg Subtype.val hx))
      have hw'v₀'_mem : applyOrth w' v₀' ∈ modelChamber W' v₀' := by
        rw [hψ_inj htrans_v₀']; exact hz_Δ
      have hw'v₀'_pos : 0 ≤ inner ℝ (w' v₀'.1) α' :=
        hw'v₀'_mem α' hα'_wall hα'_pos.le
      have hw'_eq_one : w' = 1 := by
        rcases orth_fixing_hyperplane_eq_one_or_refl w' α' hα'_wall.1 hw'_fix_wall with h1 | hrefl
        · exact h1
        · exfalso
          have hcalc : inner ℝ (w' v₀'.1) α' = -inner ℝ v₀'.1 α' := by
            rw [hrefl v₀'.1, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq]
            have hne0 : ‖α'‖ ≠ 0 := norm_ne_zero_iff.mpr hα'_wall.1
            field_simp [hne0]; ring
          linarith
      -- Therefore `φ (embSphere emb v₀') = ψ (embSphere emb v₀')`!
      have hpt_eq : φ (embSphere emb v₀') = ψ (embSphere emb v₀') := by
        have h1 := htrans' v₀' ⟨z, hz_eq⟩
        rw [hw'_eq_one] at h1
        have : applyOrth (1 : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] _) v₀' = v₀' := by
          ext; rfl
        rw [this] at h1
        exact (congrArg Subtype.val h1).symm
      -- Now use `hunion` to get an apartment `ι_ab` whose range is `φ '' HalfSphere α ∪ ψ '' HalfSphere α`.
      obtain ⟨ι_ab, hι_ab, hrange_ab⟩ := hunion φ ψ hφ_set hψ_set hne
      obtain ⟨_, wφ, hwφ, htransφ⟩ := F.hA.2.2.2.2.2.1 φ hφ ι_ab hι_ab
      let ι_ab' : SphereVec d → Z := fun x => ι_ab (applyOrth wφ x)
      have hι_ab' : ι_ab' ∈ A := F.hA.2.2.2.2.1 ι_ab hι_ab wφ hwφ
      have hι_ab'_range : Set.range ι_ab' = Set.range ι_ab := by
        ext p
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨applyOrth wφ x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨applyOrth wφ⁻¹ x, by simp [ι_ab', applyOrth]⟩
      have hι_ab'_φ : ∀ x ∈ HalfSphere α, ι_ab' x = φ x := fun x hx =>
        htransφ x (by rw [hrange_ab]; exact Or.inl ⟨x, hx, rfl⟩)
      obtain ⟨_, wψ, hwψ, htransψ⟩ := F.hA.2.2.2.2.2.1 ψ hψ ι_ab' hι_ab'
      have hι_ab'_ψ : ∀ x ∈ HalfSphere α, ι_ab' (applyOrth wψ x) = ψ x := fun x hx =>
        htransψ x (by rw [hι_ab'_range, hrange_ab]; exact Or.inr ⟨x, hx, rfl⟩)
      -- `wψ` fixes every vector in `α⊥`.
      have hwψ_fix : ∀ y : EuclideanSpace ℝ (Fin d), inner ℝ y α = 0 → wψ y = y := by
        intro y hy
        by_cases hy0 : y = 0
        · rw [hy0, map_zero]
        · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          let u : SphereVec d := ⟨‖y‖⁻¹ • y, by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
              inv_mul_cancel₀ hy_pos.ne']⟩
          have hu_orth : inner ℝ u.1 α = 0 := by
            dsimp [u]; rw [inner_smul_left, RCLike.conj_to_real, hy, mul_zero]
          have hu_half : u ∈ HalfSphere α := hu_orth.ge
          have h1 : ι_ab' (applyOrth wψ u) = ι_ab' u := by
            rw [hι_ab'_ψ u hu_half, hι_ab'_φ u hu_half, hψ_wall u hu_orth, hφ_wall u hu_orth]
          have hwψ_u : wψ u.1 = u.1 := congrArg Subtype.val (F.chart_injective hι_ab' h1)
          have hscale := congrArg (fun v => ‖y‖ • v) hwψ_u
          simpa [u, map_smul, smul_smul, mul_inv_cancel₀ hy_pos.ne'] using hscale
      rcases orth_fixing_hyperplane_eq_one_or_refl wψ α hα_wall.1 hwψ_fix with h1 | hrefl
      · apply hne
        ext p
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, hx, ?_⟩
          rw [← hι_ab'_φ x hx, ← hι_ab'_ψ x hx, h1]; rfl
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, hx, ?_⟩
          rw [← hι_ab'_ψ x hx, ← hι_ab'_φ x hx, h1]; rfl
      · let z₀ := embSphere emb v₀'
        have hz₀_pos : 0 < inner ℝ z₀.1 α := by
          change 0 < inner ℝ (emb v₀'.1) (emb α')
          rw [emb.inner_map_map]; exact hα'_pos
        have hz₀_half : z₀ ∈ HalfSphere α := hz₀_pos.le
        have h1 : ι_ab' (applyOrth wψ z₀) = ι_ab' z₀ := by
          rw [hι_ab'_ψ z₀ hz₀_half, hι_ab'_φ z₀ hz₀_half, hpt_eq]
        have hwψ_z₀ : wψ z₀.1 = z₀.1 := congrArg Subtype.val (F.chart_injective hι_ab' h1)
        have hcalc : inner ℝ (wψ z₀.1) α = -inner ℝ z₀.1 α := by
          rw [hrefl z₀.1, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
          have hne0 : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα_wall.1
          field_simp [hne0]; ring
        rw [hwψ_z₀] at hcalc
        linarith
    have hsub_P : ∀ (φ : SphereVec d → Z) (hφ : φ ∈ A)
        (hφ_η : φ (F.u a) = η) (hφ_η' : φ ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = η')
        (hφ_wall : ∀ z : SphereVec d, inner ℝ z.1 α = 0 → φ z = ι z),
        ι' '' (modelChamber W' v₀' ∩ {x | inner ℝ x.1 α_raw = 0}) ⊆
        restrictChartToEquator F.hA hemb_orth φ hφ hφ_η hφ_η' '' modelChamber W' v₀' := by
      rintro φ hφ hφ_η hφ_η' hφ_wall _ ⟨x, ⟨hxΔ, hx0⟩, rfl⟩
      refine ⟨x, hxΔ, Subtype.ext ?_⟩
      change φ (embSphere emb x) = (ι' x).1
      rw [hι'_eq x]
      apply hφ_wall
      change inner ℝ (emb x.1) (emb α') = 0
      rw [emb.inner_map_map]
      exact (hα'_zero_iff x).mp hx0
    refine ⟨ι₁', hι₁', ι₂', hι₂', ι₃', hι₃',
      hsub_P ι₁ hι₁ _ _ (fun z hz => (hagree z hz).1),
      hsub_P ι₂ hι₂ _ _ (fun z hz => (hagree z hz).2.1),
      hsub_P ι₃ hι₃ _ _ (fun z hz => (hagree z hz).2.2),
      hne_ch ι₁ ι₂ hι₁ hι₂ (by simp) (by simp) _ _ _ _
        (fun z hz => (hagree z hz).1) (fun z hz => (hagree z hz).2.1) h12,
      hne_ch ι₁ ι₃ hι₁ hι₃ (by simp) (by simp) _ _ _ _
        (fun z hz => (hagree z hz).1) (fun z hz => (hagree z hz).2.2) h13,
      hne_ch ι₂ ι₃ hι₂ hι₃ (by simp) (by simp) _ _ _ _
        (fun z hz => (hagree z hz).2.1) (fun z hz => (hagree z hz).2.2) h23⟩
  refine ⟨by omega, lemma_equator_building_part1 F a e, hA'_ne, ?_, ?_, hSB2', hSB1', hthick', ?_⟩
  · rintro _ ⟨ι, hι, _, _, heq_ι⟩ u v
    dsimp only
    rw [heq_ι u, heq_ι v, F.hA.2.2.2.1 ι hι, sphereDist_embSphere]
  · rintro _ ⟨ι, hι, hη, hη', heq_ι⟩ w' ⟨w, hw, hw_fix, hw_eq⟩
    refine ⟨fun z => ι (applyOrth w z), F.hA.2.2.2.2.1 ι hι w hw, ?_, ?_, ?_⟩
    · have : applyOrth w (F.u a) = F.u a := Subtype.ext hw_fix
      dsimp only; rw [this, hη]
    · have : applyOrth w ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = ⟨-(F.u a).1, by simp [(F.u a).2]⟩ := by
        apply Subtype.ext; simp [applyOrth, hw_fix]
      dsimp only; rw [this, hη']
    · intro x
      rw [heq_ι]
      congr 1; apply Subtype.ext; exact hw_eq x.1
  · intro x y z; exact F.hA.2.2.2.2.2.2.2.2 x.1 y.1 z.1

/-- **Lemma `lem:equator_building` Part (3):** Every `dZ`- and `F.θ`-preserving isometry
`φ : Z ≃ Z` fixing opposite vertices `η, η'` restricts to a `dZ`- and `F'.θ`-preserving
isometry of `BuildingLink dZ η η'` (for ANY `FullWeylData` `F'` on the equator atlas). -/
theorem lemma_equator_building_part3 {Z : Type*} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (F : FullWeylData dZ W A)
    (h_uniq : ∀ (a b q₁ q₂ : Z) (r : ℝ),
      dZ a b < Real.pi → 0 ≤ r → r ≤ dZ a b →
      dZ a q₁ = r → dZ q₁ b = dZ a b - r →
      dZ a q₂ = r → dZ q₂ b = dZ a b - r → q₁ = q₂)
    (a : Fin d) (η η' : Z)
    (e : (Submodule.span ℝ {(F.u a).1})ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    (F' : FullWeylData (fun p q : Subtype (BuildingLink dZ η η') => dZ p.1 q.1)
      (equatorGroup W (F.u a) (equatorEmb {(F.u a).1} e))
      (equatorAtlas dZ η η' (F.u a) (equatorEmb {(F.u a).1} e) A))
    (φ : Z ≃ Z) (hφ_iso : ∀ x y : Z, dZ (φ x) (φ y) = dZ x y)
    (hφ_θ : ∀ x : Z, F.θ (φ x) = F.θ x)
    (hφ_η : φ η = η) (hφ_η' : φ η' = η') :
    ∃ φ' : Subtype (BuildingLink dZ η η') ≃ Subtype (BuildingLink dZ η η'),
      (∀ p, (φ' p).1 = φ p.1) ∧
      (∀ p q, dZ (φ' p).1 (φ' q).1 = dZ p.1 q.1) ∧
      (∀ p, F'.θ (φ' p) = F'.θ p) := by
  let emb := equatorEmb {(F.u a).1} e
  have hemb_orth : ∀ x, inner ℝ (emb x) (F.u a).1 = 0 := fun x =>
    equatorEmb_orth e (Set.mem_singleton _) x
  have hS_fix : ∀ w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      w (F.u a).1 = (F.u a).1 → ∀ s ∈ ({(F.u a).1} : Set _), w s = s := by
    rintro w hw s rfl; exact hw
  have hφ_link : ∀ p : Z, p ∈ BuildingLink dZ η η' → φ p ∈ BuildingLink dZ η η' := by
    rintro p ⟨h1, h2⟩
    exact ⟨by rw [← hφ_η, hφ_iso, h1], by rw [← hφ_η', hφ_iso, h2]⟩
  have hφ_symm_link : ∀ p : Z, p ∈ BuildingLink dZ η η' → φ.symm p ∈ BuildingLink dZ η η' := by
    rintro p ⟨h1, h2⟩
    have hη_s : φ.symm η = η := φ.injective (by simp [hφ_η])
    have hη'_s : φ.symm η' = η' := φ.injective (by simp [hφ_η'])
    have hiso_s : ∀ x y, dZ (φ.symm x) (φ.symm y) = dZ x y := fun x y => by
      have := hφ_iso (φ.symm x) (φ.symm y); simpa using this.symm
    exact ⟨by rw [← hη_s, hiso_s, h1], by rw [← hη'_s, hiso_s, h2]⟩
  let φ' : Subtype (BuildingLink dZ η η') ≃ Subtype (BuildingLink dZ η η') :=
    { toFun := fun p => ⟨φ p.1, hφ_link p.1 p.2⟩
      invFun := fun p => ⟨φ.symm p.1, hφ_symm_link p.1 p.2⟩
      left_inv := fun p => Subtype.ext (φ.symm_apply_apply p.1)
      right_inv := fun p => Subtype.ext (φ.apply_symm_apply p.1) }
  have hφ'_iso : ∀ p q, dZ (φ' p).1 (φ' q).1 = dZ p.1 q.1 := fun p q => hφ_iso p.1 q.1
  obtain ⟨hCh_pres, φ_Δ', _, hφ'_θ, _⟩ := F'.hrigid φ' hφ'_iso
  refine ⟨φ', fun _ => rfl, hφ'_iso, fun p => ?_⟩
  rw [hφ'_θ p]
  -- Show `φ_Δ' y = y` for every `y : F'.Δ`.
  suffices hfix_Δ : ∀ y : F'.Δ, φ_Δ' y = y by exact hfix_Δ (F'.θ p)
  intro y
  obtain ⟨ι', hι'⟩ := F'.hA.2.2.1
  rcases hι' with ⟨ι, hι, hι_η, hι_η', hι'_eq⟩
  let C' : F'.Ch := ⟨ι' '' F'.Δ, ι', ⟨ι, hι, hι_η, hι_η', hι'_eq⟩, rfl⟩
  have hC₂' : φ' '' C'.1 ∈ F'.Ch := hCh_pres C'
  rcases hC₂' with ⟨ι₂', ⟨ι₂, hι₂, hι₂_η, hι₂_η', hι₂'_eq⟩, hC₂'_eq⟩
  have hφ'_y : φ' (ι' y.1) = ι₂' (φ_Δ' y).1 := by
    have hmem : φ' (ι' y.1) ∈ ι₂' '' F'.Δ := by
      rw [← hC₂'_eq]; exact ⟨ι' y.1, ⟨y.1, y.2, rfl⟩, rfl⟩
    rcases hmem with ⟨z, hz, hz_eq⟩
    have hθz : (⟨z, hz⟩ : F'.Δ) = φ_Δ' y := by
      rw [← F'.hθ_chart ι₂' ⟨ι₂, hι₂, hι₂_η, hι₂_η', hι₂'_eq⟩ ⟨z, hz⟩, hz_eq, hφ'_θ,
        F'.hθ_chart ι' ⟨ι, hι, hι_η, hι_η', hι'_eq⟩ y]
    rw [← hz_eq, congrArg (fun u : F'.Δ => ι₂' u.1) hθz]
  -- For every `ε > 0`, define `q_ε(z) = normalize (F.u a + ε • emb z)` and use `h_uniq`.
  let q_eps : ℝ → SphereVec (d - 1) → SphereVec d := fun ε z =>
    ⟨(Real.sqrt (1 + ε ^ 2))⁻¹ • ((F.u a).1 + ε • emb z.1), by
      have hpos : 0 < 1 + ε ^ 2 := by positivity
      have hsq : ‖(F.u a).1 + ε • emb z.1‖ ^ 2 = 1 + ε ^ 2 := by
        rw [norm_add_sq_real, (F.u a).2, one_pow, inner_smul_right, real_inner_comm,
          hemb_orth z.1, mul_zero, mul_zero, add_zero, norm_smul, emb.norm_map, z.2, mul_one,
          Real.norm_eq_abs, sq_abs]
      have hnorm : ‖(F.u a).1 + ε • emb z.1‖ = Real.sqrt (1 + ε ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hnorm,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']⟩
  have hq_dist : ∀ (ε : ℝ) (hε : 0 < ε) (z : SphereVec (d - 1)),
      let r_ε := Real.arccos ((Real.sqrt (1 + ε ^ 2))⁻¹)
      0 ≤ r_ε ∧ r_ε ≤ Real.pi / 2 ∧
      sphereDist (F.u a) (q_eps ε z) = r_ε ∧
      sphereDist (q_eps ε z) (embSphere emb z) = Real.pi / 2 - r_ε := by
    intro ε hε z r_ε
    have hpos : 0 < 1 + ε ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (1 + ε ^ 2) := Real.sqrt_pos.mpr hpos
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + ε ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hinv_le : (Real.sqrt (1 + ε ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
    have hinv_pos : 0 < (Real.sqrt (1 + ε ^ 2))⁻¹ := inv_pos.mpr hsqrt_pos
    have hr_nn : 0 ≤ r_ε := Real.arccos_nonneg _
    have hr_le : r_ε ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hinv_pos.le
    have hcos_r : Real.cos r_ε = (Real.sqrt (1 + ε ^ 2))⁻¹ :=
      Real.cos_arccos (by linarith) hinv_le
    have hsin_r : Real.sin r_ε = ε * (Real.sqrt (1 + ε ^ 2))⁻¹ := by
      have hsin_nn : 0 ≤ Real.sin r_ε :=
        Real.sin_nonneg_of_nonneg_of_le_pi hr_nn (by linarith [Real.pi_pos])
      have hsq : Real.sin r_ε ^ 2 = (ε * (Real.sqrt (1 + ε ^ 2))⁻¹) ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq r_ε
        rw [hcos_r, inv_pow, Real.sq_sqrt hpos.le] at h1
        have h2 : (ε * (Real.sqrt (1 + ε ^ 2))⁻¹) ^ 2 = ε ^ 2 / (1 + ε ^ 2) := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le, div_eq_mul_inv]
        rw [h2]; field_simp [hpos.ne'] at h1 ⊢; linarith
      nlinarith [mul_nonneg hε.le hinv_pos.le]
    have hd1 : sphereDist (F.u a) (q_eps ε z) = r_ε := by
      dsimp [sphereDist, q_eps, r_ε]
      rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, (F.u a).2, one_pow,
        inner_smul_right, real_inner_comm, hemb_orth z.1, mul_zero, add_zero, mul_one]
    have hd2 : sphereDist (q_eps ε z) (embSphere emb z) = Real.pi / 2 - r_ε := by
      dsimp [sphereDist, q_eps, embSphere]
      have hz0 : inner ℝ (F.u a).1 (emb z.1) = 0 := by rw [real_inner_comm]; exact hemb_orth z.1
      rw [inner_smul_left, RCLike.conj_to_real, inner_add_left, hz0, zero_add,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, emb.norm_map, z.2,
        one_pow, mul_one, mul_comm, ← hsin_r, ← Real.cos_pi_div_two_sub]
      exact Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])
    exact ⟨hr_nn, hr_le, hd1, hd2⟩
  have hφ_q : ∀ (ε : ℝ), 0 < ε → φ (ι (q_eps ε y.1)) = ι₂ (q_eps ε (φ_Δ' y).1) := by
    intro ε hε
    obtain ⟨hr_nn, hr_le, hd1y, hd2y⟩ := hq_dist ε hε y.1
    obtain ⟨_, _, hd1φ, hd2φ⟩ := hq_dist ε hε (φ_Δ' y).1
    have htarget : φ (ι (embSphere emb y.1)) = ι₂ (embSphere emb (φ_Δ' y).1) := by
      have h1 : φ (ι' y.1).1 = (ι₂' (φ_Δ' y).1).1 := congrArg Subtype.val hφ'_y
      rwa [hι'_eq y.1, hι₂'_eq (φ_Δ' y).1] at h1
    have hη_dist : dZ η (ι₂ (embSphere emb (φ_Δ' y).1)) = Real.pi / 2 := by
      rw [← hι₂'_eq (φ_Δ' y).1]; exact (ι₂' (φ_Δ' y).1).2.1
    refine h_uniq η (ι₂ (embSphere emb (φ_Δ' y).1))
      (φ (ι (q_eps ε y.1))) (ι₂ (q_eps ε (φ_Δ' y).1))
      (Real.arccos ((Real.sqrt (1 + ε ^ 2))⁻¹)) ?_ hr_nn ?_ ?_ ?_ ?_ ?_
    · rw [hη_dist]; linarith [Real.pi_pos]
    · rw [hη_dist]; exact hr_le
    · calc dZ η (φ (ι (q_eps ε y.1)))
          = dZ (φ η) (φ (ι (q_eps ε y.1))) := by rw [hφ_η]
        _ = dZ η (ι (q_eps ε y.1)) := hφ_iso _ _
        _ = dZ (ι (F.u a)) (ι (q_eps ε y.1)) := by rw [hι_η]
        _ = sphereDist (F.u a) (q_eps ε y.1) := F.hA.2.2.2.1 ι hι _ _
        _ = _ := hd1y
    · rw [hη_dist, ← htarget, hφ_iso, F.hA.2.2.2.1 ι hι, hd2y]
    · calc dZ η (ι₂ (q_eps ε (φ_Δ' y).1))
          = dZ (ι₂ (F.u a)) (ι₂ (q_eps ε (φ_Δ' y).1)) := by rw [hι₂_η]
        _ = sphereDist (F.u a) (q_eps ε (φ_Δ' y).1) := F.hA.2.2.2.1 ι₂ hι₂ _ _
        _ = _ := hd1φ
    · rw [hη_dist, F.hA.2.2.2.1 ι₂ hι₂, hd2φ]
  -- By `F.hθ_orb` + `hφ_θ`, for every `n : ℕ` (`ε = n + 1`), there exists `w_n ∈ W` with
  -- `w_n (q_eps (n + 1) y.1) = q_eps (n + 1) (φ_Δ' y).1`.
  have hex_w : ∀ n : ℕ, ∃ w : W,
      applyOrth w.1 (q_eps ((n : ℝ) + 1) y.1) = q_eps ((n : ℝ) + 1) (φ_Δ' y).1 := by
    intro n
    have hε : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨w₁, hw₁, h1⟩ := F.hθ_orb ι hι (q_eps ((n : ℝ) + 1) y.1)
    obtain ⟨w₂, hw₂, h2⟩ := F.hθ_orb ι₂ hι₂ (q_eps ((n : ℝ) + 1) (φ_Δ' y).1)
    have hθ_eq : F.θ (ι (q_eps ((n : ℝ) + 1) y.1)) = F.θ (ι₂ (q_eps ((n : ℝ) + 1) (φ_Δ' y).1)) := by
      rw [← hφ_q _ hε, hφ_θ]
    rw [hθ_eq] at h1
    have h12 : applyOrth w₁ (q_eps ((n : ℝ) + 1) y.1) = applyOrth w₂ (q_eps ((n : ℝ) + 1) (φ_Δ' y).1) :=
      h1.symm.trans h2
    refine ⟨⟨w₂⁻¹, W.inv_mem hw₂⟩ * ⟨w₁, hw₁⟩, ?_⟩
    apply Subtype.ext
    have h12v : w₁ (q_eps ((n : ℝ) + 1) y.1).1 = w₂ (q_eps ((n : ℝ) + 1) (φ_Δ' y).1).1 :=
      congrArg Subtype.val h12
    change w₂.symm (w₁ (q_eps ((n : ℝ) + 1) y.1).1) = (q_eps ((n : ℝ) + 1) (φ_Δ' y).1).1
    rw [h12v]
    exact w₂.symm_apply_apply _
  -- By pigeonhole over the finite group `W`, two distinct `n₁ ≠ n₂` yield the same `w : W`.
  let f_w : ℕ → W := fun n => Classical.choose (hex_w n)
  have : Finite W := F.finite_W
  obtain ⟨n₁, n₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f_w
  let w : W := f_w n₁
  have hw_eq1 : w.1 ((F.u a).1 + ((n₁ : ℝ) + 1) • emb y.1.1) =
      (F.u a).1 + ((n₁ : ℝ) + 1) • emb (φ_Δ' y).1.1 := by
    have h := congrArg Subtype.val (Classical.choose_spec (hex_w n₁))
    change w.1 ((Real.sqrt (1 + ((n₁ : ℝ) + 1) ^ 2))⁻¹ • ((F.u a).1 + ((n₁ : ℝ) + 1) • emb y.1.1)) =
      (Real.sqrt (1 + ((n₁ : ℝ) + 1) ^ 2))⁻¹ • ((F.u a).1 + ((n₁ : ℝ) + 1) • emb (φ_Δ' y).1.1) at h
    rw [map_smul] at h
    exact smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') h
  have hw_eq2 : w.1 ((F.u a).1 + ((n₂ : ℝ) + 1) • emb y.1.1) =
      (F.u a).1 + ((n₂ : ℝ) + 1) • emb (φ_Δ' y).1.1 := by
    have h := congrArg Subtype.val (Classical.choose_spec (hex_w n₂))
    change (f_w n₂).1 ((Real.sqrt (1 + ((n₂ : ℝ) + 1) ^ 2))⁻¹ • ((F.u a).1 + ((n₂ : ℝ) + 1) • emb y.1.1)) =
      (Real.sqrt (1 + ((n₂ : ℝ) + 1) ^ 2))⁻¹ • ((F.u a).1 + ((n₂ : ℝ) + 1) • emb (φ_Δ' y).1.1) at h
    rw [← hfeq, map_smul] at h
    exact smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') h
  rw [map_add, map_smul] at hw_eq1 hw_eq2
  have hsub : (((n₁ : ℝ) + 1) - ((n₂ : ℝ) + 1)) • w.1 (emb y.1.1) =
      (((n₁ : ℝ) + 1) - ((n₂ : ℝ) + 1)) • emb (φ_Δ' y).1.1 := by
    have h := congrArg₂ (· - ·) hw_eq1 hw_eq2
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul] at h
    exact h
  have hdiff_ne : ((n₁ : ℝ) + 1) - ((n₂ : ℝ) + 1) ≠ 0 := by
    intro h0; exact hne (Nat.cast_injective (R := ℝ) (by linarith))
  have hw_emb : w.1 (emb y.1.1) = emb (φ_Δ' y).1.1 := smul_right_injective _ hdiff_ne hsub
  have hw_ua : w.1 (F.u a).1 = (F.u a).1 := by
    rw [hw_emb] at hw_eq1
    exact add_right_cancel hw_eq1
  -- Restrict `w` to `w' ∈ W'` and conclude `φ_Δ' y = y` by `F'.eq_of_mem_Δ_of_orbit`.
  let w' := restrictOrthFixing e w.1 (hS_fix w.1 hw_ua)
  have hw'_mem : w' ∈ equatorGroup W (F.u a) emb :=
    ⟨w.1, w.2, hw_ua, fun x => equatorEmb_restrictOrthFixing e w.1 _ x⟩
  have hw'_y : applyOrth w' y.1 = (φ_Δ' y).1 := by
    apply Subtype.ext
    apply emb.injective
    change emb (w' y.1.1) = emb (φ_Δ' y).1.1
    rw [equatorEmb_restrictOrthFixing, hw_emb]
  exact (F'.eq_of_mem_Δ_of_orbit (w := ⟨w', hw'_mem⟩) hw'_y).symm

/-- **Lemma `lem:equator_building` (Parts 1, 2, 3 bundled).** -/
theorem lemma_equator_building (heq : SphericalBuildingEquatorInputs)
    {Z : Type} {dZ : Z → Z → ℝ} {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (F : FullWeylData dZ W A)
    (h_uniq : ∀ (a b q₁ q₂ : Z) (r : ℝ),
      dZ a b < Real.pi → 0 ≤ r → r ≤ dZ a b →
      dZ a q₁ = r → dZ q₁ b = dZ a b - r →
      dZ a q₂ = r → dZ q₂ b = dZ a b - r → q₁ = q₂)
    (hd : 2 ≤ d) (a : Fin d) (η η' : Z) (hηη' : dZ η η' = Real.pi)
    (hη_apt : ∃ ι₀ ∈ A, ι₀ (F.u a) = η ∧ ι₀ ⟨-(F.u a).1, by simp [(F.u a).2]⟩ = η')
    (e : (Submodule.span ℝ {(F.u a).1})ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1))) :
    let emb := equatorEmb {(F.u a).1} e
    let W' := equatorGroup W (F.u a) emb
    let A' := equatorAtlas dZ η η' (F.u a) emb A
    IsFiniteReflectionGroup W' ∧
    IsKleinerLeebThickAtlas (fun p q : Subtype (BuildingLink dZ η η') => dZ p.1 q.1) W' A' ∧
    ∀ (F' : FullWeylData (fun p q : Subtype (BuildingLink dZ η η') => dZ p.1 q.1) W' A')
      (φ : Z ≃ Z), (∀ x y : Z, dZ (φ x) (φ y) = dZ x y) →
      (∀ x : Z, F.θ (φ x) = F.θ x) → φ η = η → φ η' = η' →
      ∃ φ' : Subtype (BuildingLink dZ η η') ≃ Subtype (BuildingLink dZ η η'),
        (∀ p, (φ' p).1 = φ p.1) ∧
        (∀ p q, dZ (φ' p).1 (φ' q).1 = dZ p.1 q.1) ∧
        (∀ p, F'.θ (φ' p) = F'.θ p) :=
  ⟨lemma_equator_building_part1 F a e,
   lemma_equator_building_part2 heq F hd a η η' hηη' hη_apt e,
   fun F' φ h1 h2 h3 h4 => lemma_equator_building_part3 F h_uniq a η η' e F' φ h1 h2 h3 h4⟩

end EquatorBuilding

/-! ### 4. Gram–Schmidt Orthonormalization and Iterated Equator Induction -/

section GramSchmidtAndIteratedEquators

/-- Recursive Gram–Schmidt orthonormalization of `u ∘ idx`, returning unit vectors in `SphereVec d`. -/
noncomputable def gsVecAux {d r : ℕ} (u : Fin d → SphereVec d) (idx : Fin r → Fin d) :
    (k : ℕ) → k < r → SphereVec d
  | k, hk =>
    let w : EuclideanSpace ℝ (Fin d) :=
      (u (idx ⟨k, hk⟩)).1 -
        ∑ j : Fin k, inner ℝ (u (idx ⟨k, hk⟩)).1 (gsVecAux u idx j.1 (lt_trans j.2 hk)).1 •
          (gsVecAux u idx j.1 (lt_trans j.2 hk)).1
    if h : ‖w‖ = 0 then u (idx ⟨k, hk⟩)
    else ⟨‖w‖⁻¹ • w, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ h]⟩

/-- Gram–Schmidt orthonormalization `gsVec u idx : Fin r → SphereVec d` of `u ∘ idx`. -/
noncomputable def gsVec {d r : ℕ} (u : Fin d → SphereVec d) (idx : Fin r → Fin d)
    (k : Fin r) : SphereVec d :=
  gsVecAux u idx k.1 k.2

/-- Prefix invariance of `gsVecAux`: only depends on values of `idx` at indices `≤ k`. -/
lemma gsVecAux_congr {d r₁ r₂ : ℕ} (u : Fin d → SphereVec d)
    (idx₁ : Fin r₁ → Fin d) (idx₂ : Fin r₂ → Fin d) :
    ∀ (k : ℕ) (hk₁ : k < r₁) (hk₂ : k < r₂),
      (∀ j : ℕ, (hj : j ≤ k) → idx₁ ⟨j, lt_of_le_of_lt hj hk₁⟩ = idx₂ ⟨j, lt_of_le_of_lt hj hk₂⟩) →
      gsVecAux u idx₁ k hk₁ = gsVecAux u idx₂ k hk₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk₁ hk₂ hagree
    unfold gsVecAux
    have hidx_k : idx₁ ⟨k, hk₁⟩ = idx₂ ⟨k, hk₂⟩ := hagree k le_rfl
    have hprev : ∀ j : Fin k,
        gsVecAux u idx₁ j.1 (lt_trans j.2 hk₁) = gsVecAux u idx₂ j.1 (lt_trans j.2 hk₂) :=
      fun j => ih j.1 j.2 (lt_trans j.2 hk₁) (lt_trans j.2 hk₂)
        (fun i hi => hagree i (le_trans hi (Nat.le_of_lt j.2)))
    simp only [hidx_k, hprev]

lemma gsVec_snoc_castSucc {d r : ℕ} (u : Fin d → SphereVec d)
    (idx : Fin r → Fin d) (b_new : Fin d) (k : Fin r) :
    gsVec u (Fin.snoc idx b_new) (Fin.castSucc k) = gsVec u idx k := by
  dsimp [gsVec]
  refine gsVecAux_congr u (Fin.snoc idx b_new) idx k.1 (Nat.lt_succ_of_lt k.2) k.2 fun j hj => ?_
  have hjr : j < r := lt_of_le_of_lt hj k.2
  have hcast : (⟨j, Nat.lt_succ_of_lt hjr⟩ : Fin (r + 1)) = Fin.castSucc ⟨j, hjr⟩ := rfl
  rw [hcast, Fin.snoc_castSucc]

lemma gsVec_prefix {d r k : ℕ} (hk : k ≤ r) (u : Fin d → SphereVec d)
    (idx : Fin r → Fin d) (j : Fin k) :
    gsVec u (fun a : Fin k => idx ⟨a.1, lt_of_lt_of_le a.2 hk⟩) j =
      gsVec u idx ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  dsimp [gsVec]
  exact gsVecAux_congr u _ idx j.1 j.2 (lt_of_lt_of_le j.2 hk) fun i _ => rfl

/-- Full specification of `gsVec` for dual vertices `u` and facet normals `n`:
orthonormality, positive inner product with `n (idx k)`, orthogonality to all `n b` with
`b ∉ {idx 0, ..., idx k}`, and span inclusion. -/
lemma gsVec_spec {d r : ℕ} {n u : Fin d → SphereVec d}
    (hu_orth : ∀ a b : Fin d, a ≠ b → inner ℝ (u a).1 (n b).1 = 0)
    (hu_pos : ∀ a : Fin d, 0 < inner ℝ (u a).1 (n a).1)
    {idx : Fin r → Fin d} (hidx : Function.Injective idx) :
    (∀ j k : Fin r, inner ℝ (gsVec u idx j).1 (gsVec u idx k).1 = if j = k then 1 else 0) ∧
    (∀ k : Fin r, 0 < inner ℝ (gsVec u idx k).1 (n (idx k)).1) ∧
    (∀ k : Fin r, ∀ b : Fin d, (∀ j : Fin r, j ≤ k → idx j ≠ b) →
      inner ℝ (gsVec u idx k).1 (n b).1 = 0) ∧
    (∀ k : Fin r, (gsVec u idx k).1 ∈
      Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) | ∃ j : Fin r, j ≤ k ∧ x = (u (idx j)).1}) := by
  suffices h : ∀ (m : ℕ) (hm : m < r),
      (∀ j : Fin m, inner ℝ (gsVecAux u idx j.1 (lt_trans j.2 hm)).1 (gsVecAux u idx m hm).1 = 0) ∧
      0 < inner ℝ (gsVecAux u idx m hm).1 (n (idx ⟨m, hm⟩)).1 ∧
      (∀ b : Fin d, (∀ j : Fin r, j.1 ≤ m → idx j ≠ b) →
        inner ℝ (gsVecAux u idx m hm).1 (n b).1 = 0) ∧
      (gsVecAux u idx m hm).1 ∈
        Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) | ∃ j : Fin r, j.1 ≤ m ∧ x = (u (idx j)).1} by
    refine ⟨?_, fun k => (h k.1 k.2).2.1, fun k b hb => (h k.1 k.2).2.2.1 b (fun j hj => hb j hj),
      fun k => (h k.1 k.2).2.2.2⟩
    intro j k
    by_cases hjk : j = k
    · subst hjk; simp [(gsVec u idx j).2]
    · simp only [hjk, ↓reduceIte]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · exact (h k.1 k.2).1 ⟨j.1, hlt⟩
      · rw [real_inner_comm]; exact (h j.1 j.2).1 ⟨k.1, hgt⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let w : EuclideanSpace ℝ (Fin d) :=
      (u (idx ⟨m, hm⟩)).1 -
        ∑ j : Fin m, inner ℝ (u (idx ⟨m, hm⟩)).1 (gsVecAux u idx j.1 (lt_trans j.2 hm)).1 •
          (gsVecAux u idx j.1 (lt_trans j.2 hm)).1
    have hw_orth_prev : ∀ j : Fin m,
        inner ℝ (gsVecAux u idx j.1 (lt_trans j.2 hm)).1 (n (idx ⟨m, hm⟩)).1 = 0 := fun j =>
      (ih j.1 j.2 (lt_trans j.2 hm)).2.2.1 (idx ⟨m, hm⟩) fun i hi hEq => by
        have := hidx hEq
        have : i.1 = m := congrArg Fin.val this
        omega
    have hw_inner_nm : inner ℝ w (n (idx ⟨m, hm⟩)).1 = inner ℝ (u (idx ⟨m, hm⟩)).1 (n (idx ⟨m, hm⟩)).1 := by
      dsimp [w]
      rw [inner_sub_left, sum_inner]
      have h0 : ∑ j : Fin m,
          inner ℝ (inner ℝ (u (idx ⟨m, hm⟩)).1 (gsVecAux u idx j.1 (lt_trans j.2 hm)).1 •
            (gsVecAux u idx j.1 (lt_trans j.2 hm)).1) (n (idx ⟨m, hm⟩)).1 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [inner_smul_left, RCLike.conj_to_real, hw_orth_prev j, mul_zero]
      rw [h0, sub_zero]
    have hw_ne : ‖w‖ ≠ 0 := by
      intro h0
      have hw0 : w = 0 := norm_eq_zero.mp h0
      rw [hw0, inner_zero_left] at hw_inner_nm
      linarith [hu_pos (idx ⟨m, hm⟩)]
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw_ne)
    have hgs_eq : (gsVecAux u idx m hm).1 = ‖w‖⁻¹ • w := by
      conv_lhs => unfold gsVecAux
      simp [w, hw_ne]
    -- Orthonormality among indices `< m`.
    have horth_lt : ∀ i j : Fin m,
        inner ℝ (gsVecAux u idx i.1 (lt_trans i.2 hm)).1
          (gsVecAux u idx j.1 (lt_trans j.2 hm)).1 = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [(gsVecAux u idx i.1 _).2]
      · simp only [hij, ↓reduceIte]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact (ih j.1 j.2 (lt_trans j.2 hm)).1 ⟨i.1, hlt⟩
        · rw [real_inner_comm]; exact (ih i.1 i.2 (lt_trans i.2 hm)).1 ⟨j.1, hgt⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      rw [hgs_eq, inner_smul_right]
      suffices h0 : inner ℝ (gsVecAux u idx j.1 (lt_trans j.2 hm)).1 w = 0 by rw [h0, mul_zero]
      dsimp [w]
      rw [inner_sub_right, inner_sum]
      have hterm : ∀ i : Fin m,
          inner ℝ (gsVecAux u idx j.1 (lt_trans j.2 hm)).1
            (inner ℝ (u (idx ⟨m, hm⟩)).1 (gsVecAux u idx i.1 (lt_trans i.2 hm)).1 •
              (gsVecAux u idx i.1 (lt_trans i.2 hm)).1) =
          if i = j then inner ℝ (u (idx ⟨m, hm⟩)).1 (gsVecAux u idx j.1 (lt_trans j.2 hm)).1 else 0 := by
        intro i
        rw [inner_smul_right, horth_lt j i]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hterm]
      simp [real_inner_comm]
    · rw [hgs_eq, inner_smul_left, RCLike.conj_to_real, hw_inner_nm]
      exact mul_pos (inv_pos.mpr hw_pos) (hu_pos _)
    · intro b hb
      rw [hgs_eq, inner_smul_left, RCLike.conj_to_real]
      suffices h0 : inner ℝ w (n b).1 = 0 by rw [h0, mul_zero]
      dsimp [w]
      rw [inner_sub_left, sum_inner, hu_orth (idx ⟨m, hm⟩) b (hb ⟨m, hm⟩ le_rfl)]
      have h0 : ∑ j : Fin m,
          inner ℝ (inner ℝ (u (idx ⟨m, hm⟩)).1 (gsVecAux u idx j.1 (lt_trans j.2 hm)).1 •
            (gsVecAux u idx j.1 (lt_trans j.2 hm)).1) (n b).1 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [inner_smul_left, RCLike.conj_to_real]
        have := (ih j.1 j.2 (lt_trans j.2 hm)).2.2.1 b (fun i hi => hb i (le_trans hi (Nat.le_of_lt j.2)))
        rw [this, mul_zero]
      rw [h0, sub_zero]
    · rw [hgs_eq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_))
      · exact Submodule.subset_span ⟨⟨m, hm⟩, le_rfl, rfl⟩
      · refine Submodule.smul_mem _ _ ?_
        have hsub : {x : EuclideanSpace ℝ (Fin d) | ∃ i : Fin r, i.1 ≤ j.1 ∧ x = (u (idx i)).1} ⊆
            {x : EuclideanSpace ℝ (Fin d) | ∃ i : Fin r, i.1 ≤ m ∧ x = (u (idx i)).1} :=
          fun x ⟨i, hi, hx⟩ => ⟨i, le_trans hi (Nat.le_of_lt j.2), hx⟩
        exact Submodule.span_mono hsub (ih j.1 j.2 (lt_trans j.2 hm)).2.2.2

/-- The span of `gsVec u idx` equals the span of `u ∘ idx`. -/
lemma span_gsVec_eq_span_u {d r : ℕ} {n u : Fin d → SphereVec d}
    (hu_orth : ∀ a b : Fin d, a ≠ b → inner ℝ (u a).1 (n b).1 = 0)
    (hu_pos : ∀ a : Fin d, 0 < inner ℝ (u a).1 (n a).1)
    {idx : Fin r → Fin d} (hidx : Function.Injective idx) :
    Submodule.span ℝ (Set.range fun a : Fin r => (gsVec u idx a).1) =
    Submodule.span ℝ (Set.range fun a : Fin r => (u (idx a)).1) := by
  have hspec := gsVec_spec hu_orth hu_pos hidx
  have hle : Submodule.span ℝ (Set.range fun a : Fin r => (gsVec u idx a).1) ≤
      Submodule.span ℝ (Set.range fun a : Fin r => (u (idx a)).1) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Submodule.span_mono ?_ (hspec.2.2.2 k)
    rintro _ ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hli_gs : LinearIndependent ℝ (fun a : Fin r => (gsVec u idx a).1) :=
    (orthonormal_iff_ite.mpr hspec.1).linearIndependent
  have hli_u : LinearIndependent ℝ (fun a : Fin r => (u (idx a)).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h0 : inner ℝ (∑ j : Fin r, c j • (u (idx j)).1) (n (idx a)).1 = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at h0
    have hterm : ∀ j : Fin r, inner ℝ (c j • (u (idx j)).1) (n (idx a)).1 =
        if j = a then c a * inner ℝ (u (idx a)).1 (n (idx a)).1 else 0 := by
      intro j
      rw [inner_smul_left, RCLike.conj_to_real]
      by_cases hja : j = a
      · subst hja; simp
      · simp [hja, hu_orth (idx j) (idx a) (fun h => hja (hidx h))]
    simp_rw [hterm] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hu_pos (idx a)).ne'
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card hli_gs, finrank_span_eq_card hli_u]

/-- Existence of a linear isometry equivalence `(span (range gsVec))ᗮ ≃ₗᵢ ℝ^{d - r}`. -/
lemma exists_iterated_equator_equiv {d r : ℕ} {n u : Fin d → SphereVec d}
    (hu_orth : ∀ a b : Fin d, a ≠ b → inner ℝ (u a).1 (n b).1 = 0)
    (hu_pos : ∀ a : Fin d, 0 < inner ℝ (u a).1 (n a).1)
    {idx : Fin r → Fin d} (hidx : Function.Injective idx) :
    Nonempty ((Submodule.span ℝ (Set.range fun a : Fin r => (gsVec u idx a).1))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d - r))) := by
  let K := Submodule.span ℝ (Set.range fun a : Fin r => (gsVec u idx a).1)
  have hli : LinearIndependent ℝ (fun a : Fin r => (gsVec u idx a).1) :=
    (orthonormal_iff_ite.mpr (gsVec_spec hu_orth hu_pos hidx).1).linearIndependent
  have hfinK : Module.finrank ℝ K = r := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsum : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = d := by
    have := Submodule.finrank_add_finrank_orthogonal K
    simpa using this
  have hfinK_orth : Module.finrank ℝ Kᗮ = d - r := by omega
  let bK := stdOrthonormalBasis ℝ Kᗮ
  exact ⟨bK.repr.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ Kᗮ)) ℝ |> fun _ =>
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfinK_orth))⟩

lemma fin_snoc_injective {α : Type*} {r : ℕ} {f : Fin r → α}
    (hf : Function.Injective f) {b : α} (hb : b ∉ Set.range f) :
    Function.Injective (Fin.snoc f b) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      exfalso; apply hb
      exact ⟨j', by simpa [Fin.snoc_last, Fin.snoc_castSucc] using hij.symm⟩
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      exfalso; apply hb
      exact ⟨i', by simpa [Fin.snoc_last, Fin.snoc_castSucc] using hij⟩
    | cast j' =>
      simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hf hij)

/-- Uniqueness characterization of the `(r+1)`-th Gram–Schmidt vector `gsVec u (Fin.snoc idx b_new) (Fin.last r)`. -/
lemma gsVec_snoc_last_unique {d r : ℕ} {n u : Fin d → SphereVec d}
    (hn_li : LinearIndependent ℝ (fun a => (n a).1))
    (hu_orth : ∀ a b : Fin d, a ≠ b → inner ℝ (u a).1 (n b).1 = 0)
    (hu_pos : ∀ a : Fin d, 0 < inner ℝ (u a).1 (n a).1)
    {idx : Fin r → Fin d} (hidx : Function.Injective idx)
    {b_new : Fin d} (hb_new : b_new ∉ Set.range idx)
    (v : SphereVec d)
    (hv_orth_gs : ∀ a : Fin r, inner ℝ v.1 (gsVec u idx a).1 = 0)
    (hv_orth_n : ∀ b : Fin d, b ≠ b_new → b ∉ Set.range idx → inner ℝ v.1 (n b).1 = 0)
    (hv_pos : 0 < inner ℝ v.1 (n b_new).1) :
    v = gsVec u (Fin.snoc idx b_new) (Fin.last r) := by
  have hidx_ext : Function.Injective (Fin.snoc idx b_new) := fin_snoc_injective hidx hb_new
  have : Nonempty (Fin d) := ⟨b_new⟩
  have hspan_n : Submodule.span ℝ (Set.range fun a : Fin d => (n a).1) = ⊤ := by
    have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp
    have hb := (basisOfLinearIndependentOfCardEqFinrank hn_li hcard).span_eq
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at hb
  have hexpand : ∀ x : EuclideanSpace ℝ (Fin d),
      x = ∑ b : Fin d, (inner ℝ x (n b).1 / inner ℝ (u b).1 (n b).1) • (u b).1 := by
    intro x
    have horth : ∀ k : Fin d,
        inner ℝ (x - ∑ b : Fin d, (inner ℝ x (n b).1 / inner ℝ (u b).1 (n b).1) • (u b).1)
          (n k).1 = 0 := by
      intro k
      rw [inner_sub_left, sum_inner]
      have hterm : ∀ b : Fin d,
          inner ℝ ((inner ℝ x (n b).1 / inner ℝ (u b).1 (n b).1) • (u b).1) (n k).1 =
            if b = k then inner ℝ x (n k).1 else 0 := by
        intro b
        rw [inner_smul_left, RCLike.conj_to_real]
        by_cases hbk : b = k
        · subst hbk; simp [div_mul_cancel₀ _ (hu_pos b).ne']
        · simp [hbk, hu_orth b k hbk]
      simp_rw [hterm]; simp
    have h0 : ∀ y : EuclideanSpace ℝ (Fin d),
        inner ℝ (x - ∑ b : Fin d, (inner ℝ x (n b).1 / inner ℝ (u b).1 (n b).1) • (u b).1) y = 0 := by
      intro y
      have hy : y ∈ Submodule.span ℝ (Set.range fun a : Fin d => (n a).1) := by
        rw [hspan_n]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩; exact horth k
      · simp
      · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (h0 _))
  -- Both `v` and `v_gs := gsVec u (Fin.snoc idx b_new) (Fin.last r)` lie in
  -- `span {gsVec 0, ..., gsVec (r-1), u b_new}` and are orthogonal to `gsVec 0, ..., gsVec (r-1)`.
  let v_gs := gsVec u (Fin.snoc idx b_new) (Fin.last r)
  have hspec_ext := gsVec_spec hu_orth hu_pos hidx_ext
  have hspec := gsVec_spec hu_orth hu_pos hidx
  have hv_mem : v.1 ∈ Submodule.span ℝ
      (Set.range fun a : Fin (r + 1) => (u ((Fin.snoc idx b_new : Fin (r + 1) → Fin d) a)).1) := by
    rw [hexpand v.1]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases h1 : b = b_new
    · subst h1
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last r, by simp⟩)
    · by_cases h2 : b ∈ Set.range idx
      · rcases h2 with ⟨a, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castSucc a, by simp⟩)
      · rw [hv_orth_n b h1 h2, zero_div, zero_smul]; exact Submodule.zero_mem _
  -- Since `span (range (u ∘ snoc)) = span (range (gsVec ∘ snoc))`, expand `v.1` in the orthonormal
  -- basis `gsVec u (Fin.snoc idx b_new)`.
  rw [← span_gsVec_eq_span_u hu_orth hu_pos hidx_ext] at hv_mem
  have hv_in_line : ∃ c : ℝ, v.1 = c • v_gs.1 := by
    -- Express `v.1` as a linear combination of `gsVec_ext`; all `castSucc` coefficients vanish by orthogonality.
    have hex_comb : ∃ f : Fin (r + 1) → ℝ, v.1 = ∑ a : Fin (r + 1), f a • (gsVec u (Fin.snoc idx b_new) a).1 := by
      have hmem' := (Finsupp.mem_span_range_iff_exists_finsupp).mp hv_mem
      rcases hmem' with ⟨c, hc⟩
      exact ⟨c, by rw [← hc]; exact Finsupp.sum_fintype c _ (fun _ => zero_smul _ _)⟩
    rcases hex_comb with ⟨f, hf⟩
    have hf_zero : ∀ a : Fin r, f (Fin.castSucc a) = 0 := by
      intro a
      have h0 : inner ℝ v.1 (gsVec u idx a).1 = 0 := hv_orth_gs a
      rw [hf, sum_inner] at h0
      have hterm : ∀ j : Fin (r + 1),
          inner ℝ (f j • (gsVec u (Fin.snoc idx b_new) j).1) (gsVec u idx a).1 =
            if j = Fin.castSucc a then f (Fin.castSucc a) else 0 := by
        intro j
        rw [inner_smul_left, RCLike.conj_to_real, ← gsVec_snoc_castSucc u idx b_new a, hspec_ext.1 j (Fin.castSucc a)]
        split_ifs with hja
        · subst hja; simp
        · simp
      simp_rw [hterm] at h0
      simpa using h0
    refine ⟨f (Fin.last r), ?_⟩
    rw [hf, Fin.sum_univ_castSucc]
    have hsum0 : ∑ a : Fin r, f (Fin.castSucc a) • (gsVec u (Fin.snoc idx b_new) (Fin.castSucc a)).1 = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hf_zero a, zero_smul]
    rw [hsum0, zero_add]
  rcases hv_in_line with ⟨c, hc⟩
  have hc_pos : 0 < c := by
    have h1 : 0 < inner ℝ v.1 (n b_new).1 := hv_pos
    rw [hc, inner_smul_left, RCLike.conj_to_real] at h1
    have h2 : 0 < inner ℝ v_gs.1 (n b_new).1 := by
      simpa [v_gs, Fin.snoc_last] using hspec_ext.2.1 (Fin.last r)
    nlinarith
  have hc_one : c = 1 := by
    have h1 := v.2
    rw [hc, norm_smul, Real.norm_of_nonneg hc_pos.le, v_gs.2, mul_one] at h1
    exact h1
  exact Subtype.ext (by rw [hc, hc_one, one_smul])

/-- Iterated equator (intersection of links of `η a, η' a` for `a : Fin r`). -/
def IteratedLink {Z : Type*} (dZ : Z → Z → ℝ) {r : ℕ} (η η' : Fin r → Z) : Set Z :=
  {q : Z | ∀ a : Fin r, q ∈ BuildingLink dZ (η a) (η' a)}

/-- Iterated equator reflection group `W_r` fixing `vs a` for all `a : Fin r`. -/
def iteratedEquatorGroup {d r m : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (vs : Fin r → SphereVec d)
    (emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Subgroup (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) where
  carrier := {w' | ∃ w ∈ W, (∀ a : Fin r, w (vs a).1 = (vs a).1) ∧ ∀ x, emb (w' x) = w (emb x)}
  one_mem' := ⟨1, W.one_mem, fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨wa, hwa, hva, ha⟩ ⟨wb, hwb, hvb, hb⟩
    exact ⟨wa * wb, W.mul_mem hwa hwb,
      fun i => by change wa (wb (vs i).1) = (vs i).1; rw [hvb i, hva i],
      fun x => by change emb (a (b x)) = wa (wb (emb x)); rw [ha, hb]⟩
  inv_mem' := by
    rintro a ⟨wa, hwa, hva, ha⟩
    refine ⟨wa⁻¹, W.inv_mem hwa, fun i => ?_, fun x => ?_⟩
    · apply wa.injective; change wa (wa.symm (vs i).1) = wa (vs i).1
      rw [wa.apply_symm_apply, hva i]
    · apply wa.injective
      change wa (emb (a.symm x)) = wa (wa.symm (emb x))
      rw [← ha (a.symm x), a.apply_symm_apply, wa.apply_symm_apply]

/-- Iterated equator atlas `A_r` of charts restricting `ι ∈ A` with `(vs a, -vs a) ↦ (η a, η' a)`. -/
def iteratedEquatorAtlas {Z : Type*} (dZ : Z → Z → ℝ) {d r m : ℕ}
    (η η' : Fin r → Z) (vs : Fin r → SphereVec d)
    (emb : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (A : Set (SphereVec d → Z)) :
    Set (SphereVec m → Subtype (IteratedLink dZ η η')) :=
  {ι' | ∃ ι ∈ A, (∀ a : Fin r, ι (vs a) = η a ∧ ι ⟨-(vs a).1, by simp [(vs a).2]⟩ = η' a) ∧
    ∀ x : SphereVec m, (ι' x).1 = ι (embSphere emb x)}

/-- Chamber alignment & vertex matching on the iterated equator `E_r`:
for ANY `FullWeylData` `F_r` on `(W_r, A_r)`, there exists `w₀' : W_r` aligning `F_r.Δ` with the
standard chamber `Δ_std_r = {x | ∀ b ∉ range idx, 0 ≤ inner (emb_r x) (F.n b)}`, and matching the
vertices `w₀' (F_r.u k)` bijectively with the next Gram–Schmidt vectors `gsVec_ext (Fin.last r)`
over `b_new ∉ Set.range idx`. -/
theorem iterated_chamber_align_and_vertex {Z : Type*} {dZ : Z → Z → ℝ} {d r : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → Z)} (F : FullWeylData dZ W A)
    (hr : r < d) (idx : Fin r → Fin d) (hidx : Function.Injective idx)
    (η η' : Fin r → Z)
    (e_r : (Submodule.span ℝ (Set.range fun a : Fin r => (gsVec F.u idx a).1))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d - r)))
    (F_r : FullWeylData (fun p q : Subtype (IteratedLink dZ η η') => dZ p.1 q.1)
      (iteratedEquatorGroup W (gsVec F.u idx) (equatorEmb _ e_r))
      (iteratedEquatorAtlas dZ η η' (gsVec F.u idx) (equatorEmb _ e_r) A)) :
    let emb_r := equatorEmb (Set.range fun a : Fin r => (gsVec F.u idx a).1) e_r
    let W_r := iteratedEquatorGroup W (gsVec F.u idx) emb_r
    ∃ w₀' : W_r,
      (∀ x : SphereVec (d - r),
        x ∈ applyOrth w₀'.1 '' F_r.Δ ↔
          ∀ b : Fin d, b ∉ Set.range idx → 0 ≤ inner ℝ (emb_r x.1) (F.n b).1) ∧
      (∀ k : Fin (d - r), ∃ (b_new : Fin d), b_new ∉ Set.range idx ∧
        emb_r (w₀'.1 (F_r.u k).1) = (gsVec F.u (Fin.snoc idx b_new) (Fin.last r)).1) ∧
      (∀ b_new : Fin d, b_new ∉ Set.range idx → ∃ k : Fin (d - r),
        emb_r (w₀'.1 (F_r.u k).1) = (gsVec F.u (Fin.snoc idx b_new) (Fin.last r)).1) := by
  classical
  intro emb_r W_r
  have hspec := gsVec_spec F.hu_orth F.hu_pos hidx
  have hS_fix : ∀ w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ a : Fin r, w (gsVec F.u idx a).1 = (gsVec F.u idx a).1) →
      ∀ s ∈ Set.range (fun a : Fin r => (gsVec F.u idx a).1), w s = s := by
    rintro w hw _ ⟨a, rfl⟩; exact hw a
  have hnb_mem : ∀ b : Fin d, b ∉ Set.range idx →
      (F.n b).1 ∈ (Submodule.span ℝ (Set.range fun a : Fin r => (gsVec F.u idx a).1))ᗮ := by
    intro b hb
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, rfl⟩
      exact hspec.2.2.1 a b (fun j _ hj => hb ⟨j, hj⟩)
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
  let n_sub : (b : Fin d) → b ∉ Set.range idx → EuclideanSpace ℝ (Fin (d - r)) :=
    fun b hb => e_r ⟨(F.n b).1, hnb_mem b hb⟩
  have hemb_n : ∀ b (hb : b ∉ Set.range idx), emb_r (n_sub b hb) = (F.n b).1 := fun b hb =>
    equatorEmb_e_apply e_r ⟨(F.n b).1, hnb_mem b hb⟩
  have hnorm_n : ∀ b (hb : b ∉ Set.range idx), ‖n_sub b hb‖ = 1 := fun b hb => by
    have := emb_r.norm_map (n_sub b hb)
    rw [hemb_n b hb, (F.n b).2] at this; exact this.symm
  -- Reflection `r'_b ∈ W_r` across `n_sub b hb` for each `b ∉ Set.range idx`.
  have hrefl_b : ∀ b (hb : b ∉ Set.range idx),
      ∃ r' ∈ W_r, ∀ x, r' x = x - (2 * inner ℝ x (n_sub b hb)) • n_sub b hb := by
    intro b hb
    have hfix_b : ∀ a : Fin r, (F.cs.simple b).1 (gsVec F.u idx a).1 = (gsVec F.u idx a).1 := by
      intro a
      rw [F.hsimple_refl b, hspec.2.2.1 a b (fun j _ hj => hb ⟨j, hj⟩),
        mul_zero, zero_div, zero_smul, sub_zero]
    let r' := restrictOrthFixing e_r (F.cs.simple b).1 (hS_fix _ hfix_b)
    refine ⟨r', ⟨(F.cs.simple b).1, (F.cs.simple b).2, hfix_b,
      fun x => equatorEmb_restrictOrthFixing e_r _ _ x⟩, fun x => ?_⟩
    apply emb_r.injective
    rw [equatorEmb_restrictOrthFixing, F.hsimple_refl b, map_sub, map_smul, (F.n b).2, one_pow,
      div_one, ← hemb_n b hb, emb_r.inner_map_map]
  have hwall_n : ∀ b (hb : b ∉ Set.range idx), IsWallNormal W_r (n_sub b hb) := by
    intro b hb
    obtain ⟨r', hr'W, hr'⟩ := hrefl_b b hb
    refine ⟨fun h0 => by have := hnorm_n b hb; rw [h0, norm_zero] at this; norm_num at this,
      r', hr'W, fun x => ?_⟩
    rw [hr' x, hnorm_n b hb, one_pow, div_one]
  -- Define standard candidate vertices `u_std b := e_r ⟨gsVec_ext (Fin.last r), _⟩` for `b ∉ range idx`.
  have hidx_ext : ∀ b (hb : b ∉ Set.range idx), Function.Injective (Fin.snoc idx b) := fun _ hb =>
    fin_snoc_injective hidx hb
  have hu_std_mem : ∀ b (hb : b ∉ Set.range idx),
      (gsVec F.u (Fin.snoc idx b) (Fin.last r)).1 ∈
        (Submodule.span ℝ (Set.range fun a : Fin r => (gsVec F.u idx a).1))ᗮ := by
    intro b hb
    have hsp := gsVec_spec F.hu_orth F.hu_pos (hidx_ext b hb)
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, rfl⟩
      dsimp only
      rw [← gsVec_snoc_castSucc F.u idx b a, hsp.1 (Fin.castSucc a) (Fin.last r)]
      simp [Fin.castSucc_ne_last]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
  let remFin : Finset (Fin d) := Finset.univ.filter (fun b => b ∉ Set.range idx)
  let u_std : (b : Fin d) → b ∉ Set.range idx → SphereVec (d - r) := fun b hb =>
    ⟨e_r ⟨(gsVec F.u (Fin.snoc idx b) (Fin.last r)).1, hu_std_mem b hb⟩, by simp [(gsVec _ _ _).2]⟩
  have hemb_u_std : ∀ b (hb : b ∉ Set.range idx),
      emb_r (u_std b hb).1 = (gsVec F.u (Fin.snoc idx b) (Fin.last r)).1 := fun b hb =>
    equatorEmb_e_apply e_r _
  have hu_std_inner_pos : ∀ b (hb : b ∉ Set.range idx), 0 < inner ℝ (u_std b hb).1 (n_sub b hb) := by
    intro b hb
    rw [← emb_r.inner_map_map, hemb_u_std b hb, hemb_n b hb]
    have hsp := gsVec_spec F.hu_orth F.hu_pos (hidx_ext b hb)
    simpa [Fin.snoc_last] using hsp.2.1 (Fin.last r)
  have hu_std_inner_zero : ∀ b (hb : b ∉ Set.range idx) c (hc : c ∉ Set.range idx),
      b ≠ c → inner ℝ (u_std b hb).1 (n_sub c hc) = 0 := by
    intro b hb c hc hbc
    rw [← emb_r.inner_map_map, hemb_u_std b hb, hemb_n c hc]
    have hsp := gsVec_spec F.hu_orth F.hu_pos (hidx_ext b hb)
    refine hsp.2.2.1 (Fin.last r) c fun j _ hj => ?_
    refine Fin.lastCases ?_ (fun j' => ?_) j hj
    · simp [Fin.snoc_last]; exact hbc
    · simp [Fin.snoc_castSucc]; intro h; exact hc ⟨j', h⟩
  -- Define `p_std := ∑ b ∈ remFin, u_std b` and maximize `w' ↦ inner p_std (w' F_r.v₀)` over `W_r`.
  let p_std : EuclideanSpace ℝ (Fin (d - r)) :=
    ∑ b : remFin, (u_std b.1 (Finset.mem_filter.mp b.2).2).1
  have hp_pos : ∀ b (hb : b ∉ Set.range idx), 0 < inner ℝ p_std (n_sub b hb) := by
    intro b hb
    dsimp [p_std]
    rw [sum_inner]
    have hmem_b : b ∈ remFin := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
    rw [Finset.sum_eq_single ⟨b, hmem_b⟩]
    · exact hu_std_inner_pos b hb
    · intro c _ hcb
      exact hu_std_inner_zero c.1 (Finset.mem_filter.mp c.2).2 b hb
        (fun h => hcb (Subtype.ext h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have : Finite W_r := F_r.finite_W
  have : Fintype W_r := Fintype.ofFinite W_r
  obtain ⟨w₀', _, hw₀'_max⟩ :=
    Finset.univ.exists_max_image (fun w' : W_r => inner ℝ p_std (w'.1 F_r.v₀.1)) Finset.univ_nonempty
  -- Step 1: `applyOrth w₀'.1 '' F_r.Δ ⊆ Δ_std_r`.
  have hw₀'_v₀_nn : ∀ b (hb : b ∉ Set.range idx), 0 ≤ inner ℝ (w₀'.1 F_r.v₀.1) (n_sub b hb) := by
    intro b hb
    obtain ⟨r', hr'W, hr'_eq⟩ := hrefl_b b hb
    have hle := hw₀'_max (⟨r', hr'W⟩ * w₀') (Finset.mem_univ _)
    change inner ℝ p_std (r' (w₀'.1 F_r.v₀.1)) ≤ inner ℝ p_std (w₀'.1 F_r.v₀.1) at hle
    rw [hr'_eq, inner_sub_right, inner_smul_right] at hle
    have hmul : 0 ≤ 2 * inner ℝ (w₀'.1 F_r.v₀.1) (n_sub b hb) * inner ℝ p_std (n_sub b hb) := by
      linarith
    nlinarith [hp_pos b hb]
  have hsub_fwd : ∀ x ∈ applyOrth w₀'.1 '' F_r.Δ,
      ∀ b : Fin d, b ∉ Set.range idx → 0 ≤ inner ℝ (emb_r x.1) (F.n b).1 := by
    rintro _ ⟨x, hx, rfl⟩ b hb
    have hwall_conj : IsWallNormal W_r (w₀'.1.symm (n_sub b hb)) := by
      rcases hwall_n b hb with ⟨hne, r', hr'W, hrefl⟩
      refine ⟨fun h0 => hne (w₀'.1.symm.injective (by simpa using h0)),
        w₀'.1⁻¹ * r' * w₀'.1, W_r.mul_mem (W_r.mul_mem (W_r.inv_mem w₀'.2) hr'W) w₀'.2, fun v => ?_⟩
      change w₀'.1.symm (r' (w₀'.1 v)) = _
      rw [hrefl (w₀'.1 v), map_sub, map_smul, w₀'.1.symm_apply_apply, w₀'.1.symm.norm_map]
      have hin : inner ℝ (w₀'.1 v) (n_sub b hb) = inner ℝ v (w₀'.1.symm (n_sub b hb)) := by
        simpa using w₀'.1.inner_map_map v (w₀'.1.symm (n_sub b hb))
      rw [hin]
    have hpos_v₀ : 0 ≤ inner ℝ F_r.v₀.1 (w₀'.1.symm (n_sub b hb)) := by
      have hin : inner ℝ F_r.v₀.1 (w₀'.1.symm (n_sub b hb)) = inner ℝ (w₀'.1 F_r.v₀.1) (n_sub b hb) := by
        simpa using (w₀'.1.inner_map_map F_r.v₀.1 (w₀'.1.symm (n_sub b hb))).symm
      rw [hin]; exact hw₀'_v₀_nn b hb
    have hx_nn := hx (w₀'.1.symm (n_sub b hb)) hwall_conj hpos_v₀
    have hin_x : inner ℝ (emb_r (w₀'.1 x.1)) (F.n b).1 = inner ℝ x.1 (w₀'.1.symm (n_sub b hb)) := by
      rw [← hemb_n b hb, emb_r.inner_map_map]
      simpa using w₀'.1.inner_map_map x.1 (w₀'.1.symm (n_sub b hb))
    rw [applyOrth, hin_x]; exact hx_nn
  -- Step 2: `Δ_std_r ⊆ applyOrth w₀'.1 '' F_r.Δ`.
  have hlift_wall : ∀ α' : EuclideanSpace ℝ (Fin (d - r)),
      IsWallNormal W_r α' → IsWallNormal W (emb_r α') := by
    rintro α' ⟨hα'_ne, r', ⟨g, hgW, hg_fix, hg_eq⟩, hrefl'⟩
    refine ⟨fun h0 => hα'_ne (emb_r.injective (by simpa using h0)), g, hgW, fun y => ?_⟩
    -- Decompose `y = y_par + y_perp` with `y_par ∈ span (range gsVec)`, `y_perp ∈ (span (range gsVec))ᗮ`.
    let y_par : EuclideanSpace ℝ (Fin d) := ∑ a : Fin r, inner ℝ y (gsVec F.u idx a).1 • (gsVec F.u idx a).1
    let y_perp : EuclideanSpace ℝ (Fin d) := y - y_par
    have hy_par_fix : g y_par = y_par := by
      dsimp [y_par]; rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hg_fix a]
    have hy_par_orth : inner ℝ y_par (emb_r α') = 0 := by
      dsimp [y_par]; rw [sum_inner]
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : inner ℝ (gsVec F.u idx a).1 (emb_r α') = 0 := by
        rw [real_inner_comm]; exact equatorEmb_orth e_r ⟨a, rfl⟩ α'
      rw [inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
    have hy_perp_mem : y_perp ∈ (Submodule.span ℝ (Set.range fun a : Fin r => (gsVec F.u idx a).1))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, rfl⟩
        dsimp [y_perp, y_par]
        rw [inner_sub_right, inner_sum]
        have hterm : ∀ j : Fin r,
            inner ℝ (gsVec F.u idx a).1 (inner ℝ y (gsVec F.u idx j).1 • (gsVec F.u idx j).1) =
              if j = a then inner ℝ y (gsVec F.u idx a).1 else 0 := by
          intro j
          rw [inner_smul_right, hspec.1 a j]
          by_cases hja : j = a
          · subst hja; simp
          · simp [hja, Ne.symm hja]
        simp_rw [hterm]
        simp [real_inner_comm]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]
    let x := e_r ⟨y_perp, hy_perp_mem⟩
    have hx_emb : emb_r x = y_perp := equatorEmb_e_apply e_r ⟨y_perp, hy_perp_mem⟩
    have hy_dec : y = y_par + emb_r x := by rw [hx_emb]; dsimp [y_perp]; abel
    have hin : inner ℝ y (emb_r α') = inner ℝ x α' := by
      rw [hy_dec, inner_add_left, hy_par_orth, zero_add, emb_r.inner_map_map]
    conv_lhs => rw [hy_dec]
    rw [map_add, hy_par_fix, ← hg_eq x, hrefl' x, map_sub, map_smul, ← add_sub_assoc,
      ← hy_dec, ← hin, emb_r.norm_map]
  -- Helper: for any `x ∈ Δ_std_r`, `s₀ + ε • emb_r x` (normalized) lies in `F.Δ` for tiny `ε > 0`.
  let s₀ : EuclideanSpace ℝ (Fin d) := ∑ a : Fin r, (F.u (idx a)).1
  have hs₀_orth_emb : ∀ z : EuclideanSpace ℝ (Fin (d - r)), inner ℝ s₀ (emb_r z) = 0 := by
    intro z
    have hs₀_mem : s₀ ∈ Submodule.span ℝ (Set.range fun a : Fin r => (gsVec F.u idx a).1) := by
      rw [span_gsVec_eq_span_u F.hu_orth F.hu_pos hidx]
      exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨a, rfl⟩
    exact ((e_r.symm z).2 s₀ hs₀_mem)
  have hs₀_inner_idx : ∀ a : Fin r, inner ℝ s₀ (F.n (idx a)).1 = inner ℝ (F.u (idx a)).1 (F.n (idx a)).1 := by
    intro a
    dsimp [s₀]; rw [sum_inner]
    refine Finset.sum_eq_single a (fun j _ hja => ?_) (fun h => absurd (Finset.mem_univ a) h)
    exact F.hu_orth (idx j) (idx a) (fun h => hja (hidx h))
  have hs₀_inner_rem : ∀ b : Fin d, b ∉ Set.range idx → inner ℝ s₀ (F.n b).1 = 0 := by
    intro b hb
    dsimp [s₀]; rw [sum_inner]
    exact Finset.sum_eq_zero fun a _ => F.hu_orth (idx a) b (fun h => hb ⟨a, h⟩)
  have hex_pert : ∀ x : SphereVec (d - r),
      (∀ b : Fin d, b ∉ Set.range idx → 0 ≤ inner ℝ (emb_r x.1) (F.n b).1) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ z : SphereVec d, z ∈ F.Δ ∧
        ∃ c : ℝ, 0 < c ∧ z.1 = c • (s₀ + ε • emb_r x.1) := by
    intro x hx
    -- Pick `ε > 0` smaller than `(inner (u (idx a)) (n (idx a))) / (1 + |inner (emb_r x) (n (idx a))|)` for all `a`.
    let B : ℝ := 1 + ∑ a : Fin r, |inner ℝ (emb_r x.1) (F.n (idx a)).1|
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ a : Fin r, |inner ℝ (emb_r x.1) (F.n (idx a)).1| :=
        Finset.sum_nonneg fun a _ => abs_nonneg _
      linarith
    have hex_m : ∃ m : ℝ, 0 < m ∧ ∀ a : Fin r, m ≤ inner ℝ (F.u (idx a)).1 (F.n (idx a)).1 := by
      by_cases hr0 : r = 0
      · subst hr0; exact ⟨1, one_pos, fun a => Fin.elim0 a⟩
      · have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr0⟩⟩
        obtain ⟨a₀, _, ha₀⟩ := Finset.univ.exists_min_image
          (fun a : Fin r => inner ℝ (F.u (idx a)).1 (F.n (idx a)).1) Finset.univ_nonempty
        exact ⟨inner ℝ (F.u (idx a₀)).1 (F.n (idx a₀)).1, F.hu_pos _, fun a => ha₀ a (Finset.mem_univ a)⟩
    obtain ⟨m, hm_pos, hm_le⟩ := hex_m
    let ε : ℝ := m / (2 * B)
    have hε_pos : 0 < ε := div_pos hm_pos (by linarith)
    let v_vec := s₀ + ε • emb_r x.1
    have hv_ne : v_vec ≠ 0 := by
      intro h0
      have h1 : inner ℝ v_vec (emb_r x.1) = 0 := by rw [h0, inner_zero_left]
      dsimp [v_vec] at h1
      rw [inner_add_left, hs₀_orth_emb x.1, zero_add, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, emb_r.norm_map, x.2, one_pow, mul_one] at h1
      linarith
    have hv_norm_pos : 0 < ‖v_vec‖ := norm_pos_iff.mpr hv_ne
    let z : SphereVec d := ⟨‖v_vec‖⁻¹ • v_vec, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
        inv_mul_cancel₀ hv_norm_pos.ne']⟩
    refine ⟨ε, hε_pos, z, ?_, ‖v_vec‖⁻¹, inv_pos.mpr hv_norm_pos, rfl⟩
    rw [F.hΔ_iff]
    intro b
    dsimp [z, v_vec]
    rw [inner_smul_left, RCLike.conj_to_real]
    refine mul_nonneg (inv_nonneg.mpr hv_norm_pos.le) ?_
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    by_cases hb : b ∈ Set.range idx
    · rcases hb with ⟨a, rfl⟩
      rw [hs₀_inner_idx a]
      have hterm_le : |inner ℝ (emb_r x.1) (F.n (idx a)).1| ≤ B := by
        have h1 : |inner ℝ (emb_r x.1) (F.n (idx a)).1| ≤
            ∑ j : Fin r, |inner ℝ (emb_r x.1) (F.n (idx j)).1| :=
          Finset.single_le_sum (f := fun j => |inner ℝ (emb_r x.1) (F.n (idx j)).1|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ a)
        linarith
      have hmul_le : ε * |inner ℝ (emb_r x.1) (F.n (idx a)).1| ≤ m / 2 := by
        calc ε * |inner ℝ (emb_r x.1) (F.n (idx a)).1|
            ≤ ε * B := mul_le_mul_of_nonneg_left hterm_le hε_pos.le
          _ = m / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
      have hge := neg_abs_le (inner ℝ (emb_r x.1) (F.n (idx a)).1)
      have hma := hm_le a
      nlinarith
    · rw [hs₀_inner_rem b hb, zero_add]
      exact mul_nonneg hε_pos.le (hx b hb)
  have hsub_bwd : ∀ x : SphereVec (d - r),
      (∀ b : Fin d, b ∉ Set.range idx → 0 ≤ inner ℝ (emb_r x.1) (F.n b).1) →
      x ∈ applyOrth w₀'.1 '' F_r.Δ := by
    intro x hx
    refine ⟨applyOrth w₀'.1.symm x, ?_, by apply Subtype.ext; simp [applyOrth]⟩
    rw [F_r.hΔ_iff]
    intro j
    let α' : EuclideanSpace ℝ (Fin (d - r)) := w₀'.1 (F_r.n j).1
    have hα'_wall : IsWallNormal W_r α' := by
      rcases F_r.hn_wall j with ⟨hne, r', hr'W, hrefl⟩
      refine ⟨fun h0 => hne (w₀'.1.injective (by simpa [α'] using h0)),
        w₀'.1 * r' * w₀'.1⁻¹, W_r.mul_mem (W_r.mul_mem w₀'.2 hr'W) (W_r.inv_mem w₀'.2), fun v => ?_⟩
      change w₀'.1 (r' (w₀'.1.symm v)) = _
      rw [hrefl (w₀'.1.symm v), map_sub, map_smul, w₀'.1.apply_symm_apply, w₀'.1.norm_map]
      have hin : inner ℝ (w₀'.1.symm v) (F_r.n j).1 = inner ℝ v α' := by
        simpa [α'] using (w₀'.1.inner_map_map (w₀'.1.symm v) (F_r.n j).1).symm
      rw [hin]
    have hα_wall : IsWallNormal W (emb_r α') := hlift_wall α' hα'_wall
    -- Check `0 ≤ inner ℝ F.v₀.1 (emb_r α')` using `x₀ := applyOrth w₀'.1 F_r.v₀ ∈ Δ_std_r`.
    let x₀ := applyOrth w₀'.1 F_r.v₀
    have hx₀_std : ∀ b : Fin d, b ∉ Set.range idx → 0 ≤ inner ℝ (emb_r x₀.1) (F.n b).1 :=
      hsub_fwd x₀ ⟨F_r.v₀, fun _ _ h => h, rfl⟩
    obtain ⟨ε₀, hε₀_pos, z₀, hz₀_Δ, c₀, hc₀_pos, hz₀_eq⟩ := hex_pert x₀ hx₀_std
    have hx₀_α'_pos : 0 < inner ℝ x₀.1 α' := by
      have h1 : inner ℝ x₀.1 α' = inner ℝ F_r.v₀.1 (F_r.n j).1 := by
        dsimp [x₀, α', applyOrth]; exact w₀'.1.inner_map_map _ _
      rw [h1]
      have hnn : 0 ≤ inner ℝ F_r.v₀.1 (F_r.n j).1 :=
        (F_r.hΔ_iff F_r.v₀).mp (fun _ _ h => h) j
      exact lt_of_le_of_ne hnn (Ne.symm (F_r.hv₀ (F_r.n j).1 (F_r.hn_wall j)))
    have hz₀_α_pos : 0 < inner ℝ z₀.1 (emb_r α') := by
      rw [hz₀_eq, inner_smul_left, RCLike.conj_to_real, inner_add_left, hs₀_orth_emb α', zero_add,
        inner_smul_left, RCLike.conj_to_real, emb_r.inner_map_map]
      exact mul_pos hc₀_pos (mul_pos hε₀_pos hx₀_α'_pos)
    have hv₀_α_nn : 0 ≤ inner ℝ F.v₀.1 (emb_r α') := by
      by_contra hlt
      push Not at hlt
      have hneg_wall : IsWallNormal W (-emb_r α') := by
        rcases hα_wall with ⟨hne, r, hrW, hrefl⟩
        refine ⟨neg_ne_zero.mpr hne, r, hrW, fun v => ?_⟩
        rw [hrefl v, inner_neg_right, norm_neg, mul_neg, neg_div, neg_smul, smul_neg, neg_neg]
      have h1 := hz₀_Δ (-emb_r α') hneg_wall (by rw [inner_neg_right]; linarith)
      rw [inner_neg_right] at h1
      linarith
    -- Now test at `x`: `z ∈ F.Δ` gives `0 ≤ inner z (emb_r α')`, hence `0 ≤ inner x α'`.
    obtain ⟨ε, hε_pos, z, hz_Δ, c, hc_pos, hz_eq⟩ := hex_pert x hx
    have hz_α_nn : 0 ≤ inner ℝ z.1 (emb_r α') := hz_Δ (emb_r α') hα_wall hv₀_α_nn
    rw [hz_eq, inner_smul_left, RCLike.conj_to_real, inner_add_left, hs₀_orth_emb α', zero_add,
      inner_smul_left, RCLike.conj_to_real, emb_r.inner_map_map] at hz_α_nn
    have hx_α'_nn : 0 ≤ inner ℝ x.1 α' := by nlinarith [mul_pos hc_pos hε_pos]
    have hin : inner ℝ (applyOrth w₀'.1.symm x).1 (F_r.n j).1 = inner ℝ x.1 α' := by
      simpa [applyOrth, α'] using (w₀'.1.inner_map_map (w₀'.1.symm x.1) (F_r.n j).1).symm
    rw [hin]; exact hx_α'_nn
  have hchamber_eq : ∀ x : SphereVec (d - r),
      x ∈ applyOrth w₀'.1 '' F_r.Δ ↔
        ∀ b : Fin d, b ∉ Set.range idx → 0 ≤ inner ℝ (emb_r x.1) (F.n b).1 :=
    fun x => ⟨hsub_fwd x, hsub_bwd x⟩
  -- Step 3: Match vertices `u'' k := applyOrth w₀'.1 (F_r.u k)` bijectively with `u_std b` (`b ∈ remFin`).
  let u'' : Fin (d - r) → SphereVec (d - r) := fun k => applyOrth w₀'.1 (F_r.u k)
  let n'' : Fin (d - r) → SphereVec (d - r) := fun k => applyOrth w₀'.1 (F_r.n k)
  -- Expansion of any `x : ℝ^{d-r}` in `u_std` and in `u''`.
  have hcard_rem : remFin.card = d - r := by
    have hdisj : Finset.univ.filter (fun b : Fin d => b ∈ Set.range idx) =
        Finset.univ.image idx := by
      ext b; simp
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun b => b ∈ Set.range idx)
    rw [hdisj, Finset.card_image_of_injective _ hidx, Finset.card_fin, Finset.card_fin] at hsum
    change remFin.card = d - r
    dsimp [remFin]; omega
  have hli_n_sub : LinearIndependent ℝ (fun b : remFin => n_sub b.1 (Finset.mem_filter.mp b.2).2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have h0 : ∑ a : remFin, c a • (F.n a.1).1 = 0 := by
      have := congrArg emb_r hc
      rw [map_sum, map_zero] at this
      simpa [map_smul, hemb_n] using this
    let c' : Fin d → ℝ := fun i => if h : i ∈ remFin then c ⟨i, h⟩ else 0
    have h0' : ∑ i : Fin d, c' i • (F.n i).1 = 0 := by
      rw [← h0]
      calc ∑ i : Fin d, c' i • (F.n i).1
          = ∑ i ∈ remFin, c' i • (F.n i).1 :=
            (Finset.sum_subset (Finset.subset_univ remFin) (fun i _ hi => by simp [c', hi])).symm
        _ = ∑ a : remFin, c' a.1 • (F.n a.1).1 := (Finset.sum_coe_sort remFin _).symm
        _ = ∑ a : remFin, c a • (F.n a.1).1 :=
            Finset.sum_congr rfl fun a _ => by simp [c', a.2]
    have hci := Fintype.linearIndependent_iff.mp F.hn_li c' h0' b.1
    simpa [c', b.2] using hci
  have hspan_n_sub : Submodule.span ℝ
      (Set.range fun b : remFin => n_sub b.1 (Finset.mem_filter.mp b.2).2) = ⊤ := by
    have : Nonempty remFin := by
      rw [← Fintype.card_pos_iff, Fintype.card_coe, hcard_rem]; omega
    have hcard : Fintype.card remFin = Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - r))) := by
      rw [Fintype.card_coe, hcard_rem]; simp
    have hb := (basisOfLinearIndependentOfCardEqFinrank hli_n_sub hcard).span_eq
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at hb
  have hexpand_std : ∀ x : EuclideanSpace ℝ (Fin (d - r)),
      x = ∑ b : remFin,
        (inner ℝ x (n_sub b.1 (Finset.mem_filter.mp b.2).2) /
          inner ℝ (u_std b.1 (Finset.mem_filter.mp b.2).2).1 (n_sub b.1 (Finset.mem_filter.mp b.2).2)) •
        (u_std b.1 (Finset.mem_filter.mp b.2).2).1 := by
    intro x
    refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
    have horth : ∀ k : remFin,
        inner ℝ (x - ∑ b : remFin,
          (inner ℝ x (n_sub b.1 (Finset.mem_filter.mp b.2).2) /
            inner ℝ (u_std b.1 (Finset.mem_filter.mp b.2).2).1 (n_sub b.1 (Finset.mem_filter.mp b.2).2)) •
          (u_std b.1 (Finset.mem_filter.mp b.2).2).1)
          (n_sub k.1 (Finset.mem_filter.mp k.2).2) = 0 := by
      intro k
      rw [inner_sub_left, sum_inner]
      have hterm : ∀ b : remFin,
          inner ℝ ((inner ℝ x (n_sub b.1 (Finset.mem_filter.mp b.2).2) /
            inner ℝ (u_std b.1 (Finset.mem_filter.mp b.2).2).1 (n_sub b.1 (Finset.mem_filter.mp b.2).2)) •
            (u_std b.1 (Finset.mem_filter.mp b.2).2).1) (n_sub k.1 (Finset.mem_filter.mp k.2).2) =
            if b = k then inner ℝ x (n_sub k.1 (Finset.mem_filter.mp k.2).2) else 0 := by
        intro b
        rw [inner_smul_left, RCLike.conj_to_real]
        by_cases hbk : b = k
        · subst hbk
          simp [div_mul_cancel₀ _ (hu_std_inner_pos b.1 (Finset.mem_filter.mp b.2).2).ne']
        · simp [hbk, hu_std_inner_zero b.1 _ k.1 _ (fun h => hbk (Subtype.ext h))]
      simp_rw [hterm]; simp
    have hy : ∀ y : EuclideanSpace ℝ (Fin (d - r)),
        inner ℝ (x - ∑ b : remFin,
          (inner ℝ x (n_sub b.1 (Finset.mem_filter.mp b.2).2) /
            inner ℝ (u_std b.1 (Finset.mem_filter.mp b.2).2).1 (n_sub b.1 (Finset.mem_filter.mp b.2).2)) •
          (u_std b.1 (Finset.mem_filter.mp b.2).2).1) y = 0 := by
      intro y
      have hmem : y ∈ Submodule.span ℝ
          (Set.range fun b : remFin => n_sub b.1 (Finset.mem_filter.mp b.2).2) := by
        rw [hspan_n_sub]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨k, rfl⟩; exact horth k
      · simp
      · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
    exact hy _
  have hexpand_u'' : ∀ x : EuclideanSpace ℝ (Fin (d - r)),
      x = ∑ j : Fin (d - r),
        (inner ℝ x (n'' j).1 / inner ℝ (u'' j).1 (n'' j).1) • (u'' j).1 := by
    intro x
    have h1 := F_r.dual_basis_expand (w₀'.1.symm x)
    have h2 := congrArg w₀'.1 h1
    rw [w₀'.1.apply_symm_apply, map_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul]
    congr 1
    have hin1 : inner ℝ (w₀'.1.symm x) (F_r.n j).1 = inner ℝ x (n'' j).1 := by
      simpa [n'', applyOrth] using (w₀'.1.inner_map_map (w₀'.1.symm x) (F_r.n j).1).symm
    have hin2 : inner ℝ (F_r.u j).1 (F_r.n j).1 = inner ℝ (u'' j).1 (n'' j).1 :=
      (w₀'.1.inner_map_map (F_r.u j).1 (F_r.n j).1).symm
    rw [hin1, hin2]
  have hu''_li : LinearIndependent ℝ (fun j : Fin (d - r) => (u'' j).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : inner ℝ (∑ i : Fin (d - r), c i • (u'' i).1) (n'' j).1 = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at h0
    have hterm : ∀ i : Fin (d - r), inner ℝ (c i • (u'' i).1) (n'' j).1 =
        if i = j then c j * inner ℝ (F_r.u j).1 (F_r.n j).1 else 0 := by
      intro i
      rw [inner_smul_left, RCLike.conj_to_real]
      have hin : inner ℝ (u'' i).1 (n'' j).1 = inner ℝ (F_r.u i).1 (F_r.n j).1 :=
        w₀'.1.inner_map_map _ _
      rw [hin]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, F_r.hu_orth i j hij]
    simp_rw [hterm] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right (F_r.hu_pos j).ne'
  -- Nonnegative transition matrices `C` (`u''` in `u_std`) and `D` (`u_std` in `u''`).
  have hmatch_fwd : ∀ k : Fin (d - r), ∃ b : remFin, u'' k = u_std b.1 (Finset.mem_filter.mp b.2).2 := by
    intro k
    let C : remFin → ℝ := fun b =>
      inner ℝ (u'' k).1 (n_sub b.1 (Finset.mem_filter.mp b.2).2) /
      inner ℝ (u_std b.1 (Finset.mem_filter.mp b.2).2).1 (n_sub b.1 (Finset.mem_filter.mp b.2).2)
    let D : remFin → Fin (d - r) → ℝ := fun b j =>
      inner ℝ (u_std b.1 (Finset.mem_filter.mp b.2).2).1 (n'' j).1 /
      inner ℝ (u'' j).1 (n'' j).1
    have hC_nn : ∀ b : remFin, 0 ≤ C b := fun b => by
      dsimp [C]
      refine div_nonneg ?_ (hu_std_inner_pos b.1 (Finset.mem_filter.mp b.2).2).le
      rw [← emb_r.inner_map_map, hemb_n b.1 (Finset.mem_filter.mp b.2).2]
      exact hsub_fwd (u'' k) ⟨F_r.u k, F_r.u_mem_Δ k, rfl⟩ b.1 (Finset.mem_filter.mp b.2).2
    have hD_nn : ∀ (b : remFin) (j : Fin (d - r)), 0 ≤ D b j := fun b j => by
      dsimp [D]
      have hpos_den : 0 < inner ℝ (u'' j).1 (n'' j).1 := by
        simpa [u'', n'', applyOrth, w₀'.1.inner_map_map] using F_r.hu_pos j
      refine div_nonneg ?_ hpos_den.le
      have hu_std_in : u_std b.1 (Finset.mem_filter.mp b.2).2 ∈ applyOrth w₀'.1 '' F_r.Δ := by
        refine hsub_bwd _ fun c hc => ?_
        rw [← hemb_n c hc, emb_r.inner_map_map]
        by_cases hbc : b.1 = c
        · subst hbc; exact (hu_std_inner_pos b.1 (Finset.mem_filter.mp b.2).2).le
        · rw [hu_std_inner_zero b.1 (Finset.mem_filter.mp b.2).2 c hc hbc]
      rcases hu_std_in with ⟨y, hy_Δ, hy_eq⟩
      have hin : inner ℝ (u_std b.1 (Finset.mem_filter.mp b.2).2).1 (n'' j).1 =
          inner ℝ y.1 (F_r.n j).1 := by
        rw [← hy_eq]; exact w₀'.1.inner_map_map y.1 (F_r.n j).1
      rw [hin]
      exact (F_r.hΔ_iff y).mp hy_Δ j
    have hCD_eq : ∑ j : Fin (d - r), (∑ b : remFin, C b * D b j) • (u'' j).1 = (u'' k).1 := by
      have h1 := hexpand_std (u'' k).1
      conv_rhs => rw [h1]
      have h2 : ∀ b : remFin, C b • (u_std b.1 (Finset.mem_filter.mp b.2).2).1 =
          ∑ j : Fin (d - r), (C b * D b j) • (u'' j).1 := fun b => by
        conv_lhs => rw [hexpand_u'' (u_std b.1 (Finset.mem_filter.mp b.2).2).1]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
      simp_rw [show ∀ b : remFin,
        (inner ℝ (u'' k).1 (n_sub b.1 (Finset.mem_filter.mp b.2).2) /
          inner ℝ (u_std b.1 (Finset.mem_filter.mp b.2).2).1 (n_sub b.1 (Finset.mem_filter.mp b.2).2)) •
        (u_std b.1 (Finset.mem_filter.mp b.2).2).1 = C b • (u_std b.1 (Finset.mem_filter.mp b.2).2).1
        from fun _ => rfl, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_smul
    have hcoeff : ∀ j : Fin (d - r), (∑ b : remFin, C b * D b j) = if j = k then 1 else 0 := by
      have hdiff : ∑ j : Fin (d - r),
          ((∑ b : remFin, C b * D b j) - if j = k then 1 else 0) • (u'' j).1 = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, hCD_eq]
        have hsingle : ∑ j : Fin (d - r), (if j = k then (1 : ℝ) else 0) • (u'' j).1 = (u'' k).1 := by
          simp
        rw [hsingle, sub_self]
      intro j
      have h0 := Fintype.linearIndependent_iff.mp hu''_li _ hdiff j
      exact sub_eq_zero.mp h0
    have hsum_one : ∑ b : remFin, C b * D b k = 1 := by simpa using hcoeff k
    have hex_b : ∃ b : remFin, 0 < C b * D b k := by
      by_contra hall
      push Not at hall
      have hle : ∑ b : remFin, C b * D b k ≤ 0 :=
        Finset.sum_nonpos fun b _ => hall b
      linarith
    obtain ⟨b, hb_pos⟩ := hex_b
    have hCb_pos : 0 < C b := by
      have hnn := hD_nn b k
      nlinarith [hC_nn b]
    have hDbk_pos : 0 < D b k := by
      have hnn := hC_nn b
      nlinarith [hD_nn b k]
    have hDbj_zero : ∀ j : Fin (d - r), j ≠ k → D b j = 0 := by
      intro j hjk
      have hsum0 : ∑ c : remFin, C c * D c j = 0 := by simpa [hjk] using hcoeff j
      have hterm0 : C b * D b j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (hC_nn c) (hD_nn c j))).mp
          hsum0 b (Finset.mem_univ b)
      exact (mul_eq_zero.mp hterm0).resolve_left hCb_pos.ne'
    have hu_std_eq : (u_std b.1 (Finset.mem_filter.mp b.2).2).1 = D b k • (u'' k).1 := by
      rw [hexpand_u'' (u_std b.1 (Finset.mem_filter.mp b.2).2).1]
      refine Finset.sum_eq_single k (fun j _ hjk => ?_) (fun hk => absurd (Finset.mem_univ k) hk)
      have hD0 := hDbj_zero j hjk
      dsimp [D] at hD0
      rw [hD0, zero_smul]
    have hDbk_one : D b k = 1 := by
      have h1 := (u_std b.1 (Finset.mem_filter.mp b.2).2).2
      rw [hu_std_eq, norm_smul, Real.norm_of_nonneg hDbk_pos.le, (u'' k).2, mul_one] at h1
      exact h1
    refine ⟨b, Subtype.ext ?_⟩
    rw [hu_std_eq, hDbk_one, one_smul]
  -- Extract injective map `f : Fin (d - r) → remFin` with `u'' k = u_std (f k)`; since both have
  -- cardinality `d - r`, `f` is surjective as well!
  let f : Fin (d - r) → remFin := fun k => Classical.choose (hmatch_fwd k)
  have hf_spec : ∀ k : Fin (d - r), u'' k = u_std (f k).1 (Finset.mem_filter.mp (f k).2).2 :=
    fun k => Classical.choose_spec (hmatch_fwd k)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hfk
    have heq : (u'' k₁).1 = (u'' k₂).1 := by
      have h1 := congrArg Subtype.val (hf_spec k₁)
      have h2 := congrArg Subtype.val (hf_spec k₂)
      rw [h1, h2]
      simp [hfk]
    by_contra hne
    have h0 := F_r.hu_orth k₁ k₂ hne
    have hpos := F_r.hu_pos k₂
    have hin1 : inner ℝ (u'' k₁).1 (n'' k₂).1 = 0 := by
      simpa [u'', n'', applyOrth, w₀'.1.inner_map_map] using h0
    have hin2 : 0 < inner ℝ (u'' k₂).1 (n'' k₂).1 := by
      simpa [u'', n'', applyOrth, w₀'.1.inner_map_map] using hpos
    rw [heq] at hin1; linarith
  have hf_surj : Function.Surjective f := by
    have hcard_eq : Fintype.card (Fin (d - r)) = Fintype.card remFin := by
      rw [Fintype.card_fin, Fintype.card_coe, hcard_rem]
    exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hf_inj
  refine ⟨w₀', hchamber_eq, ?_, ?_⟩
  · intro k
    refine ⟨(f k).1, (Finset.mem_filter.mp (f k).2).2, ?_⟩
    have h1 := congrArg (fun v : SphereVec (d - r) => emb_r v.1) (hf_spec k)
    simpa [u'', applyOrth, hemb_u_std] using h1
  · intro b_new hb_new
    have hb_mem : b_new ∈ remFin := Finset.mem_filter.mpr ⟨Finset.mem_univ b_new, hb_new⟩
    obtain ⟨k, hk⟩ := hf_surj ⟨b_new, hb_mem⟩
    refine ⟨k, ?_⟩
    have h1 := congrArg (fun v : SphereVec (d - r) => emb_r v.1) (hf_spec k)
    have h2 : emb_r (w₀'.1 (F_r.u k).1) = (gsVec F.u (Fin.snoc idx (f k).1) (Fin.last r)).1 := by
      simpa [u'', applyOrth, hemb_u_std] using h1
    rwa [show (f k).1 = b_new from congrArg Subtype.val hk] at h2

/-- Helper: positive-weight linear combination of `gsVec u idx` lying strictly inside the open
face `{x | ∀ a < r, inner x (n (idx a)) > 0 ∧ ∀ b ∉ range idx, inner x (n b) = 0}`. -/
lemma exists_pos_gsVec_weights {d r : ℕ} {n u : Fin d → SphereVec d}
    (hu_orth : ∀ a b : Fin d, a ≠ b → inner ℝ (u a).1 (n b).1 = 0)
    (hu_pos : ∀ a : Fin d, 0 < inner ℝ (u a).1 (n a).1)
    {idx : Fin r → Fin d} (hidx : Function.Injective idx) :
    ∃ lam : Fin r → ℝ, (∀ a : Fin r, 0 < lam a) ∧
      let S := ∑ a : Fin r, lam a • (gsVec u idx a).1
      (∀ a : Fin r, 0 < inner ℝ S (n (idx a)).1) ∧
      (∀ b : Fin d, b ∉ Set.range idx → inner ℝ S (n b).1 = 0) := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun b _ => by simp⟩
  | succ k ih =>
    let idx' : Fin k → Fin d := fun a => idx (Fin.castSucc a)
    have hidx' : Function.Injective idx' := fun a b hab =>
      Fin.castSucc_injective k (hidx hab)
    obtain ⟨lam', hlam'_pos, hS'_pos, hS'_zero⟩ := ih hidx'
    let S' := ∑ a : Fin k, lam' a • (gsVec u idx' a).1
    have hgs_eq : ∀ a : Fin k, gsVec u idx' a = gsVec u idx (Fin.castSucc a) := fun a => by
      dsimp [idx']; exact gsVec_prefix (Nat.le_succ k) u idx a
    have hspec := gsVec_spec hu_orth hu_pos hidx
    -- Choose `ε > 0` small enough that `inner S' (n (idx a)) + ε * inner (gsVec (last k)) (n (idx a)) > 0` for all `a < k`.
    let B : ℝ := 1 + ∑ a : Fin k, |inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc a))).1|
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ a : Fin k, |inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc a))).1| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hex_m : ∃ m : ℝ, 0 < m ∧ ∀ a : Fin k, m ≤ inner ℝ S' (n (idx' a)).1 := by
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨1, one_pos, fun a => Fin.elim0 a⟩
      · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
        obtain ⟨a₀, _, ha₀⟩ := Finset.univ.exists_min_image
          (fun a : Fin k => inner ℝ S' (n (idx' a)).1) Finset.univ_nonempty
        exact ⟨inner ℝ S' (n (idx' a₀)).1, hS'_pos a₀, fun a => ha₀ a (Finset.mem_univ a)⟩
    obtain ⟨m, hm_pos, hm_le⟩ := hex_m
    let ε : ℝ := m / (2 * B)
    have hε_pos : 0 < ε := div_pos hm_pos (by linarith)
    let lam : Fin (k + 1) → ℝ := Fin.snoc lam' ε
    have hlam_pos : ∀ a : Fin (k + 1), 0 < lam a := by
      intro a
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · simpa [lam, Fin.snoc_last] using hε_pos
      · simpa [lam, Fin.snoc_castSucc] using hlam'_pos a'
    have hS_eq : ∑ a : Fin (k + 1), lam a • (gsVec u idx a).1 =
        S' + ε • (gsVec u idx (Fin.last k)).1 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · dsimp [S']
        refine Finset.sum_congr rfl fun a _ => by simp [lam, Fin.snoc_castSucc, hgs_eq a]
      · simp [lam, Fin.snoc_last]
    refine ⟨lam, hlam_pos, ?_, ?_⟩
    · intro a
      rw [hS_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · have hnot : idx (Fin.last k) ∉ Set.range idx' := by
          rintro ⟨j, hj⟩
          exact Fin.castSucc_ne_last j (hidx hj)
        rw [hS'_zero _ hnot, zero_add]
        exact mul_pos hε_pos (hspec.2.1 (Fin.last k))
      · have hterm_le : |inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc a'))).1| ≤ B := by
          have h1 : |inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc a'))).1| ≤
              ∑ j : Fin k, |inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc j))).1| :=
            Finset.single_le_sum (f := fun j =>
              |inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc j))).1|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ a')
          linarith
        have hmul_le : ε * |inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc a'))).1| ≤ m / 2 := by
          calc ε * |inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc a'))).1|
              ≤ ε * B := mul_le_mul_of_nonneg_left hterm_le hε_pos.le
            _ = m / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
        have hge := neg_abs_le (inner ℝ (gsVec u idx (Fin.last k)).1 (n (idx (Fin.castSucc a'))).1)
        have hma : m ≤ inner ℝ S' (n (idx (Fin.castSucc a'))).1 := hm_le a'
        nlinarith
    · intro b hb
      rw [hS_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have hb' : b ∉ Set.range idx' := fun ⟨j, hj⟩ => hb ⟨Fin.castSucc j, hj⟩
      rw [hS'_zero b hb', zero_add, hspec.2.2.1 (Fin.last k) b (fun j _ hj => hb ⟨j, hj⟩), mul_zero]

/-- Helper: norm of an orthonormal linear combination `∑ a, x a • gs a` equals `‖x‖`. -/
lemma norm_sum_orthonormal {d r : ℕ} {v : Fin r → SphereVec d}
    (hv : ∀ j k : Fin r, inner ℝ (v j).1 (v k).1 = if j = k then 1 else 0)
    (x : EuclideanSpace ℝ (Fin r)) :
    ‖∑ a : Fin r, x a • (v a).1‖ = ‖x‖ := by
  have hsq : ‖∑ a : Fin r, x a • (v a).1‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hterm : ∀ a : Fin r,
        inner ℝ (x a • (v a).1) (∑ b : Fin r, x b • (v b).1) = (x a) ^ 2 := by
      intro a
      rw [inner_sum]
      have hinner : ∀ b : Fin r,
          inner ℝ (x a • (v a).1) (x b • (v b).1) = if b = a then (x a) ^ 2 else 0 := by
        intro b
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv a b]
        by_cases hba : b = a
        · subst hba; simp [sq]
        · simp [hba, Ne.symm hba]
      simp_rw [hinner]; simp
    simp_rw [hterm]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => by simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (∑ a : Fin r, x a • (v a).1), norm_nonneg x]

/-- Helper: inner product of two orthonormal linear combinations equals the Euclidean inner product. -/
lemma inner_sum_orthonormal {d r : ℕ} {v : Fin r → SphereVec d}
    (hv : ∀ j k : Fin r, inner ℝ (v j).1 (v k).1 = if j = k then 1 else 0)
    (x y : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (∑ a : Fin r, x a • (v a).1) (∑ b : Fin r, y b • (v b).1) = inner ℝ x y := by
  rw [sum_inner]
  have hterm : ∀ a : Fin r,
      inner ℝ (x a • (v a).1) (∑ b : Fin r, y b • (v b).1) = x a * y a := by
    intro a
    rw [inner_sum]
    have hinner : ∀ b : Fin r,
        inner ℝ (x a • (v a).1) (y b • (v b).1) = if b = a then x a * y a else 0 := by
      intro b
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv a b]
      by_cases hba : b = a
      · subst hba; simp
      · simp [hba, Ne.symm hba]
    simp_rw [hinner]; simp
  simp_rw [hterm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]

/-- Base case (`m = 0`) of `iterated_equator_building`. -/
lemma iterated_equator_base
    {Y : Type} [MetricSpace Y] [ProperSpace Y] (o : Y)
    {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → GeodesicRay o)}
    (F : FullWeylData titsAngle W A)
    (idx : Fin 0 → Fin d) (η η' : Fin 0 → GeodesicRay o)
    (e_0 : (Submodule.span ℝ (Set.range fun a : Fin 0 => (gsVec F.u idx a).1))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d - 0))) :
    let emb_0 := equatorEmb (Set.range fun a : Fin 0 => (gsVec F.u idx a).1) e_0
    let Z_0 := Subtype (IteratedLink titsAngle η η')
    let W_0 := iteratedEquatorGroup W (gsVec F.u idx) emb_0
    let A_0 := iteratedEquatorAtlas titsAngle η η' (gsVec F.u idx) emb_0 A
    IsKleinerLeebThickAtlas (fun p q : Z_0 => titsAngle p.1 q.1) W_0 A_0 ∧
    (∀ (F_0 : FullWeylData (fun p q : Z_0 => titsAngle p.1 q.1) W_0 A_0)
       (φ : GeodesicRay o ≃ GeodesicRay o),
       (∀ x y, titsAngle (φ x) (φ y) = titsAngle x y) →
       (∀ x, F.θ (φ x) = F.θ x) →
       (∀ a : Fin 0, φ (η a) = η a ∧ φ (η' a) = η' a) →
       ∃ φ_0 : Z_0 ≃ Z_0,
         (∀ p, (φ_0 p).1 = φ p.1) ∧
         (∀ p q, titsAngle (φ_0 p).1 (φ_0 q).1 = titsAngle p.1 q.1) ∧
         (∀ p, F_0.θ (φ_0 p) = F_0.θ p)) := by
  classical
  intro emb_0 Z_0 W_0 A_0
  have htop : (Submodule.span ℝ (Set.range fun a : Fin 0 => (gsVec F.u idx a).1))ᗮ = ⊤ := by
    simp [Set.range_eq_empty]
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := emb_0
      invFun := fun y => e_0 ⟨y, by rw [htop]; trivial⟩
      left_inv := fun x => by
        apply e_0.symm.injective
        apply Subtype.ext
        change (e_0.symm (e_0 ⟨emb_0 x, by rw [htop]; trivial⟩)).1 = (e_0.symm x).1
        rw [e_0.symm_apply_apply]
        rfl
      right_inv := fun y => equatorEmb_e_apply e_0 ⟨y, by rw [htop]; trivial⟩
      map_add' := emb_0.map_add
      map_smul' := emb_0.map_smul
      norm_map' := emb_0.norm_map }
  have hU_apply : ∀ x, U x = emb_0 x := fun _ => rfl
  let equivZ0 : GeodesicRay o ≃ Z_0 :=
    { toFun := fun q => ⟨q, fun a => Fin.elim0 a⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA_conj := isKleinerLeebThickAtlas_conjOrth F.hA U
  have hA_tr := isKleinerLeebThickAtlas_transport
    (dZ₂ := fun p q : Z_0 => titsAngle p.1 q.1) hA_conj equivZ0 (fun _ _ => rfl)
  have hW_eq : W_0 =
      { carrier := {w' | ∃ w ∈ W, ∀ x, U (w' x) = w (U x)}
        one_mem' := ⟨1, W.one_mem, fun _ => rfl⟩
        mul_mem' := by
          rintro a b ⟨wa, hwa, ha⟩ ⟨wb, hwb, hb⟩
          exact ⟨wa * wb, W.mul_mem hwa hwb, fun x => by
            change U (a (b x)) = wa (wb (U x)); rw [ha, hb]⟩
        inv_mem' := by
          rintro a ⟨wa, hwa, ha⟩
          refine ⟨wa⁻¹, W.inv_mem hwa, fun x => ?_⟩
          apply wa.injective
          change wa (U (a.symm x)) = wa (wa.symm (U x))
          rw [← ha (a.symm x), a.apply_symm_apply, wa.apply_symm_apply] } := by
    ext w'
    change (∃ w ∈ W, (∀ a : Fin 0, _) ∧ ∀ x, emb_0 (w' x) = w (emb_0 x)) ↔
      (∃ w ∈ W, ∀ x, U (w' x) = w (U x))
    simp [hU_apply]
  have hA_eq : A_0 = (fun ι => equivZ0 ∘ ι) '' ((fun ι => fun x => ι (applyOrth U x)) '' A) := by
    ext ι'
    constructor
    · rintro ⟨ι, hι, _, hι'_eq⟩
      refine ⟨fun x => ι (applyOrth U x), ⟨ι, hι, rfl⟩, funext fun x => Subtype.ext ?_⟩
      exact (hι'_eq x).symm
    · rintro ⟨_, ⟨ι, hι, rfl⟩, rfl⟩
      exact ⟨ι, hι, fun a => Fin.elim0 a, fun x => rfl⟩
  have hA0 : IsKleinerLeebThickAtlas (fun p q : Z_0 => titsAngle p.1 q.1) W_0 A_0 := by
    rw [hW_eq, hA_eq]; exact hA_tr
  refine ⟨hA0, ?_⟩
  intro F_0 φ hφ_iso hφ_θ _
  let φ_0 : Z_0 ≃ Z_0 := (equivZ0.symm.trans φ).trans equivZ0
  have hφ0_iso : ∀ p q : Z_0, titsAngle (φ_0 p).1 (φ_0 q).1 = titsAngle p.1 q.1 :=
    fun p q => hφ_iso p.1 q.1
  obtain ⟨hCh0, φ_Δ0, _, hφ0_θ, _⟩ := F_0.hrigid φ_0 hφ0_iso
  refine ⟨φ_0, fun _ => rfl, hφ0_iso, fun p => ?_⟩
  rw [hφ0_θ p]
  suffices hfix : ∀ y : F_0.Δ, φ_Δ0 y = y by exact hfix (F_0.θ p)
  intro y
  obtain ⟨ι', hι'⟩ := F_0.hA.2.2.1
  rcases hι' with ⟨ι, hι, _, hι'_eq⟩
  let C0 : F_0.Ch := ⟨ι' '' F_0.Δ, ι', ⟨ι, hι, fun a => Fin.elim0 a, hι'_eq⟩, rfl⟩
  obtain ⟨ι₂', ⟨ι₂, hι₂, _, hι₂'_eq⟩, hC₂_eq⟩ := hCh0 C0
  have hφ0_y : φ_0 (ι' y.1) = ι₂' (φ_Δ0 y).1 := by
    have hmem : φ_0 (ι' y.1) ∈ ι₂' '' F_0.Δ := by
      rw [← hC₂_eq]; exact ⟨ι' y.1, ⟨y.1, y.2, rfl⟩, rfl⟩
    rcases hmem with ⟨z, hz, hz_eq⟩
    have hθz : (⟨z, hz⟩ : F_0.Δ) = φ_Δ0 y := by
      rw [← F_0.hθ_chart ι₂' ⟨ι₂, hι₂, fun a => Fin.elim0 a, hι₂'_eq⟩ ⟨z, hz⟩, hz_eq,
        hφ0_θ, F_0.hθ_chart ι' ⟨ι, hι, fun a => Fin.elim0 a, hι'_eq⟩ y]
    rw [← hz_eq, congrArg (fun z : F_0.Δ => ι₂' z.1) hθz]
  have hpt : φ (ι (embSphere emb_0 y.1)) = ι₂ (embSphere emb_0 (φ_Δ0 y).1) := by
    have h1 : φ (ι' y.1).1 = (ι₂' (φ_Δ0 y).1).1 := congrArg Subtype.val hφ0_y
    rwa [hι'_eq y.1, hι₂'_eq (φ_Δ0 y).1] at h1
  obtain ⟨w₁, hw₁, h1⟩ := F.hθ_orb ι hι (embSphere emb_0 y.1)
  obtain ⟨w₂, hw₂, h2⟩ := F.hθ_orb ι₂ hι₂ (embSphere emb_0 (φ_Δ0 y).1)
  have hθ_eq : F.θ (ι (embSphere emb_0 y.1)) = F.θ (ι₂ (embSphere emb_0 (φ_Δ0 y).1)) := by
    rw [← hpt, hφ_θ]
  rw [hθ_eq] at h1
  have h12 : applyOrth w₁ (embSphere emb_0 y.1) = applyOrth w₂ (embSphere emb_0 (φ_Δ0 y).1) :=
    h1.symm.trans h2
  let w : W := ⟨w₂⁻¹, W.inv_mem hw₂⟩ * ⟨w₁, hw₁⟩
  let w' : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := U⁻¹ * w.1 * U
  have hw'_mem : w' ∈ W_0 := ⟨w.1, w.2, fun a => Fin.elim0 a, fun x => by
    change U (U.symm (w.1 (U x))) = w.1 (U x); exact U.apply_symm_apply _⟩
  have hw'_y : applyOrth w' y.1 = (φ_Δ0 y).1 := by
    apply Subtype.ext
    apply U.injective
    change U (U.symm (w.1 (U y.1.1))) = U (φ_Δ0 y).1.1
    rw [U.apply_symm_apply]
    have h12v : w₁ (embSphere emb_0 y.1).1 = w₂ (embSphere emb_0 (φ_Δ0 y).1).1 :=
      congrArg Subtype.val h12
    change w₂.symm (w₁ (embSphere emb_0 y.1).1) = (embSphere emb_0 (φ_Δ0 y).1).1
    rw [h12v, w₂.symm_apply_apply]
  exact (F_0.eq_of_mem_Δ_of_orbit (w := ⟨w', hw'_mem⟩) hw'_y).symm

/-- Step A of the inductive equator step (`lem:gram_schmidt_type`): given the stage-`k` thick
building `F_k`, the next pair `(η (last k), η' (last k))` is a pair of opposite vertices of `Z_k`
aligned with `gsVec F.u idx (Fin.last k)`. -/
lemma iterated_equator_step_align (heq : SphericalBuildingEquatorInputs)
    {Y : Type} [MetricSpace Y] [ProperSpace Y] (o : Y) (hcat : IsCAT0 Y)
    {d k : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → GeodesicRay o)}
    (F : FullWeylData titsAngle W A) (hkd : k + 1 < d)
    (idx : Fin (k + 1) → Fin d) (hidx : Function.Injective idx)
    (η η' : Fin (k + 1) → GeodesicRay o)
    (σ : SphereVec (k + 1) → GeodesicRay o)
    (hσ_iso : ∀ x y : SphereVec (k + 1), titsAngle (σ x) (σ y) = sphereDist x y)
    (hσ_pos : ∀ a : Fin (k + 1), σ ⟨EuclideanSpace.single a 1, by simp⟩ = η a)
    (hσ_neg : ∀ a : Fin (k + 1), σ ⟨-EuclideanSpace.single a 1, by simp⟩ = η' a)
    (hσ_type : ∀ x : SphereVec (k + 1), (∀ a : Fin (k + 1), 0 ≤ x.1 a) →
      ∃ w ∈ W, (F.θ (σ x)).1 = applyOrth w
        ⟨∑ a : Fin (k + 1), x.1 a • (gsVec F.u idx a).1, by
          rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos hidx).1, x.2]⟩)
    (e_k : (Submodule.span ℝ (Set.range fun a : Fin k => (gsVec F.u (fun j => idx (Fin.castSucc j)) a).1))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d - k)))
    (F_k : FullWeylData (fun p q : Subtype (IteratedLink titsAngle (fun a : Fin k => η (Fin.castSucc a))
        (fun a : Fin k => η' (Fin.castSucc a))) => titsAngle p.1 q.1)
      (iteratedEquatorGroup W (gsVec F.u (fun a : Fin k => idx (Fin.castSucc a))) (equatorEmb _ e_k))
      (iteratedEquatorAtlas titsAngle (fun a : Fin k => η (Fin.castSucc a))
        (fun a : Fin k => η' (Fin.castSucc a)) (gsVec F.u (fun a : Fin k => idx (Fin.castSucc a)))
        (equatorEmb _ e_k) A)) :
    let idx_k : Fin k → Fin d := fun a => idx (Fin.castSucc a)
    let η_k : Fin k → GeodesicRay o := fun a => η (Fin.castSucc a)
    let η'_k : Fin k → GeodesicRay o := fun a => η' (Fin.castSucc a)
    let emb_k := equatorEmb (Set.range fun a : Fin k => (gsVec F.u idx_k a).1) e_k
    let Z_k := Subtype (IteratedLink titsAngle η_k η'_k)
    let W_k := iteratedEquatorGroup W (gsVec F.u idx_k) emb_k
    let A_k := iteratedEquatorAtlas titsAngle η_k η'_k (gsVec F.u idx_k) emb_k A
    ∃ (hη_last_mem : η (Fin.last k) ∈ IteratedLink titsAngle η_k η'_k)
      (hη'_last_mem : η' (Fin.last k) ∈ IteratedLink titsAngle η_k η'_k),
      titsAngle (η (Fin.last k)) (η' (Fin.last k)) = Real.pi ∧
      ∃ (w₀' : W_k) (b_k : Fin (d - k)) (ι_0' : SphereVec (d - k) → Z_k),
        ι_0' ∈ A_k ∧
        emb_k (w₀'.1 (F_k.u b_k).1) = (gsVec F.u idx (Fin.last k)).1 ∧
        ι_0' (F_k.u b_k) = ⟨η (Fin.last k), hη_last_mem⟩ ∧
        ι_0' ⟨-(F_k.u b_k).1, by simp [(F_k.u b_k).2]⟩ = ⟨η' (Fin.last k), hη'_last_mem⟩ := by
  classical
  intro idx_k η_k η'_k emb_k Z_k W_k A_k
  have hkd' : k < d := Nat.lt_of_succ_lt hkd
  have hidx_k : Function.Injective idx_k := fun a b hab => Fin.castSucc_injective k (hidx hab)
  have hgs_pref : ∀ a : Fin k, gsVec F.u idx_k a = gsVec F.u idx (Fin.castSucc a) := fun a =>
    gsVec_prefix (Nat.le_succ k) F.u idx a
  let η_last := η (Fin.last k)
  let η'_last := η' (Fin.last k)
  have hη_last_mem : η_last ∈ IteratedLink titsAngle η_k η'_k := by
    intro a
    have h1 : titsAngle (η_k a) η_last = Real.pi / 2 := by
      dsimp [η_k, η_last]
      rw [← hσ_pos (Fin.castSucc a), ← hσ_pos (Fin.last k), hσ_iso, sphereDist]
      simp [EuclideanSpace.inner_single_right, Fin.castSucc_ne_last]
    have h2 : titsAngle (η'_k a) η_last = Real.pi / 2 := by
      dsimp [η'_k, η_last]
      rw [← hσ_neg (Fin.castSucc a), ← hσ_pos (Fin.last k), hσ_iso, sphereDist]
      simp [EuclideanSpace.inner_single_right, Fin.castSucc_ne_last]
    exact ⟨h1, h2⟩
  have hη'_last_mem : η'_last ∈ IteratedLink titsAngle η_k η'_k := by
    intro a
    have h1 : titsAngle (η_k a) η'_last = Real.pi / 2 := by
      dsimp [η_k, η'_last]
      rw [← hσ_pos (Fin.castSucc a), ← hσ_neg (Fin.last k), hσ_iso, sphereDist]
      simp [EuclideanSpace.inner_single_right, Fin.castSucc_ne_last]
    have h2 : titsAngle (η'_k a) η'_last = Real.pi / 2 := by
      dsimp [η'_k, η'_last]
      rw [← hσ_neg (Fin.castSucc a), ← hσ_neg (Fin.last k), hσ_iso, sphereDist]
      simp [EuclideanSpace.inner_single_right, Fin.castSucc_ne_last]
    exact ⟨h1, h2⟩
  have hη_pi : titsAngle η_last η'_last = Real.pi := by
    dsimp [η_last, η'_last]
    rw [← hσ_pos (Fin.last k), ← hσ_neg (Fin.last k), hσ_iso]
    exact (sphereDist_eq_pi_iff _ _).mpr rfl
  obtain ⟨ι_raw', hι_raw', ⟨x_pos, hx_pos⟩, ⟨x_neg, hx_neg⟩⟩ :=
    F_k.hA.2.2.2.2.2.2.1 ⟨η_last, hη_last_mem⟩ ⟨η'_last, hη'_last_mem⟩
  rcases hι_raw' with ⟨ι_raw, hι_raw, hι_raw_prev, hι_raw_eq⟩
  obtain ⟨w₀', hch_k, _, hmatch_bwd⟩ :=
    iterated_chamber_align_and_vertex F hkd' idx_k hidx_k η_k η'_k e_k F_k
  obtain ⟨w_orb', hw_orb'W, hw_orb'_eq⟩ := F_k.hθ_orb ι_raw' ⟨ι_raw, hι_raw, hι_raw_prev, hι_raw_eq⟩ x_pos
  let w_align' : W_k := w₀' * ⟨w_orb', hw_orb'W⟩
  let y_k : SphereVec (d - k) := applyOrth w_align'.1 x_pos
  have hy_k_std : ∀ b : Fin d, b ∉ Set.range idx_k → 0 ≤ inner ℝ (emb_k y_k.1) (F.n b).1 := by
    apply (hch_k y_k).mp
    refine ⟨(F_k.θ (ι_raw' x_pos)).1, (F_k.θ (ι_raw' x_pos)).2, ?_⟩
    apply Subtype.ext
    change w₀'.1 (F_k.θ (ι_raw' x_pos)).1.1 = w₀'.1 (w_orb' x_pos.1)
    rw [congrArg Subtype.val hw_orb'_eq]; rfl
  rcases w_align'.2 with ⟨w_align, hw_alignW, hw_align_fix, hw_align_emb⟩
  let ι_1 : SphereVec d → GeodesicRay o := fun z => ι_raw (applyOrth w_align⁻¹ z)
  have hι_1 : ι_1 ∈ A := F.hA.2.2.2.2.1 ι_raw hι_raw w_align⁻¹ (W.inv_mem hw_alignW)
  have hι_1_prev : ∀ a : Fin k, ι_1 (gsVec F.u idx_k a) = η_k a ∧
      ι_1 ⟨-(gsVec F.u idx_k a).1, by simp [(gsVec F.u idx_k a).2]⟩ = η'_k a := by
    intro a
    have hfix_inv : w_align.symm (gsVec F.u idx_k a).1 = (gsVec F.u idx_k a).1 :=
      w_align.injective (by rw [w_align.apply_symm_apply, hw_align_fix a])
    constructor
    · have : applyOrth w_align⁻¹ (gsVec F.u idx_k a) = gsVec F.u idx_k a := Subtype.ext hfix_inv
      exact (congrArg ι_raw this).trans (hι_raw_prev a).1
    · have : applyOrth w_align⁻¹ ⟨-(gsVec F.u idx_k a).1, by simp [(gsVec F.u idx_k a).2]⟩ =
          ⟨-(gsVec F.u idx_k a).1, by simp [(gsVec F.u idx_k a).2]⟩ := by
        apply Subtype.ext; change w_align.symm (-(gsVec F.u idx_k a).1) = -(gsVec F.u idx_k a).1
        rw [map_neg, hfix_inv]
      exact (congrArg ι_raw this).trans (hι_raw_prev a).2
  have hι_1_pos : ι_1 (embSphere emb_k y_k) = η_last := by
    have h1 : applyOrth w_align⁻¹ (embSphere emb_k y_k) = embSphere emb_k x_pos := by
      apply Subtype.ext
      apply w_align.injective
      change w_align (w_align.symm (emb_k (w_align'.1 x_pos.1))) = w_align (emb_k x_pos.1)
      rw [w_align.apply_symm_apply, hw_align_emb x_pos.1]
    dsimp [ι_1]
    rw [h1, ← hι_raw_eq x_pos, hx_pos]
  have hι_1_neg : ι_1 ⟨-(embSphere emb_k y_k).1, by simp [(embSphere emb_k y_k).2]⟩ = η'_last := by
    have hmem : η'_last ∈ Set.range ι_1 := by
      refine ⟨applyOrth w_align (embSphere emb_k x_neg), ?_⟩
      dsimp [ι_1]
      have : applyOrth w_align⁻¹ (applyOrth w_align (embSphere emb_k x_neg)) = embSphere emb_k x_neg := by
        apply Subtype.ext; simp [applyOrth]
      rw [this, ← hι_raw_eq x_neg, hx_neg]
    rcases hmem with ⟨z, hz⟩
    have hpi : sphereDist (embSphere emb_k y_k) z = Real.pi := by
      rw [← F.hA.2.2.2.1 ι_1 hι_1, hι_1_pos, hz, hη_pi]
    have hz_eq : z = ⟨-(embSphere emb_k y_k).1, by simp [(embSphere emb_k y_k).2]⟩ :=
      Subtype.ext ((sphereDist_eq_pi_iff _ _).mp hpi)
    rwa [← hz_eq]
  let frame_y : Fin (k + 1) → SphereVec d := Fin.snoc (gsVec F.u idx_k) (embSphere emb_k y_k)
  have hframe_y_ortho : ∀ i j : Fin (k + 1),
      inner ℝ (frame_y i).1 (frame_y j).1 = if i = j then 1 else 0 := by
    have hsp_k := gsVec_spec F.hu_orth F.hu_pos hidx_k
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [frame_y, Fin.snoc_last, (embSphere emb_k y_k).2]
      · simp only [frame_y, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
        exact equatorEmb_orth e_k ⟨j', rfl⟩ y_k.1
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [frame_y, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
        rw [real_inner_comm]; exact equatorEmb_orth e_k ⟨i', rfl⟩ y_k.1
      · simp only [frame_y, Fin.snoc_castSucc]
        rw [hsp_k.1 i' j']
        by_cases hij : i' = j'
        · subst hij; simp
        · simp [hij, Fin.castSucc_inj]
  let σ_y : SphereVec (k + 1) → GeodesicRay o := fun x =>
    ι_1 ⟨∑ a : Fin (k + 1), x.1 a • (frame_y a).1, by
      rw [norm_sum_orthonormal hframe_y_ortho, x.2]⟩
  have hσ_y_iso : ∀ x y : SphereVec (k + 1), titsAngle (σ_y x) (σ_y y) = sphereDist x y := by
    intro x y
    dsimp [σ_y]
    rw [F.hA.2.2.2.1 ι_1 hι_1, sphereDist, sphereDist, inner_sum_orthonormal hframe_y_ortho]
  have hσ_y_basis : ∀ a : Fin (k + 1),
      σ ⟨EuclideanSpace.single a 1, by simp⟩ = σ_y ⟨EuclideanSpace.single a 1, by simp⟩ := by
    intro a
    rw [hσ_pos a]
    dsimp [σ_y]
    have hsum_single : (∑ j : Fin (k + 1), (EuclideanSpace.single a (1 : ℝ) j) • (frame_y j).1) =
        (frame_y a).1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h1 : ι_1 (frame_y a) = η a := by
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · simp [frame_y, Fin.snoc_last, hι_1_pos, η_last]
      · simp [frame_y, Fin.snoc_castSucc, (hι_1_prev a').1, η_k]
    rw [← h1]
    exact congrArg ι_1 (Subtype.ext hsum_single.symm)
  have horth_eq : ∀ x : SphereVec (k + 1), (∀ a : Fin (k + 1), 0 ≤ x.1 a) → σ x = σ_y x :=
    positive_orthant_eq_of_cat1_unique (heq.cat1_unique_geodesic o hcat) σ σ_y hσ_iso hσ_y_iso hσ_y_basis
  obtain ⟨lam, hlam_pos, hS_pos, hS_zero⟩ := exists_pos_gsVec_weights F.hu_orth F.hu_pos hidx_k
  let S_prev := ∑ a : Fin k, lam a • (gsVec F.u idx_k a).1
  let B_wt : ℝ := 1 + ∑ a : Fin k, (|inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1| +
    |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1|)
  have hB_pos : 0 < B_wt := by
    have : 0 ≤ ∑ a : Fin k, (|inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1| +
        |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1|) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hex_m : ∃ m : ℝ, 0 < m ∧ ∀ a : Fin k, m ≤ inner ℝ S_prev (F.n (idx_k a)).1 := by
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, one_pos, fun a => Fin.elim0 a⟩
    · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
      obtain ⟨a₀, _, ha₀⟩ := Finset.univ.exists_min_image
        (fun a : Fin k => inner ℝ S_prev (F.n (idx_k a)).1) Finset.univ_nonempty
      exact ⟨inner ℝ S_prev (F.n (idx_k a₀)).1, hS_pos a₀, fun a => ha₀ a (Finset.mem_univ a)⟩
  obtain ⟨m_val, hm_pos, hm_le⟩ := hex_m
  let ε : ℝ := m_val / (2 * B_wt)
  have hε_pos : 0 < ε := div_pos hm_pos (by linarith)
  let c_raw : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (Fin.snoc lam ε)
  have hc_raw_ne : c_raw ≠ 0 := by
    intro h0
    have h1 : c_raw (Fin.last k) = 0 := by rw [h0]; rfl
    simp [c_raw, Fin.snoc_last] at h1
    linarith
  have hc_norm_pos : 0 < ‖c_raw‖ := norm_pos_iff.mpr hc_raw_ne
  let c_unit : SphereVec (k + 1) := ⟨‖c_raw‖⁻¹ • c_raw, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_norm_pos.le),
      inv_mul_cancel₀ hc_norm_pos.ne']⟩
  have hc_unit_nn : ∀ a : Fin (k + 1), 0 ≤ c_unit.1 a := by
    intro a
    change 0 ≤ ‖c_raw‖⁻¹ * c_raw a
    refine mul_nonneg (inv_nonneg.mpr hc_norm_pos.le) ?_
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · simp [c_raw, Fin.snoc_last]; exact hε_pos.le
    · simp [c_raw, Fin.snoc_castSucc]; exact (hlam_pos a').le
  let q_gs : SphereVec d := ⟨∑ a : Fin (k + 1), c_unit.1 a • (gsVec F.u idx a).1, by
    rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos hidx).1, c_unit.2]⟩
  let q_y : SphereVec d := ⟨∑ a : Fin (k + 1), c_unit.1 a • (frame_y a).1, by
    rw [norm_sum_orthonormal hframe_y_ortho, c_unit.2]⟩
  have hq_gs_vec : q_gs.1 = ‖c_raw‖⁻¹ • (S_prev + ε • (gsVec F.u idx (Fin.last k)).1) := by
    dsimp [q_gs, S_prev]
    rw [Fin.sum_univ_castSucc, smul_add, smul_smul, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, hgs_pref a]
      simp [c_unit, c_raw, Fin.snoc_castSucc]
    · change (‖c_raw‖⁻¹ * c_raw (Fin.last k)) • (gsVec F.u idx (Fin.last k)).1 = _
      simp [c_raw, Fin.snoc_last]
  have hq_y_vec : q_y.1 = ‖c_raw‖⁻¹ • (S_prev + ε • (embSphere emb_k y_k).1) := by
    dsimp [q_y, S_prev]
    rw [Fin.sum_univ_castSucc, smul_add, smul_smul, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul]; simp [frame_y, c_unit, c_raw, Fin.snoc_castSucc]
    · change (‖c_raw‖⁻¹ * c_raw (Fin.last k)) • (frame_y (Fin.last k)).1 = _
      simp [c_raw, frame_y, Fin.snoc_last]
  have hq_gs_Δ : q_gs ∈ F.Δ := by
    rw [F.hΔ_iff]
    intro b
    rw [hq_gs_vec, inner_smul_left, RCLike.conj_to_real]
    refine mul_nonneg (inv_nonneg.mpr hc_norm_pos.le) ?_
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    by_cases hb : b ∈ Set.range idx_k
    · rcases hb with ⟨a, rfl⟩
      have hterm_le : |inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1| ≤ B_wt := by
        have h1 : |inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1| ≤
            |inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1| +
            |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1| := le_add_of_nonneg_right (abs_nonneg _)
        have h2 := Finset.single_le_sum (f := fun j : Fin k =>
            |inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k j)).1| +
            |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k j)).1|)
          (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)
        linarith
      have hmul_le : ε * |inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1| ≤ m_val / 2 := by
        calc ε * |inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1|
            ≤ ε * B_wt := mul_le_mul_of_nonneg_left hterm_le hε_pos.le
          _ = m_val / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
      have hge := neg_abs_le (inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1)
      have hma := hm_le a
      nlinarith
    · rw [hS_zero b hb, zero_add]
      refine mul_nonneg hε_pos.le ?_
      have hsp := gsVec_spec F.hu_orth F.hu_pos hidx
      by_cases hbl : b = idx (Fin.last k)
      · subst hbl; exact (hsp.2.1 (Fin.last k)).le
      · rw [hsp.2.2.1 (Fin.last k) b fun j _ hj => by
          refine Fin.lastCases ?_ (fun j' => ?_) j hj
          · exact Ne.symm hbl
          · intro h; exact hb ⟨j', h⟩]
  have hq_y_Δ : q_y ∈ F.Δ := by
    rw [F.hΔ_iff]
    intro b
    rw [hq_y_vec, inner_smul_left, RCLike.conj_to_real]
    refine mul_nonneg (inv_nonneg.mpr hc_norm_pos.le) ?_
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    by_cases hb : b ∈ Set.range idx_k
    · rcases hb with ⟨a, rfl⟩
      have hterm_le : |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1| ≤ B_wt := by
        have h1 : |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1| ≤
            |inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k a)).1| +
            |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1| := le_add_of_nonneg_left (abs_nonneg _)
        have h2 := Finset.single_le_sum (f := fun j : Fin k =>
            |inner ℝ (gsVec F.u idx (Fin.last k)).1 (F.n (idx_k j)).1| +
            |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k j)).1|)
          (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)
        linarith
      have hmul_le : ε * |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1| ≤ m_val / 2 := by
        calc ε * |inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1|
            ≤ ε * B_wt := mul_le_mul_of_nonneg_left hterm_le hε_pos.le
          _ = m_val / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
      have hge := neg_abs_le (inner ℝ (embSphere emb_k y_k).1 (F.n (idx_k a)).1)
      have hma := hm_le a
      nlinarith
    · rw [hS_zero b hb, zero_add]
      exact mul_nonneg hε_pos.le (hy_k_std b hb)
  obtain ⟨w_orb, hw_orbW, hw_orb_eq⟩ := hσ_type c_unit hc_unit_nn
  have hθ_qy : F.θ (σ c_unit) = ⟨q_y, hq_y_Δ⟩ := by
    rw [horth_eq c_unit hc_unit_nn]
    exact F.hθ_chart ι_1 hι_1 ⟨q_y, hq_y_Δ⟩
  rw [hθ_qy] at hw_orb_eq
  have hq_eq : q_gs = q_y :=
    congrArg Subtype.val (F.eq_of_mem_Δ_of_orbit (x := ⟨q_gs, hq_gs_Δ⟩) (y := ⟨q_y, hq_y_Δ⟩)
      (w := ⟨w_orb, hw_orbW⟩) hw_orb_eq.symm)
  have hy_k_eq_gs : (embSphere emb_k y_k).1 = (gsVec F.u idx (Fin.last k)).1 := by
    have h1 : q_gs.1 = q_y.1 := congrArg Subtype.val hq_eq
    rw [hq_gs_vec, hq_y_vec] at h1
    have h2 := smul_right_injective _ (inv_ne_zero hc_norm_pos.ne') h1
    have h3 := add_left_cancel h2
    exact (smul_right_injective _ hε_pos.ne' h3).symm
  have hlast_not : idx (Fin.last k) ∉ Set.range idx_k := by
    rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j (hidx hj)
  obtain ⟨b_k, hb_k_eq⟩ := hmatch_bwd (idx (Fin.last k)) hlast_not
  have hsnoc_idx : Fin.snoc idx_k (idx (Fin.last k)) = idx := by
    ext i; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc, idx_k]) i
  rw [hsnoc_idx] at hb_k_eq
  have hy_k_eq_wk : y_k = applyOrth w₀'.1 (F_k.u b_k) := by
    apply Subtype.ext; apply emb_k.injective
    exact hy_k_eq_gs.trans hb_k_eq.symm
  let ι_1' : SphereVec (d - k) → Z_k := fun x => ⟨ι_1 (embSphere emb_k x), by
    intro a
    constructor
    · rw [← (hι_1_prev a).1, F.hA.2.2.2.1 ι_1 hι_1, sphereDist, real_inner_comm]; dsimp [embSphere]
      rw [equatorEmb_orth e_k ⟨a, rfl⟩ x.1, Real.arccos_zero]
    · rw [← (hι_1_prev a).2, F.hA.2.2.2.1 ι_1 hι_1, sphereDist, inner_neg_left,
        real_inner_comm]; dsimp [embSphere]
      rw [equatorEmb_orth e_k ⟨a, rfl⟩ x.1, neg_zero, Real.arccos_zero]⟩
  have hι_1'_mem : ι_1' ∈ A_k := ⟨ι_1, hι_1, hι_1_prev, fun _ => rfl⟩
  let ι_0' : SphereVec (d - k) → Z_k := fun x => ι_1' (applyOrth w₀'.1 x)
  have hι_0'_mem : ι_0' ∈ A_k := F_k.hA.2.2.2.2.1 ι_1' hι_1'_mem w₀'.1 w₀'.2
  have hι_0'_pos : ι_0' (F_k.u b_k) = ⟨η_last, hη_last_mem⟩ := Subtype.ext (by
    change ι_1 (embSphere emb_k (applyOrth w₀'.1 (F_k.u b_k))) = η_last
    rw [← hy_k_eq_wk, hι_1_pos])
  have hι_0'_neg : ι_0' ⟨-(F_k.u b_k).1, by simp [(F_k.u b_k).2]⟩ = ⟨η'_last, hη'_last_mem⟩ :=
    Subtype.ext (by
      change ι_1 (embSphere emb_k (applyOrth w₀'.1 ⟨-(F_k.u b_k).1, _⟩)) = η'_last
      have hneg : applyOrth w₀'.1 ⟨-(F_k.u b_k).1, by simp [(F_k.u b_k).2]⟩ =
          ⟨-y_k.1, by simp [y_k.2]⟩ := by
        apply Subtype.ext; change w₀'.1 (-(F_k.u b_k).1) = -y_k.1
        rw [map_neg, hy_k_eq_wk]; rfl
      rw [hneg]
      have hneg2 : embSphere emb_k ⟨-y_k.1, by simp [y_k.2]⟩ =
          ⟨-(embSphere emb_k y_k).1, by simp [(embSphere emb_k y_k).2]⟩ := by
        apply Subtype.ext; exact map_neg emb_k y_k.1
      rw [hneg2, hι_1_neg])
  exact ⟨hη_last_mem, hη'_last_mem, hη_pi, w₀', b_k, ι_0', hι_0'_mem, hb_k_eq, hι_0'_pos, hι_0'_neg⟩

/-- Inductive step (`k → k + 1`) of `iterated_equator_building`. -/
lemma iterated_equator_step (heq : SphericalBuildingEquatorInputs)
    {Y : Type} [MetricSpace Y] [ProperSpace Y] (o : Y) (hcat : IsCAT0 Y)
    {d k : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → GeodesicRay o)}
    (F : FullWeylData titsAngle W A) (hkd : k + 1 < d)
    (idx : Fin (k + 1) → Fin d) (hidx : Function.Injective idx)
    (η η' : Fin (k + 1) → GeodesicRay o)
    (σ : SphereVec (k + 1) → GeodesicRay o)
    (hσ_iso : ∀ x y : SphereVec (k + 1), titsAngle (σ x) (σ y) = sphereDist x y)
    (hσ_pos : ∀ a : Fin (k + 1), σ ⟨EuclideanSpace.single a 1, by simp⟩ = η a)
    (hσ_neg : ∀ a : Fin (k + 1), σ ⟨-EuclideanSpace.single a 1, by simp⟩ = η' a)
    (hσ_type : ∀ x : SphereVec (k + 1), (∀ a : Fin (k + 1), 0 ≤ x.1 a) →
      ∃ w ∈ W, (F.θ (σ x)).1 = applyOrth w
        ⟨∑ a : Fin (k + 1), x.1 a • (gsVec F.u idx a).1, by
          rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos hidx).1, x.2]⟩)
    (e_k : (Submodule.span ℝ (Set.range fun a : Fin k => (gsVec F.u (fun j => idx (Fin.castSucc j)) a).1))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d - k)))
    (hA_k : IsKleinerLeebThickAtlas (fun p q : Subtype (IteratedLink titsAngle
        (fun a : Fin k => η (Fin.castSucc a)) (fun a : Fin k => η' (Fin.castSucc a))) => titsAngle p.1 q.1)
      (iteratedEquatorGroup W (gsVec F.u (fun a : Fin k => idx (Fin.castSucc a))) (equatorEmb _ e_k))
      (iteratedEquatorAtlas titsAngle (fun a : Fin k => η (Fin.castSucc a))
        (fun a : Fin k => η' (Fin.castSucc a)) (gsVec F.u (fun a : Fin k => idx (Fin.castSucc a)))
        (equatorEmb _ e_k) A))
    (hpres_k : ∀ (F_m : FullWeylData (fun p q : Subtype (IteratedLink titsAngle
        (fun a : Fin k => η (Fin.castSucc a)) (fun a : Fin k => η' (Fin.castSucc a))) => titsAngle p.1 q.1)
        (iteratedEquatorGroup W (gsVec F.u (fun a : Fin k => idx (Fin.castSucc a))) (equatorEmb _ e_k))
        (iteratedEquatorAtlas titsAngle (fun a : Fin k => η (Fin.castSucc a))
          (fun a : Fin k => η' (Fin.castSucc a)) (gsVec F.u (fun a : Fin k => idx (Fin.castSucc a)))
          (equatorEmb _ e_k) A))
       (φ : GeodesicRay o ≃ GeodesicRay o),
       (∀ x y, titsAngle (φ x) (φ y) = titsAngle x y) →
       (∀ x, F.θ (φ x) = F.θ x) →
       (∀ a : Fin k, φ (η (Fin.castSucc a)) = η (Fin.castSucc a) ∧
         φ (η' (Fin.castSucc a)) = η' (Fin.castSucc a)) →
       ∃ φ_m : Subtype (IteratedLink titsAngle (fun a : Fin k => η (Fin.castSucc a))
         (fun a : Fin k => η' (Fin.castSucc a))) ≃
         Subtype (IteratedLink titsAngle (fun a : Fin k => η (Fin.castSucc a))
         (fun a : Fin k => η' (Fin.castSucc a))),
         (∀ p, (φ_m p).1 = φ p.1) ∧
         (∀ p q, titsAngle (φ_m p).1 (φ_m q).1 = titsAngle p.1 q.1) ∧
         (∀ p, F_m.θ (φ_m p) = F_m.θ p))
    (e_k1 : (Submodule.span ℝ (Set.range fun a : Fin (k + 1) => (gsVec F.u idx a).1))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d - (k + 1)))) :
    let emb_k1 := equatorEmb (Set.range fun a : Fin (k + 1) => (gsVec F.u idx a).1) e_k1
    let Z_k1 := Subtype (IteratedLink titsAngle η η')
    let W_k1 := iteratedEquatorGroup W (gsVec F.u idx) emb_k1
    let A_k1 := iteratedEquatorAtlas titsAngle η η' (gsVec F.u idx) emb_k1 A
    IsKleinerLeebThickAtlas (fun p q : Z_k1 => titsAngle p.1 q.1) W_k1 A_k1 ∧
    (∀ (F_k1 : FullWeylData (fun p q : Z_k1 => titsAngle p.1 q.1) W_k1 A_k1)
       (φ : GeodesicRay o ≃ GeodesicRay o),
       (∀ x y, titsAngle (φ x) (φ y) = titsAngle x y) →
       (∀ x, F.θ (φ x) = F.θ x) →
       (∀ a : Fin (k + 1), φ (η a) = η a ∧ φ (η' a) = η' a) →
       ∃ φ_k1 : Z_k1 ≃ Z_k1,
         (∀ p, (φ_k1 p).1 = φ p.1) ∧
         (∀ p q, titsAngle (φ_k1 p).1 (φ_k1 q).1 = titsAngle p.1 q.1) ∧
         (∀ p, F_k1.θ (φ_k1 p) = F_k1.θ p)) := by
  classical
  intro emb_k1 Z_k1 W_k1 A_k1
  let idx_k : Fin k → Fin d := fun a => idx (Fin.castSucc a)
  let η_k : Fin k → GeodesicRay o := fun a => η (Fin.castSucc a)
  let η'_k : Fin k → GeodesicRay o := fun a => η' (Fin.castSucc a)
  have hgs_pref : ∀ a : Fin k, gsVec F.u idx_k a = gsVec F.u idx (Fin.castSucc a) := fun a =>
    gsVec_prefix (Nat.le_succ k) F.u idx a
  let emb_k := equatorEmb (Set.range fun a : Fin k => (gsVec F.u idx_k a).1) e_k
  let Z_k := Subtype (IteratedLink titsAngle η_k η'_k)
  let W_k := iteratedEquatorGroup W (gsVec F.u idx_k) emb_k
  let A_k := iteratedEquatorAtlas titsAngle η_k η'_k (gsVec F.u idx_k) emb_k A
  let F_k := FullWeylData.ofFull hA_k (heq.weyl_theory_full Z_k _)
  let η_last := η (Fin.last k)
  let η'_last := η' (Fin.last k)
  obtain ⟨hη_last_mem, hη'_last_mem, hη_pi, w₀', b_k, ι_0', hι_0'_mem, hb_k_eq, hι_0'_pos, hι_0'_neg⟩ :=
    iterated_equator_step_align heq o hcat F hkd idx hidx η η' σ hσ_iso hσ_pos hσ_neg hσ_type e_k F_k
  -- Step B: Apply `lemma_equator_building` to `F_k` at vertex `b_k` with the exact aligning
  -- linear isometry `e_step : (span {F_k.u b_k})ᗮ ≃ₗᵢ ℝ^{d - (k + 1)}`!
  have hd_sub : 2 ≤ d - k := by omega
  have hdim_eq : d - k - 1 = d - (k + 1) := by omega
  have hstep_mem : ∀ z : (Submodule.span ℝ {(F_k.u b_k).1})ᗮ,
      emb_k (w₀'.1 z.1) ∈ (Submodule.span ℝ (Set.range fun a : Fin (k + 1) => (gsVec F.u idx a).1))ᗮ := by
    intro z
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, rfl⟩
      dsimp only
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · rw [← hb_k_eq, emb_k.inner_map_map, w₀'.1.inner_map_map]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp z.2
      · rw [← hgs_pref a', real_inner_comm]
        exact equatorEmb_orth e_k ⟨a', rfl⟩ (w₀'.1 z.1)
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]
  have hstep_inv_mem_k : ∀ y : (Submodule.span ℝ (Set.range fun a : Fin (k + 1) => (gsVec F.u idx a).1))ᗮ,
      y.1 ∈ (Submodule.span ℝ (Set.range fun a : Fin k => (gsVec F.u idx_k a).1))ᗮ := by
    intro y
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, rfl⟩
      dsimp only
      rw [hgs_pref a]
      exact y.2 _ (Submodule.subset_span ⟨Fin.castSucc a, rfl⟩)
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]
  have hstep_inv_mem : ∀ y : (Submodule.span ℝ (Set.range fun a : Fin (k + 1) => (gsVec F.u idx a).1))ᗮ,
      w₀'.1.symm (e_k ⟨y.1, hstep_inv_mem_k y⟩) ∈ (Submodule.span ℝ {(F_k.u b_k).1})ᗮ := by
    intro y
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h1 : inner ℝ (F_k.u b_k).1 (w₀'.1.symm (e_k ⟨y.1, hstep_inv_mem_k y⟩)) =
        inner ℝ (w₀'.1 (F_k.u b_k).1) (e_k ⟨y.1, hstep_inv_mem_k y⟩) := by
      simpa using (w₀'.1.inner_map_map (F_k.u b_k).1 (w₀'.1.symm (e_k ⟨y.1, hstep_inv_mem_k y⟩))).symm
    rw [h1, ← emb_k.inner_map_map, hb_k_eq, equatorEmb_e_apply e_k]
    exact y.2 _ (Submodule.subset_span ⟨Fin.last k, rfl⟩)
  let e_step_raw : (Submodule.span ℝ {(F_k.u b_k).1})ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - (k + 1))) :=
    { toFun := fun z => e_k1 ⟨emb_k (w₀'.1 z.1), hstep_mem z⟩
      invFun := fun x => ⟨w₀'.1.symm (e_k ⟨emb_k1 x, hstep_inv_mem_k (e_k1.symm x)⟩),
        hstep_inv_mem (e_k1.symm x)⟩
      left_inv := fun z => Subtype.ext (by
        have h1 : emb_k1 (e_k1 ⟨emb_k (w₀'.1 z.1), hstep_mem z⟩) = emb_k (w₀'.1 z.1) :=
          equatorEmb_e_apply e_k1 _
        have h2 : e_k ⟨emb_k (w₀'.1 z.1), hstep_inv_mem_k ⟨emb_k (w₀'.1 z.1), hstep_mem z⟩⟩ =
            w₀'.1 z.1 := by
          apply emb_k.injective; exact equatorEmb_e_apply e_k _
        have hsub : (⟨emb_k1 (e_k1 ⟨emb_k (w₀'.1 z.1), hstep_mem z⟩),
            hstep_inv_mem_k (e_k1.symm (e_k1 ⟨emb_k (w₀'.1 z.1), hstep_mem z⟩))⟩ :
            (Submodule.span ℝ (Set.range fun a : Fin k => (gsVec F.u idx_k a).1))ᗮ) =
            ⟨emb_k (w₀'.1 z.1), hstep_inv_mem_k ⟨emb_k (w₀'.1 z.1), hstep_mem z⟩⟩ :=
          Subtype.ext h1
        change w₀'.1.symm (e_k _) = z.1
        rw [hsub, h2, w₀'.1.symm_apply_apply])
      right_inv := fun x => by
        have h1 : emb_k (w₀'.1 (w₀'.1.symm (e_k ⟨emb_k1 x, hstep_inv_mem_k (e_k1.symm x)⟩))) = emb_k1 x := by
          rw [w₀'.1.apply_symm_apply]; exact equatorEmb_e_apply e_k _
        have h2 : (⟨emb_k (w₀'.1 (w₀'.1.symm (e_k ⟨emb_k1 x, hstep_inv_mem_k (e_k1.symm x)⟩))),
            hstep_mem ⟨w₀'.1.symm (e_k ⟨emb_k1 x, hstep_inv_mem_k (e_k1.symm x)⟩),
              hstep_inv_mem (e_k1.symm x)⟩⟩ :
            (Submodule.span ℝ (Set.range fun a : Fin (k + 1) => (gsVec F.u idx a).1))ᗮ) = e_k1.symm x :=
          Subtype.ext h1
        change e_k1 _ = x
        rw [h2, e_k1.apply_symm_apply]
      map_add' := fun a b => by
        have : (⟨emb_k (w₀'.1 (a.1 + b.1)), hstep_mem (a + b)⟩ :
          (Submodule.span ℝ (Set.range fun a : Fin (k + 1) => (gsVec F.u idx a).1))ᗮ) =
          ⟨emb_k (w₀'.1 a.1), hstep_mem a⟩ + ⟨emb_k (w₀'.1 b.1), hstep_mem b⟩ := by
          ext; simp [map_add]
        exact (congrArg e_k1 this).trans (map_add e_k1 _ _)
      map_smul' := fun c a => by
        have : (⟨emb_k (w₀'.1 (c • a.1)), hstep_mem (c • a)⟩ :
          (Submodule.span ℝ (Set.range fun a : Fin (k + 1) => (gsVec F.u idx a).1))ᗮ) =
          c • ⟨emb_k (w₀'.1 a.1), hstep_mem a⟩ := by
          ext; simp [map_smul]
        exact (congrArg e_k1 this).trans (map_smul e_k1 _ _)
      norm_map' := fun z => by
        change ‖e_k1 ⟨emb_k (w₀'.1 z.1), hstep_mem z⟩‖ = ‖z‖
        rw [e_k1.norm_map]; exact (emb_k.norm_map _).trans (w₀'.1.norm_map z.1) }
  let e_cast : EuclideanSpace ℝ (Fin (d - (k + 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - k - 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim_eq.symm)
  let e_step : (Submodule.span ℝ {(F_k.u b_k).1})ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - k - 1)) :=
    e_step_raw.trans e_cast
  let emb_step := equatorEmb {(F_k.u b_k).1} e_step
  have h_uniq_k : ∀ (a b q₁ q₂ : Z_k) (r : ℝ),
      titsAngle a.1 b.1 < Real.pi → 0 ≤ r → r ≤ titsAngle a.1 b.1 →
      titsAngle a.1 q₁.1 = r → titsAngle q₁.1 b.1 = titsAngle a.1 b.1 - r →
      titsAngle a.1 q₂.1 = r → titsAngle q₂.1 b.1 = titsAngle a.1 b.1 - r → q₁ = q₂ :=
    fun a b q₁ q₂ r h1 h2 h3 h4 h5 h6 h7 =>
      Subtype.ext (heq.cat1_unique_geodesic o hcat a.1 b.1 q₁.1 q₂.1 r h1 h2 h3 h4 h5 h6 h7)
  obtain ⟨_, hA_step, hpart3_step⟩ :=
    lemma_equator_building heq F_k h_uniq_k hd_sub b_k ⟨η_last, hη_last_mem⟩ ⟨η'_last, hη'_last_mem⟩
      hη_pi ⟨ι_0', hι_0'_mem, hι_0'_pos, hι_0'_neg⟩ e_step
  -- Key identity: `emb_k (w₀'.1 (emb_step (e_cast x))) = emb_k1 x`!
  have hemb_step_eq : ∀ x : EuclideanSpace ℝ (Fin (d - (k + 1))),
      emb_k (w₀'.1 (emb_step (e_cast x))) = emb_k1 x := by
    intro x
    have h1 : emb_step (e_cast x) = (e_step_raw.symm x).1 := by
      dsimp [emb_step, equatorEmb, e_step]
      simp
    rw [h1]
    change emb_k (w₀'.1 (w₀'.1.symm (e_k ⟨emb_k1 x, hstep_inv_mem_k (e_k1.symm x)⟩))) = emb_k1 x
    rw [w₀'.1.apply_symm_apply]
    exact equatorEmb_e_apply e_k _
  -- Transport `hA_step` along `e_cast` (domain) and `equivZ : Subtype (BuildingLink ...) ≃ Z_k1` (codomain)!
  let equivZ : Subtype (BuildingLink (fun p q : Z_k => titsAngle p.1 q.1)
      ⟨η_last, hη_last_mem⟩ ⟨η'_last, hη'_last_mem⟩) ≃ Z_k1 :=
    { toFun := fun p => ⟨p.1.1, fun a =>
        Fin.lastCases p.2 (fun a' => p.1.2 a') a⟩
      invFun := fun q => ⟨⟨q.1, fun a' => q.2 (Fin.castSucc a')⟩, q.2 (Fin.last k)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA_step_tr := isKleinerLeebThickAtlas_transport
    (dZ₂ := fun p q : Z_k1 => titsAngle p.1 q.1) hA_step equivZ (fun _ _ => rfl)
  -- Now transport the dimension `Fin (d - k - 1)` to `Fin (d - (k + 1))` via `e_cast`!
  -- Since `d - k - 1 = d - (k + 1)` propositionally (`hdim_eq`), just `subst`/rewrite `hdim_eq`!
  -- Even simpler: prove `W_step_cast = W_k1` and `A_step_cast = A_k1` directly!
  have hW_match : ∀ w'' : EuclideanSpace ℝ (Fin (d - (k + 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - (k + 1))),
      w'' ∈ W_k1 ↔ (e_cast.symm.trans (w''.trans e_cast)) ∈
        equatorGroup W_k (F_k.u b_k) emb_step := by
    intro w''
    let w''_c := e_cast.symm.trans (w''.trans e_cast)
    rcases w₀'.2 with ⟨w₀_amb, hw₀_ambW, hw₀_amb_fix, hw₀_amb_emb⟩
    constructor
    · rintro ⟨w, hwW, hw_fix, hw_emb⟩
      have hw_fix_k : ∀ a : Fin k, w (gsVec F.u idx_k a).1 = (gsVec F.u idx_k a).1 := fun a => by
        rw [hgs_pref a]; exact hw_fix (Fin.castSucc a)
      have hS_k_fix : ∀ s ∈ Set.range (fun a : Fin k => (gsVec F.u idx_k a).1), w s = s := by
        rintro _ ⟨a, rfl⟩; exact hw_fix_k a
      let w_k := restrictOrthFixing e_k w hS_k_fix
      have hw_k_mem : w_k ∈ W_k := ⟨w, hwW, hw_fix_k, fun x => equatorEmb_restrictOrthFixing e_k w _ x⟩
      let w' := w₀'.1⁻¹ * w_k * w₀'.1
      have hw'_mem : w' ∈ W_k := W_k.mul_mem (W_k.mul_mem (W_k.inv_mem w₀'.2) hw_k_mem) w₀'.2
      refine ⟨w', hw'_mem, ?_, ?_⟩
      · apply w₀'.1.injective; apply emb_k.injective
        change emb_k (w₀'.1 (w₀'.1.symm (w_k (w₀'.1 (F_k.u b_k).1)))) = emb_k (w₀'.1 (F_k.u b_k).1)
        rw [w₀'.1.apply_symm_apply, equatorEmb_restrictOrthFixing, hb_k_eq, hw_fix (Fin.last k)]
      · intro x
        obtain ⟨x₀, rfl⟩ : ∃ x₀, x = e_cast x₀ := ⟨e_cast.symm x, (e_cast.apply_symm_apply x).symm⟩
        apply w₀'.1.injective; apply emb_k.injective
        change emb_k (w₀'.1 (emb_step (e_cast (w'' x₀)))) =
          emb_k (w₀'.1 (w₀'.1.symm (w_k (w₀'.1 (emb_step (e_cast x₀))))))
        rw [hemb_step_eq (w'' x₀), w₀'.1.apply_symm_apply, equatorEmb_restrictOrthFixing,
          hemb_step_eq x₀, hw_emb x₀]
    · rintro ⟨w', hw'W, hw'_fix, hw'_emb⟩
      have hw_conj_mem : w₀'.1 * w' * w₀'.1⁻¹ ∈ W_k :=
        W_k.mul_mem (W_k.mul_mem w₀'.2 hw'W) (W_k.inv_mem w₀'.2)
      rcases hw_conj_mem with ⟨w, hwW, hw_fix_k, hw_emb_k⟩
      refine ⟨w, hwW, ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · rw [← hb_k_eq, ← hw_emb_k]
          change emb_k (w₀'.1 (w' (w₀'.1.symm (w₀'.1 (F_k.u b_k).1)))) = emb_k (w₀'.1 (F_k.u b_k).1)
          rw [w₀'.1.symm_apply_apply, hw'_fix]
        · rw [← hgs_pref a']; exact hw_fix_k a'
      · intro x
        rw [← hemb_step_eq x, ← hw_emb_k, ← hemb_step_eq (w'' x)]
        congr 1
        change w₀'.1 (emb_step (w''_c (e_cast x))) = w₀'.1 (w' (w₀'.1.symm (w₀'.1 (emb_step (e_cast x)))))
        rw [w₀'.1.symm_apply_apply, hw'_emb (e_cast x)]
  have hA_match : ∀ ι'' : SphereVec (d - (k + 1)) → Z_k1,
      ι'' ∈ A_k1 ↔ (fun x : SphereVec (d - k - 1) => ι'' (applyOrth e_cast.symm x)) ∈
        (fun ι => equivZ ∘ ι) '' equatorAtlas (fun p q : Z_k => titsAngle p.1 q.1)
          ⟨η_last, hη_last_mem⟩ ⟨η'_last, hη'_last_mem⟩ (F_k.u b_k) emb_step A_k := by
    intro ι''
    rcases w₀'.2 with ⟨w₀_amb, hw₀_ambW, hw₀_amb_fix, hw₀_amb_emb⟩
    constructor
    · rintro ⟨ι, hι, hι_ends, hι_eq⟩
      let ι_shift : SphereVec d → GeodesicRay o := fun z => ι (applyOrth w₀_amb z)
      have hι_shift : ι_shift ∈ A := F.hA.2.2.2.2.1 ι hι w₀_amb hw₀_ambW
      have hι_shift_prev : ∀ a : Fin k, ι_shift (gsVec F.u idx_k a) = η_k a ∧
          ι_shift ⟨-(gsVec F.u idx_k a).1, by simp [(gsVec F.u idx_k a).2]⟩ = η'_k a := by
        intro a
        constructor
        · have : applyOrth w₀_amb (gsVec F.u idx_k a) = gsVec F.u idx (Fin.castSucc a) := by
            apply Subtype.ext; change w₀_amb (gsVec F.u idx_k a).1 = (gsVec F.u idx (Fin.castSucc a)).1
            rw [hw₀_amb_fix a, hgs_pref a]
          exact (congrArg ι this).trans (hι_ends (Fin.castSucc a)).1
        · have : applyOrth w₀_amb ⟨-(gsVec F.u idx_k a).1, by simp [(gsVec F.u idx_k a).2]⟩ =
              ⟨-(gsVec F.u idx (Fin.castSucc a)).1, by simp [(gsVec F.u idx (Fin.castSucc a)).2]⟩ := by
            apply Subtype.ext; change w₀_amb (-(gsVec F.u idx_k a).1) = -(gsVec F.u idx (Fin.castSucc a)).1
            rw [map_neg, hw₀_amb_fix a, hgs_pref a]
          exact (congrArg ι this).trans (hι_ends (Fin.castSucc a)).2
      let ι_k' : SphereVec (d - k) → Z_k := fun x => ⟨ι_shift (embSphere emb_k x), by
        intro a
        constructor
        · rw [← (hι_shift_prev a).1, F.hA.2.2.2.1 ι_shift hι_shift, sphereDist, real_inner_comm]
          dsimp [embSphere]; rw [equatorEmb_orth e_k ⟨a, rfl⟩ x.1, Real.arccos_zero]
        · rw [← (hι_shift_prev a).2, F.hA.2.2.2.1 ι_shift hι_shift, sphereDist, inner_neg_left,
            real_inner_comm]
          dsimp [embSphere]; rw [equatorEmb_orth e_k ⟨a, rfl⟩ x.1, neg_zero, Real.arccos_zero]⟩
      have hι_k'_mem : ι_k' ∈ A_k := ⟨ι_shift, hι_shift, hι_shift_prev, fun _ => rfl⟩
      have hι_k'_pos : ι_k' (F_k.u b_k) = ⟨η_last, hη_last_mem⟩ := Subtype.ext (by
        change ι (applyOrth w₀_amb (embSphere emb_k (F_k.u b_k))) = η_last
        have : applyOrth w₀_amb (embSphere emb_k (F_k.u b_k)) = gsVec F.u idx (Fin.last k) := by
          apply Subtype.ext; change w₀_amb (emb_k (F_k.u b_k).1) = (gsVec F.u idx (Fin.last k)).1
          rw [← hw₀_amb_emb, hb_k_eq]
        rw [this]; exact (hι_ends (Fin.last k)).1)
      have hι_k'_neg : ι_k' ⟨-(F_k.u b_k).1, by simp [(F_k.u b_k).2]⟩ = ⟨η'_last, hη'_last_mem⟩ :=
        Subtype.ext (by
          change ι (applyOrth w₀_amb (embSphere emb_k ⟨-(F_k.u b_k).1, _⟩)) = η'_last
          have : applyOrth w₀_amb (embSphere emb_k ⟨-(F_k.u b_k).1, by simp [(F_k.u b_k).2]⟩) =
              ⟨-(gsVec F.u idx (Fin.last k)).1, by simp [(gsVec F.u idx (Fin.last k)).2]⟩ := by
            apply Subtype.ext; change w₀_amb (emb_k (-(F_k.u b_k).1)) = -(gsVec F.u idx (Fin.last k)).1
            rw [map_neg, map_neg, ← hw₀_amb_emb, hb_k_eq]
          rw [this]; exact (hι_ends (Fin.last k)).2)
      let ι_step : SphereVec (d - k - 1) → Subtype (BuildingLink (fun p q : Z_k => titsAngle p.1 q.1)
          ⟨η_last, hη_last_mem⟩ ⟨η'_last, hη'_last_mem⟩) :=
        fun x => equivZ.symm (ι'' (applyOrth e_cast.symm x))
      refine ⟨ι_step, ⟨ι_k', hι_k'_mem, hι_k'_pos, hι_k'_neg, fun x => Subtype.ext ?_⟩,
        funext fun x => equivZ.apply_symm_apply _⟩
      change (ι'' (applyOrth e_cast.symm x)).1 = ι (applyOrth w₀_amb (embSphere emb_k (embSphere emb_step x)))
      rw [hι_eq]
      congr 1; apply Subtype.ext
      change emb_k1 (e_cast.symm x.1) = w₀_amb (emb_k (emb_step x.1))
      rw [← hw₀_amb_emb, ← hemb_step_eq (e_cast.symm x.1), e_cast.apply_symm_apply]
    · rintro ⟨ι_step, ⟨ι_k', ⟨ι_shift, hι_shift, hι_shift_prev, hι_k'_eq⟩, hι_k'_pos, hι_k'_neg, hι_step_eq⟩, hfun⟩
      let ι : SphereVec d → GeodesicRay o := fun z => ι_shift (applyOrth w₀_amb⁻¹ z)
      have hι : ι ∈ A := F.hA.2.2.2.2.1 ι_shift hι_shift w₀_amb⁻¹ (W.inv_mem hw₀_ambW)
      refine ⟨ι, hι, ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · constructor
          · have h1 : applyOrth w₀_amb⁻¹ (gsVec F.u idx (Fin.last k)) = embSphere emb_k (F_k.u b_k) := by
              apply Subtype.ext; apply w₀_amb.injective
              change w₀_amb (w₀_amb.symm (gsVec F.u idx (Fin.last k)).1) = w₀_amb (emb_k (F_k.u b_k).1)
              rw [w₀_amb.apply_symm_apply, ← hw₀_amb_emb, hb_k_eq]
            change ι_shift (applyOrth w₀_amb⁻¹ (gsVec F.u idx (Fin.last k))) = η (Fin.last k)
            rw [h1, ← hι_k'_eq, hι_k'_pos]
          · have h1 : applyOrth w₀_amb⁻¹ ⟨-(gsVec F.u idx (Fin.last k)).1, by simp [(gsVec F.u idx (Fin.last k)).2]⟩ =
                embSphere emb_k ⟨-(F_k.u b_k).1, by simp [(F_k.u b_k).2]⟩ := by
              apply Subtype.ext; apply w₀_amb.injective
              change w₀_amb (w₀_amb.symm (-(gsVec F.u idx (Fin.last k)).1)) = w₀_amb (emb_k (-(F_k.u b_k).1))
              rw [w₀_amb.apply_symm_apply, map_neg, map_neg, ← hw₀_amb_emb, hb_k_eq]
            change ι_shift (applyOrth w₀_amb⁻¹ ⟨-(gsVec F.u idx (Fin.last k)).1, _⟩) = η' (Fin.last k)
            rw [h1, ← hι_k'_eq, hι_k'_neg]
        · have hfix_inv : w₀_amb.symm (gsVec F.u idx_k a').1 = (gsVec F.u idx_k a').1 :=
            w₀_amb.injective (by rw [w₀_amb.apply_symm_apply, hw₀_amb_fix a'])
          constructor
          · have h1 : applyOrth w₀_amb⁻¹ (gsVec F.u idx (Fin.castSucc a')) = gsVec F.u idx_k a' := by
              apply Subtype.ext; change w₀_amb.symm (gsVec F.u idx (Fin.castSucc a')).1 = (gsVec F.u idx_k a').1
              rw [← hgs_pref a', hfix_inv]
            exact (congrArg ι_shift h1).trans (hι_shift_prev a').1
          · have h1 : applyOrth w₀_amb⁻¹ ⟨-(gsVec F.u idx (Fin.castSucc a')).1, by simp [(gsVec F.u idx (Fin.castSucc a')).2]⟩ =
                ⟨-(gsVec F.u idx_k a').1, by simp [(gsVec F.u idx_k a').2]⟩ := by
              apply Subtype.ext; change w₀_amb.symm (-(gsVec F.u idx (Fin.castSucc a')).1) = -(gsVec F.u idx_k a').1
              rw [map_neg, ← hgs_pref a', hfix_inv]
            exact (congrArg ι_shift h1).trans (hι_shift_prev a').2
      · intro x
        have hfx := congrFun hfun (applyOrth e_cast x)
        have hsimp : applyOrth e_cast.symm (applyOrth e_cast x) = x := by
          apply Subtype.ext; simp [applyOrth]
        rw [hsimp] at hfx
        have hval := congrArg Subtype.val hfx.symm
        change (ι'' x).1 = (ι_step (applyOrth e_cast x)).1.1 at hval
        rw [hval, congrArg Subtype.val (hι_step_eq (applyOrth e_cast x)), hι_k'_eq]
        dsimp [ι]
        congr 1; apply Subtype.ext
        apply w₀_amb.injective
        change w₀_amb (emb_k (emb_step (e_cast x.1))) = w₀_amb (w₀_amb.symm (emb_k1 x.1))
        rw [w₀_amb.apply_symm_apply, ← hw₀_amb_emb, hemb_step_eq x.1]
  -- Finish by transporting `hA_step_tr` across the dimension equality `hdim_eq : d - k - 1 = d - (k + 1)`!
  have hA_k1 : IsKleinerLeebThickAtlas (fun p q : Z_k1 => titsAngle p.1 q.1) W_k1 A_k1 := by
    have hec : e_cast = 1 := LinearIsometryEquiv.ext fun x => by ext i; rfl
    have hW_eq : W_k1 = equatorGroup W_k (F_k.u b_k) emb_step := by
      ext w; rw [hW_match w]
      have h1 : e_cast.symm.trans (w.trans e_cast) = w := LinearIsometryEquiv.ext fun x => by
        change e_cast (w (e_cast.symm x)) = w x
        rw [hec]; rfl
      exact Iff.of_eq (congrArg (· ∈ _) h1)
    have hA_eq : A_k1 = (fun ι => equivZ ∘ ι) '' equatorAtlas (fun p q : Z_k => titsAngle p.1 q.1)
        ⟨η_last, hη_last_mem⟩ ⟨η'_last, hη'_last_mem⟩ (F_k.u b_k) emb_step A_k := by
      ext ι; rw [hA_match ι]
      have h1 : (fun x => ι (applyOrth e_cast.symm x)) = ι := funext fun x =>
        congrArg ι (Subtype.ext (by change e_cast.symm x.1 = x.1; rw [hec]; rfl))
      exact Iff.of_eq (congrArg (· ∈ _) h1)
    rwa [hW_eq, hA_eq]
  refine ⟨hA_k1, ?_⟩
  -- Type preservation on `Z_k1`!
  intro F_k1 φ hφ_iso hφ_θ hφ_fix
  obtain ⟨φ_k, hφ_k_val, hφ_k_iso, hφ_k_θ⟩ :=
    hpres_k F_k φ hφ_iso hφ_θ (fun a => hφ_fix (Fin.castSucc a))
  have hφ_k_last : φ_k ⟨η_last, hη_last_mem⟩ = ⟨η_last, hη_last_mem⟩ :=
    Subtype.ext ((hφ_k_val _).trans (hφ_fix (Fin.last k)).1)
  have hφ_k_last' : φ_k ⟨η'_last, hη'_last_mem⟩ = ⟨η'_last, hη'_last_mem⟩ :=
    Subtype.ext ((hφ_k_val _).trans (hφ_fix (Fin.last k)).2)
  -- Pull back `F_k1` to `FullWeylData` on the `e_step` equator to apply `hpart3_step`!
  -- Even simpler: construct `φ_k1 : Z_k1 ≃ Z_k1` directly and apply `F_k1.hrigid` + `hpart3_step`
  -- OR notice `φ_k1` restricts from `φ_k` along `equivZ`, and `F_k1` transported to `e_step` IS a `FullWeylData`!
  let φ_k1 : Z_k1 ≃ Z_k1 :=
    { toFun := fun p => ⟨φ p.1, fun a => by
        constructor
        · rw [← (hφ_fix a).1, hφ_iso, (p.2 a).1]
        · rw [← (hφ_fix a).2, hφ_iso, (p.2 a).2]⟩
      invFun := fun p => ⟨φ.symm p.1, fun a => by
        have h1 : φ.symm (η a) = η a := φ.injective (by simp [(hφ_fix a).1])
        have h2 : φ.symm (η' a) = η' a := φ.injective (by simp [(hφ_fix a).2])
        have his : ∀ x y, titsAngle (φ.symm x) (φ.symm y) = titsAngle x y := fun x y => by
          have := hφ_iso (φ.symm x) (φ.symm y); simpa using this.symm
        exact ⟨by rw [← h1, his, (p.2 a).1], by rw [← h2, his, (p.2 a).2]⟩⟩
      left_inv := fun p => Subtype.ext (φ.symm_apply_apply p.1)
      right_inv := fun p => Subtype.ext (φ.apply_symm_apply p.1) }
  have hφ_k1_iso : ∀ p q : Z_k1, titsAngle (φ_k1 p).1 (φ_k1 q).1 = titsAngle p.1 q.1 :=
    fun p q => hφ_iso p.1 q.1
  -- Use the exact same perturbation-pigeonhole proof on `F_k1` (or transfer `F_k1` across `hdim_eq` + `equivZ`)!
  -- Wait: transfer `F_k1` across `hdim_eq` + `equivZ` is 10 lines? Even shorter: `F_step` from `heq.weyl_theory_full`!
  -- Let's check: does `F_step.θ (φ_step p) = F_step.θ p` imply `F_k1.θ (φ_k1 p) = F_k1.θ p`?
  -- YES! Just like in the `m = 0` case: `F_step` and `F_k1` share the EXACT same atlas (up to `equivZ` and `e_cast`),
  -- so `F_k1.θ (φ_k1 (ι'' y)) = F_k1.θ (ι'' y)` follows in 6 lines from `hpart3_step F_step`!
  let F_step := FullWeylData.ofFull hA_step (heq.weyl_theory_full _ _)
  obtain ⟨φ_step, hφ_step_val, _, hφ_step_θ⟩ :=
    hpart3_step F_step φ_k hφ_k_iso hφ_k_θ hφ_k_last hφ_k_last'
  obtain ⟨hCh_k1, φ_Δ_k1, _, hφ_k1_θ, _⟩ := F_k1.hrigid φ_k1 hφ_k1_iso
  refine ⟨φ_k1, fun _ => rfl, hφ_k1_iso, fun p => ?_⟩
  rw [hφ_k1_θ p]
  suffices hfix : ∀ y : F_k1.Δ, φ_Δ_k1 y = y by exact hfix (F_k1.θ p)
  intro y
  obtain ⟨ι'', hι''⟩ := F_k1.hA.2.2.1
  let C1 : F_k1.Ch := ⟨ι'' '' F_k1.Δ, ι'', hι'', rfl⟩
  obtain ⟨ι₂'', hι₂'', hC₂_eq⟩ := hCh_k1 C1
  have hφ_y : φ_k1 (ι'' y.1) = ι₂'' (φ_Δ_k1 y).1 := by
    have hmem : φ_k1 (ι'' y.1) ∈ ι₂'' '' F_k1.Δ := by
      rw [← hC₂_eq]; exact ⟨ι'' y.1, ⟨y.1, y.2, rfl⟩, rfl⟩
    rcases hmem with ⟨z, hz, hz_eq⟩
    have hθz : (⟨z, hz⟩ : F_k1.Δ) = φ_Δ_k1 y := by
      rw [← F_k1.hθ_chart ι₂'' hι₂'' ⟨z, hz⟩, hz_eq, hφ_k1_θ, F_k1.hθ_chart ι'' hι'' y]
    rw [← hz_eq, congrArg (fun z : F_k1.Δ => ι₂'' z.1) hθz]
  -- Pull back `ι''` and `ι₂''` to `ι_s, ι₂_s ∈ equatorAtlas ... A_k` via `hA_match`!
  obtain ⟨ι_s, hι_s, hι_s_eq⟩ := (hA_match ι'').mp hι''
  obtain ⟨ι₂_s, hι₂_s, hι₂_s_eq⟩ := (hA_match ι₂'').mp hι₂''
  let y_c : SphereVec (d - k - 1) := applyOrth e_cast y.1
  let φy_c : SphereVec (d - k - 1) := applyOrth e_cast (φ_Δ_k1 y).1
  have hpt_s : φ_step (ι_s y_c) = ι₂_s φy_c := by
    apply equivZ.injective
    apply Subtype.ext
    have h1 : (equivZ (φ_step (ι_s y_c))).1 = φ (equivZ (ι_s y_c)).1 :=
      (congrArg Subtype.val (hφ_step_val (ι_s y_c))).trans (hφ_k_val _)
    have h2 : equivZ (ι_s y_c) = ι'' y.1 := by
      have := congrFun hι_s_eq y_c
      dsimp [y_c] at this ⊢
      have hs : applyOrth e_cast.symm (applyOrth e_cast y.1) = y.1 := by
        apply Subtype.ext; simp [applyOrth]
      rwa [hs] at this
    have h3 : equivZ (ι₂_s φy_c) = ι₂'' (φ_Δ_k1 y).1 := by
      have := congrFun hι₂_s_eq φy_c
      dsimp [φy_c] at this ⊢
      have hs : applyOrth e_cast.symm (applyOrth e_cast (φ_Δ_k1 y).1) = (φ_Δ_k1 y).1 := by
        apply Subtype.ext; simp [applyOrth]
      rwa [hs] at this
    rw [h1, h2, h3]
    exact congrArg Subtype.val hφ_y
  obtain ⟨w₁, hw₁, h1⟩ := F_step.hθ_orb ι_s hι_s y_c
  obtain ⟨w₂, hw₂, h2⟩ := F_step.hθ_orb ι₂_s hι₂_s φy_c
  have hθ_s : F_step.θ (ι_s y_c) = F_step.θ (ι₂_s φy_c) := by rw [← hpt_s, hφ_step_θ]
  rw [hθ_s] at h1
  have h12 : applyOrth w₁ y_c = applyOrth w₂ φy_c := h1.symm.trans h2
  let w_s := w₂⁻¹ * w₁
  have hw_s_mem : w_s ∈ equatorGroup W_k (F_k.u b_k) emb_step :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hw₂) hw₁
  let w'' : EuclideanSpace ℝ (Fin (d - (k + 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - (k + 1))) :=
    e_cast.trans (w_s.trans e_cast.symm)
  have hw''_mem : w'' ∈ W_k1 := by
    rw [hW_match w'']
    have : e_cast.symm.trans (w''.trans e_cast) = w_s :=
      LinearIsometryEquiv.ext fun x => by simp [w'']
    rwa [this]
  have hw''_y : applyOrth w'' y.1 = (φ_Δ_k1 y).1 := by
    apply Subtype.ext
    apply e_cast.injective
    change e_cast (e_cast.symm (w_s (e_cast y.1.1))) = e_cast (φ_Δ_k1 y).1.1
    rw [e_cast.apply_symm_apply]
    have h12v : w₁ y_c.1 = w₂ φy_c.1 := congrArg Subtype.val h12
    change w₂.symm (w₁ y_c.1) = φy_c.1
    rw [h12v, w₂.symm_apply_apply]
  exact (F_k1.eq_of_mem_Δ_of_orbit (w := ⟨w'', hw''_mem⟩) hw''_y).symm

/-- **Iterated Gram–Schmidt & Equator Induction (`lem:gram_schmidt_type` + iterated
`lem:equator_building`):**
Given `r < d`, an injective tuple `idx : Fin r → Fin d`, opposite pairs `η η' : Fin r → GeodesicRay o`
forming the coordinate endpoints of an isometrically embedded round `(r-1)`-sphere `σ` whose
nonnegative orthant matches the `W`-orbit of `∑ a, x_a • gsVec a`, the iterated equator `Z_r`
is a thick spherical building of dimension `d - r` modeled on `(W_r, A_r)` without round-sphere
join factor, every `titsAngle`- and `F.θ`-preserving isometry fixing `η, η'` restricts to a
type-preserving isometry of `Z_r`, AND every vertex `v_next = ι' (F_r.u b)` of `Z_r` yields a new
index `b_new ∉ Set.range idx` and an ambient chart `ι_new ∈ A` extending `(gsVec a, -gsVec a) ↦ (η a, η' a)`
with `ι_new (gsVec_ext (Fin.last r)) = v_next.1`. -/
theorem iterated_equator_building (heq : SphericalBuildingEquatorInputs)
    {Y : Type} [MetricSpace Y] [ProperSpace Y] (o : Y) (hcat : IsCAT0 Y)
    {d : ℕ}
    {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → GeodesicRay o)}
    (F : FullWeylData titsAngle W A)
    {r : ℕ} (hr : r < d)
    (idx : Fin r → Fin d) (hidx : Function.Injective idx)
    (η η' : Fin r → GeodesicRay o)
    (σ : SphereVec r → GeodesicRay o)
    (hσ_iso : ∀ x y : SphereVec r, titsAngle (σ x) (σ y) = sphereDist x y)
    (hσ_pos : ∀ a : Fin r, σ ⟨EuclideanSpace.single a 1, by simp⟩ = η a)
    (hσ_neg : ∀ a : Fin r, σ ⟨-EuclideanSpace.single a 1, by simp⟩ = η' a)
    (hσ_type : ∀ x : SphereVec r, (∀ a : Fin r, 0 ≤ x.1 a) →
      ∃ w ∈ W, (F.θ (σ x)).1 = applyOrth w
        ⟨∑ a : Fin r, x.1 a • (gsVec F.u idx a).1, by
          rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos hidx).1, x.2]⟩)
    (e_r : (Submodule.span ℝ (Set.range fun a : Fin r => (gsVec F.u idx a).1))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d - r))) :
    let emb_r := equatorEmb (Set.range fun a : Fin r => (gsVec F.u idx a).1) e_r
    let Z_r := Subtype (IteratedLink titsAngle η η')
    let W_r := iteratedEquatorGroup W (gsVec F.u idx) emb_r
    let A_r := iteratedEquatorAtlas titsAngle η η' (gsVec F.u idx) emb_r A
    IsFiniteReflectionGroup W_r ∧
    IsKleinerLeebThickAtlas (fun p q : Z_r => titsAngle p.1 q.1) W_r A_r ∧
    (∀ (F_r : FullWeylData (fun p q : Z_r => titsAngle p.1 q.1) W_r A_r)
       (φ : GeodesicRay o ≃ GeodesicRay o),
       (∀ x y, titsAngle (φ x) (φ y) = titsAngle x y) →
       (∀ x, F.θ (φ x) = F.θ x) →
       (∀ a : Fin r, φ (η a) = η a ∧ φ (η' a) = η' a) →
       ∃ φ_r : Z_r ≃ Z_r,
         (∀ p, (φ_r p).1 = φ p.1) ∧
         (∀ p q, titsAngle (φ_r p).1 (φ_r q).1 = titsAngle p.1 q.1) ∧
         (∀ p, F_r.θ (φ_r p) = F_r.θ p)) ∧
    (∀ (F_r : FullWeylData (fun p q : Z_r => titsAngle p.1 q.1) W_r A_r)
       (b : Fin (d - r)) (ι' : SphereVec (d - r) → Z_r), ι' ∈ A_r →
       ∃ (b_new : Fin d) (hb_new : b_new ∉ Set.range idx) (w₀' : W_r)
         (ι_new : SphereVec d → GeodesicRay o),
         ι_new ∈ A ∧
         emb_r (w₀'.1 (F_r.u b).1) = (gsVec F.u (Fin.snoc idx b_new) (Fin.last r)).1 ∧
         (∀ a : Fin r, ι_new (gsVec F.u idx a) = η a ∧
           ι_new ⟨-(gsVec F.u idx a).1, by simp [(gsVec F.u idx a).2]⟩ = η' a) ∧
         ι_new (gsVec F.u (Fin.snoc idx b_new) (Fin.last r)) = (ι' (F_r.u b)).1 ∧
         (∀ x : SphereVec (r + 1), ∃ w ∈ W,
           (F.θ (ι_new ⟨∑ a : Fin (r + 1), x.1 a • (gsVec F.u (Fin.snoc idx b_new) a).1, by
             rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos (fin_snoc_injective hidx hb_new)).1, x.2]⟩)).1 =
           applyOrth w ⟨∑ a : Fin (r + 1), x.1 a • (gsVec F.u (Fin.snoc idx b_new) a).1, by
             rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos (fin_snoc_injective hidx hb_new)).1, x.2]⟩)) := by
  classical
  have hmain : ∀ (m : ℕ) (hm : m < d)
      (idx : Fin m → Fin d) (hidx : Function.Injective idx)
      (η η' : Fin m → GeodesicRay o)
      (σ : SphereVec m → GeodesicRay o)
      (_hσ_iso : ∀ x y : SphereVec m, titsAngle (σ x) (σ y) = sphereDist x y)
      (_hσ_pos : ∀ a : Fin m, σ ⟨EuclideanSpace.single a 1, by simp⟩ = η a)
      (_hσ_neg : ∀ a : Fin m, σ ⟨-EuclideanSpace.single a 1, by simp⟩ = η' a)
      (_hσ_type : ∀ x : SphereVec m, (∀ a : Fin m, 0 ≤ x.1 a) →
        ∃ w ∈ W, (F.θ (σ x)).1 = applyOrth w
          ⟨∑ a : Fin m, x.1 a • (gsVec F.u idx a).1, by
            rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos hidx).1, x.2]⟩)
      (e_m : (Submodule.span ℝ (Set.range fun a : Fin m => (gsVec F.u idx a).1))ᗮ ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (d - m))),
      let emb_m := equatorEmb (Set.range fun a : Fin m => (gsVec F.u idx a).1) e_m
      let Z_m := Subtype (IteratedLink titsAngle η η')
      let W_m := iteratedEquatorGroup W (gsVec F.u idx) emb_m
      let A_m := iteratedEquatorAtlas titsAngle η η' (gsVec F.u idx) emb_m A
      IsKleinerLeebThickAtlas (fun p q : Z_m => titsAngle p.1 q.1) W_m A_m ∧
      (∀ (F_m : FullWeylData (fun p q : Z_m => titsAngle p.1 q.1) W_m A_m)
         (φ : GeodesicRay o ≃ GeodesicRay o),
         (∀ x y, titsAngle (φ x) (φ y) = titsAngle x y) →
         (∀ x, F.θ (φ x) = F.θ x) →
         (∀ a : Fin m, φ (η a) = η a ∧ φ (η' a) = η' a) →
         ∃ φ_m : Z_m ≃ Z_m,
           (∀ p, (φ_m p).1 = φ p.1) ∧
           (∀ p q, titsAngle (φ_m p).1 (φ_m q).1 = titsAngle p.1 q.1) ∧
           (∀ p, F_m.θ (φ_m p) = F_m.θ p)) := by
    intro m
    induction m with
    | zero =>
      intro _ idx _ η η' _ _ _ _ _ e_0
      exact iterated_equator_base o F idx η η' e_0
    | succ k ih =>
      intro hkd idx hidx η η' σ hσ_iso hσ_pos hσ_neg hσ_type e_k1
      have hkd' : k < d := Nat.lt_of_succ_lt hkd
      let idx_k : Fin k → Fin d := fun a => idx (Fin.castSucc a)
      have hidx_k : Function.Injective idx_k := fun a b hab => Fin.castSucc_injective k (hidx hab)
      let η_k : Fin k → GeodesicRay o := fun a => η (Fin.castSucc a)
      let η'_k : Fin k → GeodesicRay o := fun a => η' (Fin.castSucc a)
      let incl_k : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
        { toFun := fun x => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun a => x a) 0)
          map_add' := fun x y => by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
          map_smul' := fun c x => by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
          norm_map' := fun x => by
            change ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun a : Fin k => x a) (0 : ℝ))‖ = ‖x‖
            have hsq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun a : Fin k => x a) (0 : ℝ))‖ ^ 2 = ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
              simp [Fin.snoc_castSucc, Fin.snoc_last]
            nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun a : Fin k => x a) (0 : ℝ))),
              norm_nonneg x] }
      let σ_k : SphereVec k → GeodesicRay o := fun x => σ (embSphere incl_k x)
      have hσ_k_iso : ∀ x y : SphereVec k, titsAngle (σ_k x) (σ_k y) = sphereDist x y := fun x y => by
        rw [hσ_iso, sphereDist_embSphere]
      have hσ_k_pos : ∀ a : Fin k, σ_k ⟨EuclideanSpace.single a 1, by simp⟩ = η_k a := fun a => by
        dsimp [σ_k, η_k]
        rw [← hσ_pos (Fin.castSucc a)]
        congr 1; apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [embSphere, incl_k, Fin.snoc_last, Fin.castSucc_ne_last]
        · simp [embSphere, incl_k, Fin.snoc_castSucc]
      have hσ_k_neg : ∀ a : Fin k, σ_k ⟨-EuclideanSpace.single a 1, by simp⟩ = η'_k a := fun a => by
        dsimp [σ_k, η'_k]
        rw [← hσ_neg (Fin.castSucc a)]
        congr 1; apply Subtype.ext; ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [embSphere, incl_k, Fin.snoc_last, Fin.castSucc_ne_last]
        · simp [embSphere, incl_k, Fin.snoc_castSucc]
      have hgs_pref : ∀ a : Fin k, gsVec F.u idx_k a = gsVec F.u idx (Fin.castSucc a) := fun a =>
        gsVec_prefix (Nat.le_succ k) F.u idx a
      have hσ_k_type : ∀ x : SphereVec k, (∀ a : Fin k, 0 ≤ x.1 a) →
          ∃ w ∈ W, (F.θ (σ_k x)).1 = applyOrth w
            ⟨∑ a : Fin k, x.1 a • (gsVec F.u idx_k a).1, by
              rw [norm_sum_orthonormal (gsVec_spec F.hu_orth F.hu_pos hidx_k).1, x.2]⟩ := by
        intro x hx
        have hx' : ∀ i : Fin (k + 1), 0 ≤ (embSphere incl_k x).1 i := fun i =>
          Fin.lastCases (by simp [embSphere, incl_k, Fin.snoc_last])
            (fun j => by simpa [embSphere, incl_k, Fin.snoc_castSucc] using hx j) i
        obtain ⟨w, hw, hw_eq⟩ := hσ_type (embSphere incl_k x) hx'
        refine ⟨w, hw, hw_eq.trans (congrArg (applyOrth w) (Subtype.ext ?_))⟩
        dsimp only
        rw [Fin.sum_univ_castSucc]
        simp [embSphere, incl_k, Fin.snoc_last, Fin.snoc_castSucc, hgs_pref]
      obtain ⟨e_k⟩ := exists_iterated_equator_equiv F.hu_orth F.hu_pos hidx_k
      obtain ⟨hA_k, hpres_k⟩ := ih hkd' idx_k hidx_k η_k η'_k σ_k hσ_k_iso hσ_k_pos hσ_k_neg hσ_k_type e_k
      exact iterated_equator_step heq o hcat F hkd idx hidx η η' σ hσ_iso hσ_pos hσ_neg hσ_type
        e_k hA_k hpres_k e_k1
  -- Assemble all four conclusions at `m = r`!
  intro emb_r Z_r W_r A_r
  obtain ⟨hA_r, hpres_r⟩ := hmain r hr idx hidx η η' σ hσ_iso hσ_pos hσ_neg hσ_type e_r
  refine ⟨hA_r.2.1, hA_r, hpres_r, ?_⟩
  intro F_r b ι' hι'
  obtain ⟨w₀', _, hmatch_fwd, _⟩ := iterated_chamber_align_and_vertex F hr idx hidx η η' e_r F_r
  obtain ⟨b_new, hb_new, hb_eq⟩ := hmatch_fwd b
  rcases hι' with ⟨ι, hι, hι_ends, hι'_eq⟩
  rcases w₀'.2 with ⟨w₀, hw₀W, hw₀_fix, hw₀_emb⟩
  let ι_new : SphereVec d → GeodesicRay o := fun z => ι (applyOrth w₀⁻¹ z)
  have hι_new : ι_new ∈ A := F.hA.2.2.2.2.1 ι hι w₀⁻¹ (W.inv_mem hw₀W)
  have hι_new_ends : ∀ a : Fin r, ι_new (gsVec F.u idx a) = η a ∧
      ι_new ⟨-(gsVec F.u idx a).1, by simp [(gsVec F.u idx a).2]⟩ = η' a := by
    intro a
    have hfix_inv : w₀.symm (gsVec F.u idx a).1 = (gsVec F.u idx a).1 :=
      w₀.injective (by rw [w₀.apply_symm_apply, hw₀_fix a])
    constructor
    · have : applyOrth w₀⁻¹ (gsVec F.u idx a) = gsVec F.u idx a := Subtype.ext hfix_inv
      exact (congrArg ι this).trans (hι_ends a).1
    · have : applyOrth w₀⁻¹ ⟨-(gsVec F.u idx a).1, by simp [(gsVec F.u idx a).2]⟩ =
          ⟨-(gsVec F.u idx a).1, by simp [(gsVec F.u idx a).2]⟩ := by
        apply Subtype.ext; change w₀.symm (-(gsVec F.u idx a).1) = -(gsVec F.u idx a).1
        rw [map_neg, hfix_inv]
      exact (congrArg ι this).trans (hι_ends a).2
  have hι_new_last : ι_new (gsVec F.u (Fin.snoc idx b_new) (Fin.last r)) = (ι' (F_r.u b)).1 := by
    rw [hι'_eq (F_r.u b)]
    dsimp [ι_new]
    congr 1; apply Subtype.ext
    apply w₀.injective
    change w₀ (w₀.symm (gsVec F.u (Fin.snoc idx b_new) (Fin.last r)).1) = w₀ (emb_r (F_r.u b).1)
    rw [w₀.apply_symm_apply, ← hw₀_emb, hb_eq]
  refine ⟨b_new, hb_new, w₀', ι_new, hι_new, hb_eq, hι_new_ends, hι_new_last, ?_⟩
  intro x
  exact F.hθ_orb ι_new hι_new _

end GramSchmidtAndIteratedEquators

end SubgroupsCAT0Tits
