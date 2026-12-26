-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.Data.Fintype.Order

/-!
# Coxeter Systems and Thick Weyl-Distance Buildings: Proofs of (B1)–(B5) and AB08 §2.3

From the three basic Weyl-distance building axioms `(WD1)–(WD3)` and thickness (`≥ 3` chambers
per panel), we prove from scratch:
- Symmetry `δ y x = (δ x y)⁻¹` and left-stepping axioms
- `(B1)`: Gallery length bound and subword characterization
- `(B2)`: Uniqueness of reduced galleries
- `(B3)`: Thickness step preserving `δ` on right descents
- The Exchange Condition for `(W, S)` (from `(B3)` + `(WD2)`)
- `AB08 §2.3`: Reduced words in parabolic subgroups `W_J`, minimal-length coset representatives,
  existence and uniqueness of longest elements `w_J` and `w₀`, and coset decomposition `w = u w_J`
- `(B4)` (Tits 1974 Prop. 3.30): Common opposite of any two chambers
- `(B5)`: Gate projection onto parabolic residues and common `w_J`-opposites inside residues
-/

@[expose] public section

namespace SubgroupsCAT0Tits.WeylBuilding

variable {B W C : Type*} [Group W] {M : CoxeterMatrix B}

/-- The three textbook axioms `(WD1)–(WD3)` for a Weyl-distance building `(C, δ)` of type `cs`
(Abramenko–Brown 2008, Definition 5.1). -/
class IsWeylBuilding (cs : CoxeterSystem M W) (δ : C → C → W) : Prop where
  dist_eq_one_iff : ∀ x y : C, δ x y = 1 ↔ x = y
  dist_step_right : ∀ {x y z : C} {i : B},
    δ y z = cs.simple i → δ x z = δ x y * cs.simple i ∨ δ x z = δ x y
  dist_step_right_of_not_isRightDescent : ∀ {x y z : C} {i : B},
    ¬ cs.IsRightDescent (δ x y) i → δ y z = cs.simple i → δ x z = δ x y * cs.simple i
  exists_step_right : ∀ (x y : C) (i : B),
    ∃ z : C, δ y z = cs.simple i ∧ δ x z = δ x y * cs.simple i

/-- A Weyl-distance building is thick if every `i`-panel contains at least 3 distinct chambers. -/
def IsThickWeylBuilding (cs : CoxeterSystem M W) (δ : C → C → W) : Prop :=
  ∀ (x : C) (i : B), ∃ y₁ y₂ : C,
    y₁ ≠ x ∧ y₂ ≠ x ∧ y₁ ≠ y₂ ∧ δ x y₁ = cs.simple i ∧ δ x y₂ = cs.simple i

/-- Two chambers are `i`-adjacent (allowing equality) if `δ x y ∈ {1, s_i}`. -/
def Adj (cs : CoxeterSystem M W) (δ : C → C → W) (i : B) (x y : C) : Prop :=
  δ x y = 1 ∨ δ x y = cs.simple i

/-- Strict `i`-adjacency: `δ x y = s_i`. -/
def StrictAdj (cs : CoxeterSystem M W) (δ : C → C → W) (i : B) (x y : C) : Prop :=
  δ x y = cs.simple i

/-- An explicit gallery chain of type `ω` from `x` to `y` (allowing stuttering). -/
def IsGalleryChain (cs : CoxeterSystem M W) (δ : C → C → W) :
    List B → C → C → List C → Prop
  | [], x, y, γ => x = y ∧ γ = [x]
  | i :: ω, x, z, γ =>
      ∃ y γ', Adj cs δ i x y ∧ IsGalleryChain cs δ ω y z γ' ∧ γ = x :: γ'

/-- `x` and `y` are joined by a gallery of type `ω`. -/
def IsGallery (cs : CoxeterSystem M W) (δ : C → C → W) (ω : List B) (x y : C) : Prop :=
  ∃ γ, IsGalleryChain cs δ ω x y γ

/-- A strict gallery chain (`δ x_r x_{r+1} = s_{ω_r}` at every step). -/
def IsStrictGallery (cs : CoxeterSystem M W) (δ : C → C → W) :
    List B → C → C → Prop
  | [], x, y => x = y
  | i :: ω, x, z => ∃ y, StrictAdj cs δ i x y ∧ IsStrictGallery cs δ ω y z

lemma isStrictGallery_append {cs : CoxeterSystem M W} {δ : C → C → W}
    {ω₁ ω₂ : List B} {x y z : C}
    (h₁ : IsStrictGallery cs δ ω₁ x y) (h₂ : IsStrictGallery cs δ ω₂ y z) :
    IsStrictGallery cs δ (ω₁ ++ ω₂) x z := by
  induction ω₁ generalizing x with
  | nil => simpa [IsStrictGallery] using h₁ ▸ h₂
  | cons i ω ih =>
    rcases h₁ with ⟨u, hxu, huy⟩
    exact ⟨u, hxu, ih huy⟩

lemma isStrictGallery_to_isGalleryChain {cs : CoxeterSystem M W} {δ : C → C → W}
    {ω : List B} {x y : C} (hs : IsStrictGallery cs δ ω x y) :
    ∃ γ, IsGalleryChain cs δ ω x y γ := by
  induction ω generalizing x with
  | nil => exact ⟨[x], hs, rfl⟩
  | cons i ω' ih =>
    rcases hs with ⟨u, hxu, huy⟩
    obtain ⟨γ', hγ'⟩ := ih huy
    exact ⟨x :: γ', u, γ', Or.inr hxu, hγ', rfl⟩

section BasicWeyl

variable (cs : CoxeterSystem M W) (δ : C → C → W) [IsWeylBuilding cs δ]
include cs

lemma dist_self (x : C) : δ x x = 1 :=
  (IsWeylBuilding.dist_eq_one_iff (cs := cs) (δ := δ) x x).mpr rfl

lemma dist_ne_one_of_ne {x y : C} (h : x ≠ y) : δ x y ≠ 1 :=
  fun h1 => h ((IsWeylBuilding.dist_eq_one_iff (cs := cs) (δ := δ) x y).mp h1)

lemma eq_of_dist_eq_one {x y : C} (h : δ x y = 1) : x = y :=
  (IsWeylBuilding.dist_eq_one_iff (cs := cs) (δ := δ) x y).mp h

omit [IsWeylBuilding cs δ] in
lemma simple_ne_one (i : B) : cs.simple i ≠ 1 := by
  intro h
  have h1 := cs.length_simple i
  rw [h, cs.length_one] at h1
  omega

lemma dist_symm_simple {x y : C} {i : B} (h : δ x y = cs.simple i) :
    δ y x = cs.simple i := by
  have h1 := IsWeylBuilding.dist_step_right (cs := cs) (δ := δ) (x := y) h
  rw [dist_self cs δ y] at h1
  rcases h1 with h1 | h1
  · have := congrArg (· * cs.simple i) h1
    simpa [mul_assoc] using this.symm
  · exfalso
    have hxy : y = x := eq_of_dist_eq_one cs δ h1.symm
    subst hxy
    rw [dist_self cs δ y] at h
    exact simple_ne_one cs i h.symm

lemma isStrictGallery_reverse {ω : List B} {x y : C}
    (h : IsStrictGallery cs δ ω x y) :
    IsStrictGallery cs δ ω.reverse y x := by
  induction ω generalizing x with
  | nil => simpa [IsStrictGallery] using h.symm
  | cons i ω ih =>
    rcases h with ⟨u, hxu, huy⟩
    rw [List.reverse_cons]
    exact isStrictGallery_append (ih huy) ⟨x, dist_symm_simple cs δ hxu, rfl⟩

lemma dist_eq_wordProd_of_isStrictGallery_of_isReduced {ω : List B} {x y : C}
    (hred : cs.IsReduced ω) (hgal : IsStrictGallery cs δ ω x y) :
    δ x y = cs.wordProd ω := by
  induction ω using List.reverseRecOn generalizing y with
  | nil =>
    rw [IsStrictGallery] at hgal
    subst hgal
    simp [dist_self cs δ]
  | append_singleton ω i ih =>
    have hsplit : ∃ z, IsStrictGallery cs δ ω x z ∧ StrictAdj cs δ i z y := by
      clear hred ih
      induction ω generalizing x with
      | nil =>
        rcases hgal with ⟨u, hxu, huy⟩
        rw [IsStrictGallery] at huy
        subst huy
        exact ⟨x, rfl, hxu⟩
      | cons j ω' ih' =>
        rcases hgal with ⟨u, hxu, huy⟩
        obtain ⟨z, huz, hzy⟩ := ih' huy
        exact ⟨z, ⟨u, hxu, huz⟩, hzy⟩
    rcases hsplit with ⟨z, hxz, hzy⟩
    have hred' : cs.IsReduced ω := by
      have := hred.take ω.length
      simpa using this
    have hdz : δ x z = cs.wordProd ω := ih hred' hxz
    have hnot : ¬ cs.IsRightDescent (δ x z) i := by
      rw [hdz, cs.not_isRightDescent_iff]
      have hlen : cs.length (cs.wordProd ω * cs.simple i) = ω.length + 1 := by
        simpa [CoxeterSystem.IsReduced, cs.wordProd_append] using hred
      rw [hlen, hred'.eq]
    rw [IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnot hzy,
      hdz, cs.wordProd_append, cs.wordProd_singleton]

lemma exists_isStrictGallery_of_isReduced {ω : List B} {x y : C}
    (hred : cs.IsReduced ω) (hdist : δ x y = cs.wordProd ω) :
    IsStrictGallery cs δ ω x y := by
  induction ω using List.reverseRecOn generalizing y with
  | nil =>
    rw [cs.wordProd_nil] at hdist
    exact eq_of_dist_eq_one cs δ hdist
  | append_singleton ω i ih =>
    have hred' : cs.IsReduced ω := by
      have := hred.take ω.length
      simpa using this
    obtain ⟨z, hyz, hxz⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x y i
    have hxz' : δ x z = cs.wordProd ω := by
      rw [hxz, hdist, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    have hgal' := ih hred' hxz'
    exact isStrictGallery_append hgal' ⟨y, dist_symm_simple cs δ hyz, rfl⟩

/-- Symmetry of Weyl distance: `δ y x = (δ x y)⁻¹`. -/
lemma dist_symm (x y : C) : δ y x = (δ x y)⁻¹ := by
  obtain ⟨ω, hred, hω⟩ := cs.exists_isReduced (δ x y)
  have hgal := exists_isStrictGallery_of_isReduced cs δ hred hω
  have hrev := isStrictGallery_reverse cs δ hgal
  have hred_rev : cs.IsReduced ω.reverse := hred.reverse
  rw [dist_eq_wordProd_of_isStrictGallery_of_isReduced cs δ hred_rev hrev,
    cs.wordProd_reverse, ← hω]

lemma length_dist_symm (x y : C) : cs.length (δ y x) = cs.length (δ x y) := by
  rw [dist_symm cs δ x y, cs.length_inv]

lemma dist_step_left {x y z : C} {i : B} (h : δ x y = cs.simple i) :
    δ x z = cs.simple i * δ y z ∨ δ x z = δ y z := by
  have h1 := IsWeylBuilding.dist_step_right (cs := cs) (δ := δ) (x := z) (dist_symm_simple cs δ h)
  rcases h1 with h1 | h1
  · left
    have h2 := congrArg Inv.inv h1
    rw [dist_symm cs δ x z, dist_symm cs δ y z, mul_inv_rev, cs.inv_simple, inv_inv, inv_inv] at h2
    exact h2
  · right
    have h2 := congrArg Inv.inv h1
    rw [dist_symm cs δ x z, dist_symm cs δ y z, inv_inv, inv_inv] at h2
    exact h2

lemma dist_step_left_of_not_isLeftDescent {x y z : C} {i : B}
    (hnot : ¬ cs.IsLeftDescent (δ y z) i) (h : δ x y = cs.simple i) :
    δ x z = cs.simple i * δ y z := by
  have hnotR : ¬ cs.IsRightDescent (δ z y) i := by
    rw [dist_symm cs δ y z, cs.isRightDescent_inv_iff]; exact hnot
  have h1 := IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) (δ := δ)
    hnotR (dist_symm_simple cs δ h)
  have h2 := congrArg Inv.inv h1
  rw [dist_symm cs δ x z, dist_symm cs δ y z, mul_inv_rev, cs.inv_simple, inv_inv, inv_inv] at h2
  exact h2

lemma exists_chamber_with_dist (x : C) (w : W) : ∃ y : C, δ x y = w := by
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced w
  induction ω using List.reverseRecOn with
  | nil => exact ⟨x, dist_self cs δ x⟩
  | append_singleton ω i ih =>
    have hred' : cs.IsReduced ω := by simpa using hred.take ω.length
    obtain ⟨z, hxz⟩ := ih hred'
    obtain ⟨y, _, hxy⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x z i
    exact ⟨y, by rw [hxy, hxz, cs.wordProd_append, cs.wordProd_singleton]⟩

/-- `(B1)`: If `x` and `y` are joined by a gallery of type `ω`, then `δ x y` is the product of
a sublist of `ω`. -/
lemma exists_sublist_wordProd_of_isGalleryChain {ω : List B} {x y : C} {γ : List C}
    (h : IsGalleryChain cs δ ω x y γ) :
    ∃ ω' : List B, ω'.Sublist ω ∧ δ x y = cs.wordProd ω' := by
  induction ω generalizing x γ with
  | nil =>
    rcases h with ⟨rfl, _⟩
    exact ⟨[], List.Sublist.slnil, by simp [dist_self cs δ]⟩
  | cons i ω ih =>
    rcases h with ⟨u, γ', hxu, huy, _⟩
    obtain ⟨ω', hsub, hu⟩ := ih huy
    rcases hxu with h1 | hsi
    · have := eq_of_dist_eq_one cs δ h1; subst this
      exact ⟨ω', List.Sublist.cons i hsub, hu⟩
    · rcases dist_step_left cs δ (z := y) hsi with hmul | hsame
      · exact ⟨i :: ω', List.Sublist.cons_cons i hsub, by rw [hmul, hu, cs.wordProd_cons]⟩
      · exact ⟨ω', List.Sublist.cons i hsub, by rw [hsame, hu]⟩

/-- `(B1)` length bound and equality case. -/
lemma length_dist_le_of_isGallery {ω : List B} {x y : C}
    (h : IsGallery cs δ ω x y) : cs.length (δ x y) ≤ ω.length := by
  rcases h with ⟨γ, hγ⟩
  obtain ⟨ω', hsub, hdist⟩ := exists_sublist_wordProd_of_isGalleryChain cs δ hγ
  rw [hdist]
  exact (cs.length_wordProd_le ω').trans hsub.length_le

lemma dist_eq_wordProd_of_isGallery_of_length_eq {ω : List B} {x y : C}
    (h : IsGallery cs δ ω x y) (hlen : cs.length (δ x y) = ω.length) :
    δ x y = cs.wordProd ω := by
  rcases h with ⟨γ, hγ⟩
  obtain ⟨ω', hsub, hdist⟩ := exists_sublist_wordProd_of_isGalleryChain cs δ hγ
  have hle : ω.length ≤ ω'.length := by
    calc ω.length = cs.length (δ x y) := hlen.symm
      _ = cs.length (cs.wordProd ω') := by rw [hdist]
      _ ≤ ω'.length := cs.length_wordProd_le ω'
  have heq : ω' = ω := hsub.eq_of_length (le_antisymm hsub.length_le hle)
  rw [hdist, heq]

/-- Triangle inequality for chamber distance `cs.length (δ x z)`. -/
lemma length_dist_triangle (x y z : C) :
    cs.length (δ x z) ≤ cs.length (δ x y) + cs.length (δ y z) := by
  obtain ⟨ω₁, hred₁, h₁⟩ := cs.exists_isReduced (δ x y)
  obtain ⟨ω₂, hred₂, h₂⟩ := cs.exists_isReduced (δ y z)
  have hg₁ := exists_isStrictGallery_of_isReduced cs δ hred₁ h₁
  have hg₂ := exists_isStrictGallery_of_isReduced cs δ hred₂ h₂
  have hg : IsGallery cs δ (ω₁ ++ ω₂) x z :=
    isStrictGallery_to_isGalleryChain (isStrictGallery_append hg₁ hg₂)
  calc cs.length (δ x z) ≤ (ω₁ ++ ω₂).length := length_dist_le_of_isGallery cs δ hg
    _ = ω₁.length + ω₂.length := List.length_append
    _ = cs.length (δ x y) + cs.length (δ y z) := by rw [h₁, h₂, hred₁.eq, hred₂.eq]

/-- Multiplicativity of Weyl distance when lengths add. -/
lemma dist_mul_of_length_add {x y z : C}
    (hadd : cs.length (δ x y * δ y z) = cs.length (δ x y) + cs.length (δ y z)) :
    δ x z = δ x y * δ y z := by
  obtain ⟨ω₂, hred₂, h₂⟩ := cs.exists_isReduced (δ y z)
  have hg₂ := exists_isStrictGallery_of_isReduced cs δ hred₂ h₂
  suffices h : ∀ (ω : List B) (a b : C),
      cs.IsReduced ω → IsStrictGallery cs δ ω a b →
      cs.length (δ x a * cs.wordProd ω) = cs.length (δ x a) + ω.length →
      δ x b = δ x a * cs.wordProd ω by
    rw [h₂]
    refine h ω₂ y z hred₂ hg₂ ?_
    rw [← h₂, hadd, h₂, hred₂.eq]
  intro ω a b hred hg hlen
  induction ω generalizing a with
  | nil =>
    rw [IsStrictGallery] at hg; subst hg; simp
  | cons i ω' ih =>
    rcases hg with ⟨u, hau, hub⟩
    have hred' : cs.IsReduced ω' := by simpa using hred.drop 1
    have hnot : ¬ cs.IsRightDescent (δ x a) i := by
      intro hdesc
      have h1 : cs.length (δ x a * cs.simple i) + 1 = cs.length (δ x a) :=
        cs.isRightDescent_iff.mp hdesc
      have h2 : cs.length (δ x a * cs.wordProd (i :: ω')) ≤
          cs.length (δ x a * cs.simple i) + cs.length (cs.wordProd ω') := by
        rw [cs.wordProd_cons, ← mul_assoc]; exact cs.length_mul_le _ _
      have h3 := cs.length_wordProd_le ω'
      simp only [List.length_cons] at hlen
      omega
    have hxu : δ x u = δ x a * cs.simple i :=
      IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnot hau
    have hlen_u : cs.length (δ x u) = cs.length (δ x a) + 1 := by
      rw [hxu]; exact cs.not_isRightDescent_iff.mp hnot
    have hlen' : cs.length (δ x u * cs.wordProd ω') = cs.length (δ x u) + ω'.length := by
      rw [hlen_u, hxu, mul_assoc, ← cs.wordProd_cons, hlen, List.length_cons]
      omega
    rw [ih u hred' hub hlen', hxu, mul_assoc, cs.wordProd_cons]

/-- `(B2)`: Uniqueness of a gallery chain of reduced type from `x` to `y`. -/
lemma isGalleryChain_unique_of_isReduced {ω : List B} {x y : C} {γ₁ γ₂ : List C}
    (hred : cs.IsReduced ω) (hdist : δ x y = cs.wordProd ω)
    (h₁ : IsGalleryChain cs δ ω x y γ₁) (h₂ : IsGalleryChain cs δ ω x y γ₂) :
    γ₁ = γ₂ := by
  induction ω generalizing x γ₁ γ₂ with
  | nil =>
    rcases h₁ with ⟨_, rfl⟩
    rcases h₂ with ⟨_, rfl⟩
    rfl
  | cons i ω ih =>
    rcases h₁ with ⟨u₁, γ₁', hxu₁, hu₁y, rfl⟩
    rcases h₂ with ⟨u₂, γ₂', hxu₂, hu₂y, rfl⟩
    have hred' : cs.IsReduced ω := by simpa using hred.drop 1
    have hlen_xy : cs.length (δ x y) = ω.length + 1 := by
      rw [hdist, hred.eq, List.length_cons]
    have hlen_u₁ : cs.length (δ u₁ y) ≤ ω.length := length_dist_le_of_isGallery cs δ ⟨γ₁', hu₁y⟩
    have hlen_u₂ : cs.length (δ u₂ y) ≤ ω.length := length_dist_le_of_isGallery cs δ ⟨γ₂', hu₂y⟩
    have hstrict₁ : δ x u₁ = cs.simple i := by
      rcases hxu₁ with h1 | hsi
      · exfalso; have := eq_of_dist_eq_one cs δ h1; subst this; omega
      · exact hsi
    have hstrict₂ : δ x u₂ = cs.simple i := by
      rcases hxu₂ with h1 | hsi
      · exfalso; have := eq_of_dist_eq_one cs δ h1; subst this; omega
      · exact hsi
    have hdu₁ : δ u₁ y = cs.wordProd ω := by
      have htri : cs.length (δ x y) ≤ 1 + cs.length (δ u₁ y) := by
        have := length_dist_triangle cs δ x u₁ y
        rwa [hstrict₁, cs.length_simple] at this
      exact dist_eq_wordProd_of_isGallery_of_length_eq cs δ ⟨γ₁', hu₁y⟩ (by omega)
    have hdu₂ : δ u₂ y = cs.wordProd ω := by
      have htri : cs.length (δ x y) ≤ 1 + cs.length (δ u₂ y) := by
        have := length_dist_triangle cs δ x u₂ y
        rwa [hstrict₂, cs.length_simple] at this
      exact dist_eq_wordProd_of_isGallery_of_length_eq cs δ ⟨γ₂', hu₂y⟩ (by omega)
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      have h12 : δ u₁ u₂ = cs.simple i := by
        have hstep := IsWeylBuilding.dist_step_right (cs := cs) (δ := δ) (x := u₁) hstrict₂
        rw [dist_symm_simple cs δ hstrict₁, cs.simple_mul_simple_self] at hstep
        rcases hstep with h1 | hsi
        · exfalso; exact hne (eq_of_dist_eq_one cs δ h1)
        · exact hsi
      have hnotL : ¬ cs.IsLeftDescent (δ u₂ y) i := by
        rw [hdu₂, cs.not_isLeftDescent_iff, ← cs.wordProd_cons, hred.eq, hred'.eq,
          List.length_cons]
      have hcontr := dist_step_left_of_not_isLeftDescent cs δ hnotL h12
      rw [hdu₁, hdu₂] at hcontr
      have : cs.simple i = 1 := mul_right_cancel (b := cs.wordProd ω) (by simpa using hcontr.symm)
      exact simple_ne_one cs i this
    subst hu_eq
    congr 1
    exact ih hred' hdu₁ hu₁y hu₂y

/-- Corollary of `(B2)` for Proposition 3.5 Step 2: if lengths add `ℓ(w * v) = ℓ(w) + ℓ(v)`
and two chambers `F, E'` both lie at distance `w` from `D` and `v` to `C₀`, then `E' = F`. -/
lemma eq_of_dist_split {D C₀ F E' : C} {w v : W}
    (hadd : cs.length (w * v) = cs.length w + cs.length v)
    (hDF : δ D F = w) (hFC : δ F C₀ = v)
    (hDE : δ D E' = w) (hEC : δ E' C₀ = v) : E' = F := by
  obtain ⟨ω₁, hred₁, h₁⟩ := cs.exists_isReduced w
  obtain ⟨ω₂, hred₂, h₂⟩ := cs.exists_isReduced v
  have hred : cs.IsReduced (ω₁ ++ ω₂) := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, ← h₁, ← h₂, hadd, List.length_append,
      h₁, h₂, hred₁.eq, hred₂.eq]
  have appendChain : ∀ {ω₁ ω₂ : List B} {a b c : C} {γ₁ γ₂ : List C},
      IsGalleryChain cs δ ω₁ a b γ₁ → IsGalleryChain cs δ ω₂ b c γ₂ →
      ∃ γ, IsGalleryChain cs δ (ω₁ ++ ω₂) a c γ ∧ γ[ω₁.length]? = some b := by
    intro ω₁ ω₂ a b c γ₁ γ₂ hc₁ hc₂
    induction ω₁ generalizing a γ₁ with
    | nil =>
      rcases hc₁ with ⟨rfl, _⟩
      refine ⟨γ₂, hc₂, ?_⟩
      cases ω₂ with
      | nil => rcases hc₂ with ⟨_, rfl⟩; rfl
      | cons j ω₂' => rcases hc₂ with ⟨_, _, _, _, rfl⟩; rfl
    | cons i ω₁' ih =>
      rcases hc₁ with ⟨u, γ₁', hau, hu, _⟩
      obtain ⟨γ, hγ, hget⟩ := ih hu
      exact ⟨a :: γ, ⟨u, γ, hau, hγ, rfl⟩, by simpa using hget⟩
  obtain ⟨γF₁, hγF₁⟩ := isStrictGallery_to_isGalleryChain
    (exists_isStrictGallery_of_isReduced cs δ hred₁ (hDF.trans h₁))
  obtain ⟨γF₂, hγF₂⟩ := isStrictGallery_to_isGalleryChain
    (exists_isStrictGallery_of_isReduced cs δ hred₂ (hFC.trans h₂))
  obtain ⟨γE₁, hγE₁⟩ := isStrictGallery_to_isGalleryChain
    (exists_isStrictGallery_of_isReduced cs δ hred₁ (hDE.trans h₁))
  obtain ⟨γE₂, hγE₂⟩ := isStrictGallery_to_isGalleryChain
    (exists_isStrictGallery_of_isReduced cs δ hred₂ (hEC.trans h₂))
  obtain ⟨γF, hγF, hgetF⟩ := appendChain hγF₁ hγF₂
  obtain ⟨γE, hγE, hgetE⟩ := appendChain hγE₁ hγE₂
  have hDC : δ D C₀ = cs.wordProd (ω₁ ++ ω₂) := by
    rw [cs.wordProd_append, ← h₁, ← h₂, ← hDF, ← hFC]
    exact dist_mul_of_length_add cs δ (by rwa [hDF, hFC])
  have hγ_eq := isGalleryChain_unique_of_isReduced cs δ hred hDC hγE hγF
  rw [hγ_eq] at hgetE
  exact Option.some.inj (hgetE.symm.trans hgetF)

/-- `(B3)` (thickness): If `i` is a right descent of `δ x y`, then in a thick Weyl building there
exists `y' ≠ y` with `δ y y' = s_i` and `δ x y' = δ x y`. -/
lemma exists_strictAdj_same_dist_of_isRightDescent
    (hthick : IsThickWeylBuilding cs δ) {x y : C} {i : B}
    (hdesc : cs.IsRightDescent (δ x y) i) :
    ∃ y' : C, y' ≠ y ∧ δ y y' = cs.simple i ∧ δ x y' = δ x y := by
  obtain ⟨y₁, y₂, h1ne, h2ne, h12ne, hy1, hy2⟩ := hthick y i
  rcases IsWeylBuilding.dist_step_right (cs := cs) (δ := δ) (x := x) hy1 with h1mul | h1eq
  · rcases IsWeylBuilding.dist_step_right (cs := cs) (δ := δ) (x := x) hy2 with h2mul | h2eq
    · exfalso
      have h12 : δ y₁ y₂ = cs.simple i := by
        have hs := IsWeylBuilding.dist_step_right (cs := cs) (δ := δ) (x := y₁) hy2
        rw [dist_symm_simple cs δ hy1, cs.simple_mul_simple_self] at hs
        rcases hs with h1 | hsi
        · exact absurd (eq_of_dist_eq_one cs δ h1) h12ne
        · exact hsi
      have hnot : ¬ cs.IsRightDescent (δ x y₁) i := by
        rw [h1mul]
        exact cs.isRightDescent_iff_not_isRightDescent_mul.mp hdesc
      have hcontr := IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnot h12
      rw [h1mul, h2mul, mul_assoc, cs.simple_mul_simple_self, mul_one] at hcontr
      have : cs.simple i = 1 := mul_left_cancel (a := δ x y) (by simpa using hcontr)
      exact simple_ne_one cs i this
    · exact ⟨y₂, h2ne, hy2, h2eq⟩
  · exact ⟨y₁, h1ne, hy1, h1eq⟩

/-- **The Exchange Condition** for any Coxeter system carrying a nonempty thick Weyl building,
proved directly from `(WD1)–(WD3)` and `(B3)`. -/
lemma exchange_condition (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {ω : List B} (hred : cs.IsReduced ω) {j : B}
    (hdesc : cs.IsRightDescent (cs.wordProd ω) j) :
    ∃ m < ω.length, cs.wordProd ω * cs.simple j = cs.wordProd (ω.eraseIdx m) := by
  have hP0 : cs.IsRightDescent (cs.wordProd (ω.drop 0)) j := by simpa using hdesc
  have hPn : ¬ cs.IsRightDescent (cs.wordProd (ω.drop ω.length)) j := by
    simp [cs.not_isRightDescent_one]
  have hex : ∃ m < ω.length,
      cs.IsRightDescent (cs.wordProd (ω.drop m)) j ∧
      ¬ cs.IsRightDescent (cs.wordProd (ω.drop (m + 1))) j := by
    suffices h : ∀ k ≤ ω.length,
        ¬ cs.IsRightDescent (cs.wordProd (ω.drop k)) j →
        ∃ m < k, cs.IsRightDescent (cs.wordProd (ω.drop m)) j ∧
          ¬ cs.IsRightDescent (cs.wordProd (ω.drop (m + 1))) j by
      exact h ω.length le_rfl hPn
    intro k hk hnotk
    induction k with
    | zero => exact absurd hP0 hnotk
    | succ k' ih =>
      by_cases hk' : cs.IsRightDescent (cs.wordProd (ω.drop k')) j
      · exact ⟨k', Nat.lt_succ_self k', hk', hnotk⟩
      · obtain ⟨m, hm, h1, h2⟩ := ih (Nat.le_of_succ_le hk) hk'
        exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self k'), h1, h2⟩
  rcases hex with ⟨m, hm, hdesc_m, hnot_m1⟩
  let i := ω[m]
  have hdrop : ω.drop m = i :: ω.drop (m + 1) := List.drop_eq_getElem_cons hm
  let v_m1 := cs.wordProd (ω.drop (m + 1))
  let v_m := cs.wordProd (ω.drop m)
  have hvm_eq : v_m = cs.simple i * v_m1 := by
    dsimp [v_m, v_m1]; rw [hdrop, cs.wordProd_cons]
  have hred_m : cs.IsReduced (ω.drop m) := hred.drop m
  have hred_m1 : cs.IsReduced (ω.drop (m + 1)) := hred.drop (m + 1)
  obtain ⟨x_m⟩ := ‹Nonempty C›
  obtain ⟨x_m1, hxm_m1⟩ := exists_chamber_with_dist cs δ x_m (cs.simple i)
  obtain ⟨x_k, hxm1_k⟩ := exists_chamber_with_dist cs δ x_m1 v_m1
  have hnotL : ¬ cs.IsLeftDescent v_m1 i := by
    rw [cs.not_isLeftDescent_iff, ← hvm_eq]
    have h1 := hred_m.eq
    have h2 := hred_m1.eq
    dsimp [v_m, v_m1]
    rw [h1, h2, hdrop, List.length_cons]
  have hxm_k : δ x_m x_k = v_m := by
    rw [hvm_eq, ← hxm1_k]
    exact dist_step_left_of_not_isLeftDescent cs δ (hxm1_k.symm ▸ hnotL) hxm_m1
  have hdesc_xm_k : cs.IsRightDescent (δ x_m x_k) j := by
    rw [hxm_k]; exact hdesc_m
  obtain ⟨z, _, hkz, hmz⟩ := exists_strictAdj_same_dist_of_isRightDescent cs δ hthick hdesc_xm_k
  have hnot_xm1_k : ¬ cs.IsRightDescent (δ x_m1 x_k) j := by
    rw [hxm1_k]; exact hnot_m1
  have hm1z : δ x_m1 z = v_m1 * cs.simple j := by
    rw [← hxm1_k]
    exact IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnot_xm1_k hkz
  have hstep := dist_step_left cs δ (z := z) hxm_m1
  rw [hmz, hxm_k, hm1z] at hstep
  have hvm_mul : v_m = v_m1 * cs.simple j := by
    rcases hstep with hmul | hsame
    · exfalso
      rw [← mul_assoc, ← hvm_eq] at hmul
      have : cs.simple j = 1 := mul_left_cancel (a := v_m) (by simpa using hmul.symm)
      exact simple_ne_one cs j this
    · exact hsame
  have hvm_sj : v_m * cs.simple j = v_m1 := by
    rw [hvm_mul, mul_assoc, cs.simple_mul_simple_self, mul_one]
  refine ⟨m, hm, ?_⟩
  have htake_drop : ω = ω.take m ++ ω.drop m := (List.take_append_drop m ω).symm
  have herase : ω.eraseIdx m = ω.take m ++ ω.drop (m + 1) := List.eraseIdx_eq_take_drop_succ ω m
  conv_lhs => rw [htake_drop]
  rw [herase, cs.wordProd_append, cs.wordProd_append, mul_assoc]
  exact congrArg (cs.wordProd (ω.take m) * ·) hvm_sj

section FiniteParabolic

open Classical in

/-- The parabolic subgroup `W_J` generated by `{cs.simple i | i ∈ J}`. -/
def parabolic (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

omit [IsWeylBuilding cs δ] in
lemma wordProd_mem_parabolic {J : Set B} {ω : List B} (hJ : ∀ i ∈ ω, i ∈ J) :
    cs.wordProd ω ∈ parabolic cs J := by
  induction ω with
  | nil => simp [parabolic]
  | cons i ω' ih =>
    rw [cs.wordProd_cons]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, hJ i (by simp), rfl⟩)
      (ih fun k hk => hJ k (by simp [hk]))

/-- Every element of `W_J` has a reduced word using only letters from `J`. -/
lemma exists_isReduced_in_J_of_mem_parabolic (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {J : Set B} {w : W} (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w := by
  classical
  have hex_list : ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w := by
    refine Subgroup.closure_induction
      (p := fun x _ => ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = x)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨[i], by simpa using hi, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro x y _ _ ⟨ω₁, h₁, rfl⟩ ⟨ω₂, h₂, rfl⟩
      exact ⟨ω₁ ++ ω₂, fun i hi => (List.mem_append.mp hi).elim (h₁ i) (h₂ i),
        cs.wordProd_append ω₁ ω₂⟩
    · rintro x _ ⟨ω, hω, rfl⟩
      exact ⟨ω.reverse, fun i hi => hω i (List.mem_reverse.mp hi), cs.wordProd_reverse ω⟩
  let P : ℕ → Prop := fun n => ∃ ω : List B, ω.length = n ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w
  have hexN : ∃ n, P n := by
    rcases hex_list with ⟨ω, hJ, hprod⟩; exact ⟨ω.length, ω, rfl, hJ, hprod⟩
  let n₀ := Nat.find hexN
  obtain ⟨ω, hlen, hJ, hprod⟩ := Nat.find_spec hexN
  refine ⟨ω, ?_, hJ, hprod⟩
  by_contra hnotred
  have hfirst : ∃ k < ω.length, cs.IsReduced (ω.take k) ∧ ¬ cs.IsReduced (ω.take (k + 1)) := by
    suffices h : ∀ m ≤ ω.length, ¬ cs.IsReduced (ω.take m) →
        ∃ k < m, cs.IsReduced (ω.take k) ∧ ¬ cs.IsReduced (ω.take (k + 1)) by
      exact h ω.length le_rfl (by simpa using hnotred)
    intro m hm hnm
    induction m with
    | zero => exact absurd (by simp [CoxeterSystem.IsReduced]) hnm
    | succ m' ih =>
      by_cases hr : cs.IsReduced (ω.take m')
      · exact ⟨m', Nat.lt_succ_self m', hr, hnm⟩
      · obtain ⟨k, hk, h1, h2⟩ := ih (Nat.le_of_succ_le hm) hr
        exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self m'), h1, h2⟩
  rcases hfirst with ⟨k, hk, hred_k, hnot_k1⟩
  have htake_k1 : ω.take (k + 1) = ω.take k ++ [ω[k]] := by
    rw [List.take_add_one]; simp [List.getElem?_eq_getElem hk]
  have hdesc_k : cs.IsRightDescent (cs.wordProd (ω.take k)) ω[k] := by
    by_contra hnd
    apply hnot_k1
    rw [CoxeterSystem.IsReduced, htake_k1, cs.wordProd_append, cs.wordProd_singleton,
      cs.not_isRightDescent_iff.mp hnd, hred_k.eq, List.length_append, List.length_singleton]
  obtain ⟨m, hm, hexch⟩ := exchange_condition cs δ hthick hred_k hdesc_k
  let ω' := (ω.take k).eraseIdx m ++ ω.drop (k + 1)
  have hprod' : cs.wordProd ω' = w := by
    dsimp [ω']
    rw [cs.wordProd_append, ← hexch, ← cs.wordProd_singleton, ← cs.wordProd_append, ← htake_k1,
      ← cs.wordProd_append, List.take_append_drop, hprod]
  have hJ' : ∀ i ∈ ω', i ∈ J := by
    intro i hi
    rcases List.mem_append.mp hi with hi₁ | hi₂
    · exact hJ i (List.mem_of_mem_take (List.mem_of_mem_eraseIdx hi₁))
    · exact hJ i (List.mem_of_mem_drop hi₂)
  have hlen' : ω'.length < n₀ := by
    dsimp [ω']
    have hlt : ((ω.take k).eraseIdx m).length + 1 = (ω.take k).length :=
      List.length_eraseIdx_add_one hm
    have htk : (ω.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
    have hdp : (ω.drop (k + 1)).length = ω.length - (k + 1) := List.length_drop
    rw [List.length_append, hdp]
    omega
  exact Nat.find_min hexN hlen' ⟨ω', rfl, hJ', hprod'⟩

/-- `AB08 §2.3` (1a): If `u` has minimal length in its coset `u W_J`, then
`ℓ(u * v) = ℓ(u) + ℓ(v)` for all `v ∈ W_J`. -/
lemma length_mul_of_min_in_coset (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {J : Set B} {u : W} (hu : ∀ v' ∈ parabolic cs J, cs.length u ≤ cs.length (u * v'))
    {v : W} (hv : v ∈ parabolic cs J) :
    cs.length (u * v) = cs.length u + cs.length v := by
  obtain ⟨ω_v, hred_v, hJ_v, rfl⟩ := exists_isReduced_in_J_of_mem_parabolic cs δ hthick hv
  clear hv
  induction ω_v using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    have hred' : cs.IsReduced ω := by simpa using hred_v.take ω.length
    have hJ' : ∀ j ∈ ω, j ∈ J := fun j hj => hJ_v j (List.mem_append_left [i] hj)
    have hiJ : i ∈ J := hJ_v i (List.mem_append_right ω (by simp))
    have hih := ih hred' hJ'
    have hlen_ωi : cs.length (cs.wordProd (ω ++ [i])) = cs.length (cs.wordProd ω) + 1 := by
      rw [hred_v.eq, hred'.eq, List.length_append, List.length_singleton]
    rw [cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc]
    suffices hnd : ¬ cs.IsRightDescent (u * cs.wordProd ω) i by
      rw [cs.not_isRightDescent_iff.mp hnd, hih]
      rw [cs.wordProd_append, cs.wordProd_singleton] at hlen_ωi
      omega
    intro hdesc
    obtain ⟨ω_u, hred_u, hu_eq⟩ := cs.exists_isReduced u
    have hred_cat : cs.IsReduced (ω_u ++ ω) := by
      rw [CoxeterSystem.IsReduced, cs.wordProd_append, ← hu_eq, hih, List.length_append,
        hu_eq, hred_u.eq, hred'.eq]
    have hdesc' : cs.IsRightDescent (cs.wordProd (ω_u ++ ω)) i := by
      rwa [cs.wordProd_append, ← hu_eq]
    obtain ⟨m, hm, hexch⟩ := exchange_condition cs δ hthick hred_cat hdesc'
    by_cases hmu : m < ω_u.length
    · have herase : (ω_u ++ ω).eraseIdx m = ω_u.eraseIdx m ++ ω :=
        List.eraseIdx_append_of_lt_length hmu ω
      rw [herase, cs.wordProd_append, cs.wordProd_append, ← hu_eq] at hexch
      have hu'_eq : cs.wordProd (ω_u.eraseIdx m) =
          u * (cs.wordProd ω * cs.simple i * (cs.wordProd ω)⁻¹) := by
        have := congrArg (· * (cs.wordProd ω)⁻¹) hexch.symm
        simpa [mul_assoc] using this
      have hmem_ω : cs.wordProd ω ∈ parabolic cs J := wordProd_mem_parabolic cs hJ'
      have hmem_v' : cs.wordProd ω * cs.simple i * (cs.wordProd ω)⁻¹ ∈ parabolic cs J :=
        Subgroup.mul_mem _
          (Subgroup.mul_mem _ hmem_ω (Subgroup.subset_closure ⟨i, hiJ, rfl⟩))
          (Subgroup.inv_mem _ hmem_ω)
      have hle_min := hu _ hmem_v'
      rw [← hu'_eq] at hle_min
      have hlt : cs.length (cs.wordProd (ω_u.eraseIdx m)) < cs.length u := by
        calc cs.length (cs.wordProd (ω_u.eraseIdx m))
            ≤ (ω_u.eraseIdx m).length := cs.length_wordProd_le _
          _ < ω_u.length := by rw [← List.length_eraseIdx_add_one hmu]; exact Nat.lt_succ_self _
          _ = cs.length u := by rw [hu_eq, hred_u.eq]
      omega
    · have hm' : m - ω_u.length < ω.length := by rw [List.length_append] at hm; omega
      have herase : (ω_u ++ ω).eraseIdx m = ω_u ++ ω.eraseIdx (m - ω_u.length) :=
        List.eraseIdx_append_of_length_le (Nat.le_of_not_lt hmu) ω
      rw [herase, cs.wordProd_append, cs.wordProd_append, ← hu_eq, mul_assoc] at hexch
      have hcancel := mul_left_cancel hexch
      have hle : cs.length (cs.wordProd ω * cs.simple i) ≤ (ω.eraseIdx (m - ω_u.length)).length := by
        rw [hcancel]; exact cs.length_wordProd_le _
      have hlen_er : (ω.eraseIdx (m - ω_u.length)).length + 1 = ω.length :=
        List.length_eraseIdx_add_one hm'
      rw [cs.wordProd_append, cs.wordProd_singleton] at hlen_ωi
      rw [hred'.eq] at hlen_ωi
      omega

omit [IsWeylBuilding cs δ] in
/-- Existence of a minimal-length coset representative in `w W_J`. -/
lemma exists_min_in_coset (J : Set B) (w : W) :
    ∃ u : W, (∃ y ∈ parabolic cs J, w = u * y) ∧
      ∀ v' ∈ parabolic cs J, cs.length u ≤ cs.length (u * v') := by
  classical
  let P : ℕ → Prop := fun n => ∃ y ∈ parabolic cs J, cs.length (w * y) = n
  have hex : ∃ n, P n := ⟨cs.length w, 1, Subgroup.one_mem _, by simp⟩
  obtain ⟨y₀, hy₀, hlen₀⟩ := Nat.find_spec hex
  refine ⟨w * y₀, ⟨y₀⁻¹, Subgroup.inv_mem _ hy₀, by simp⟩, ?_⟩
  intro v' hv'
  rw [hlen₀, mul_assoc]
  exact Nat.find_min' hex ⟨y₀ * v', Subgroup.mul_mem _ hy₀ hv', rfl⟩

/-- `AB08 §2.3` (1b): If `u` has no right descent in `J`, then `ℓ(u * v) = ℓ(u) + ℓ(v)` for all
`v ∈ W_J`. -/
lemma length_mul_of_no_rightDescent_in_J (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {J : Set B} {u : W} (hu : ∀ i ∈ J, ¬ cs.IsRightDescent u i)
    {v : W} (hv : v ∈ parabolic cs J) :
    cs.length (u * v) = cs.length u + cs.length v := by
  obtain ⟨u', ⟨y, hy, rfl⟩, hu'_min⟩ := exists_min_in_coset cs J u
  have hy1 : y = 1 := by
    by_contra hne
    obtain ⟨ω, hred, hJ, hω⟩ := exists_isReduced_in_J_of_mem_parabolic cs δ hthick hy
    have hω_ne : ω ≠ [] := by rintro rfl; simp at hω; exact hne hω.symm
    have hconcat : ω.dropLast ++ [ω.getLast hω_ne] = ω := List.dropLast_append_getLast hω_ne
    let ω' := ω.dropLast
    let i := ω.getLast hω_ne
    have hω_eq : ω = ω' ++ [i] := hconcat.symm
    have hiJ : i ∈ J := hJ i (List.getLast_mem hω_ne)
    have hred' : cs.IsReduced ω' := by
      have := hred.take ω'.length
      rwa [hω_eq, List.take_left] at this
    have hdesc_y : cs.length (y * cs.simple i) + 1 = cs.length y := by
      have hys : y * cs.simple i = cs.wordProd ω' := by
        rw [← hω, hω_eq, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
      rw [hys, hred'.eq, ← hω, hred.eq, hω_eq, List.length_append, List.length_singleton]
    have h1 := length_mul_of_min_in_coset cs δ hthick hu'_min hy
    have h2 := length_mul_of_min_in_coset cs δ hthick hu'_min
      (Subgroup.mul_mem _ hy (Subgroup.subset_closure ⟨i, hiJ, rfl⟩))
    have hnd := hu i hiJ
    rw [CoxeterSystem.IsRightDescent, mul_assoc, h2, h1] at hnd
    omega
  subst hy1
  simpa using length_mul_of_min_in_coset cs δ hthick hu'_min hv

/-- If every `i ∈ J` is a right descent of `w`, then `ℓ(w * z) + ℓ(z) = ℓ(w)` for all `z ∈ W_J`. -/
lemma length_mul_sub_of_all_rightDescent_in_J (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {J : Set B} {w : W} (hw : ∀ i ∈ J, cs.IsRightDescent w i)
    {z : W} (hz : z ∈ parabolic cs J) :
    cs.length (w * z) + cs.length z = cs.length w := by
  obtain ⟨ω, hred, hJ, rfl⟩ := exists_isReduced_in_J_of_mem_parabolic cs δ hthick hz
  clear hz
  induction ω with
  | nil => simp
  | cons i ω' ih =>
    have hred' : cs.IsReduced ω' := by simpa using hred.drop 1
    have hJ' : ∀ j ∈ ω', j ∈ J := fun j hj => hJ j (by simp [hj])
    have hiJ : i ∈ J := hJ i (by simp)
    have hih := ih hred' hJ'
    obtain ⟨ω₁, hred₁, h₁⟩ := cs.exists_isReduced (w * cs.wordProd ω')
    have hprod_cat : cs.wordProd (ω₁ ++ ω'.reverse) = w := by
      rw [cs.wordProd_append, ← h₁, cs.wordProd_reverse, mul_assoc, mul_inv_cancel, mul_one]
    have hred_cat : cs.IsReduced (ω₁ ++ ω'.reverse) := by
      rw [CoxeterSystem.IsReduced, hprod_cat, List.length_append, List.length_reverse]
      have hlen₁ : ω₁.length = cs.length (w * cs.wordProd ω') := by rw [h₁, hred₁.eq]
      rw [hlen₁, ← hred'.eq, hih]
    have hdesc_i : cs.IsRightDescent (cs.wordProd (ω₁ ++ ω'.reverse)) i := by
      rw [hprod_cat]; exact hw i hiJ
    obtain ⟨m, hm, hexch⟩ := exchange_condition cs δ hthick hred_cat hdesc_i
    by_cases hm₁ : m < ω₁.length
    · have herase : (ω₁ ++ ω'.reverse).eraseIdx m = ω₁.eraseIdx m ++ ω'.reverse :=
        List.eraseIdx_append_of_lt_length hm₁ ω'.reverse
      rw [herase, hprod_cat, cs.wordProd_append, cs.wordProd_reverse] at hexch
      have hmul : w * cs.wordProd (i :: ω') = cs.wordProd (ω₁.eraseIdx m) := by
        rw [cs.wordProd_cons, ← mul_assoc, hexch, mul_assoc, inv_mul_cancel, mul_one]
      have hle : cs.length (w * cs.wordProd (i :: ω')) ≤ (ω₁.eraseIdx m).length := by
        rw [hmul]; exact cs.length_wordProd_le _
      have hlen_er : (ω₁.eraseIdx m).length + 1 = ω₁.length := List.length_eraseIdx_add_one hm₁
      have hlen₁ : ω₁.length = cs.length (w * cs.wordProd ω') := by rw [h₁, hred₁.eq]
      have htri := cs.length_mul_le (w * cs.wordProd (i :: ω')) (cs.wordProd (i :: ω'))⁻¹
      rw [mul_inv_cancel_right, cs.length_inv] at htri
      have hlen_cons : cs.length (cs.wordProd (i :: ω')) = cs.length (cs.wordProd ω') + 1 := by
        rw [hred.eq, hred'.eq, List.length_cons]
      omega
    · exfalso
      have hm' : m - ω₁.length < ω'.reverse.length := by rw [List.length_append] at hm; omega
      have herase : (ω₁ ++ ω'.reverse).eraseIdx m =
          ω₁ ++ ω'.reverse.eraseIdx (m - ω₁.length) :=
        List.eraseIdx_append_of_length_le (Nat.le_of_not_lt hm₁) ω'.reverse
      rw [herase, cs.wordProd_append, cs.wordProd_append, mul_assoc] at hexch
      have hcancel := mul_left_cancel hexch
      have hle : cs.length (cs.wordProd ω'.reverse * cs.simple i) ≤
          (ω'.reverse.eraseIdx (m - ω₁.length)).length := by
        rw [hcancel]; exact cs.length_wordProd_le _
      have hlen_er : (ω'.reverse.eraseIdx (m - ω₁.length)).length + 1 = ω'.reverse.length :=
        List.length_eraseIdx_add_one hm'
      have hlen_lhs : cs.length (cs.wordProd ω'.reverse * cs.simple i) = ω'.length + 1 := by
        have : cs.wordProd ω'.reverse * cs.simple i = (cs.wordProd (i :: ω'))⁻¹ := by
          rw [cs.wordProd_reverse, cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
        rw [this, cs.length_inv, hred.eq, List.length_cons]
      rw [List.length_reverse] at hlen_er
      omega

/-- Existence and uniqueness of the longest element `w_J` in the finite parabolic subgroup `W_J`. -/
lemma existsUnique_longest_in_parabolic [Finite W] (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    (J : Set B) :
    ∃! wJ : W, wJ ∈ parabolic cs J ∧ ∀ i ∈ J, cs.IsRightDescent wJ i := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let S : Finset W := Finset.univ.filter (fun x => x ∈ parabolic cs J)
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.one_mem _⟩⟩
  obtain ⟨wJ, hwJ_mem, hwJ_max⟩ := S.exists_max_image cs.length hS
  have hwJ_in : wJ ∈ parabolic cs J := (Finset.mem_filter.mp hwJ_mem).2
  have hwJ_desc : ∀ i ∈ J, cs.IsRightDescent wJ i := by
    intro i hi
    have hmem : wJ * cs.simple i ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subgroup.mul_mem _ hwJ_in (Subgroup.subset_closure ⟨i, hi, rfl⟩)⟩
    have hle := hwJ_max _ hmem
    have hne := cs.length_mul_simple_ne wJ i
    exact lt_of_le_of_ne hle hne
  refine ⟨wJ, ⟨hwJ_in, hwJ_desc⟩, ?_⟩
  intro v ⟨hv_in, hv_desc⟩
  have h1 := length_mul_sub_of_all_rightDescent_in_J cs δ hthick hwJ_desc
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ hwJ_in) hv_in)
  have h2 := length_mul_sub_of_all_rightDescent_in_J cs δ hthick hv_desc
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ hv_in) hwJ_in)
  rw [mul_inv_cancel_left] at h1 h2
  have hlen0 : cs.length (wJ⁻¹ * v) = 0 := by omega
  have hmul1 : wJ⁻¹ * v = 1 := cs.length_eq_zero_iff.mp hlen0
  exact (inv_mul_eq_one.mp hmul1).symm

/-- `AB08 §2.3` (2): If `w` has every `i ∈ J` as a right descent, then `w = u * w_J` with
`ℓ(w) = ℓ(u) + ℓ(w_J)`, where `w_J` is the longest element of `W_J`. -/
lemma coset_decomp_of_all_rightDescent_in_J [Finite W]
    (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {J : Set B} {w wJ : W}
    (hw : ∀ i ∈ J, cs.IsRightDescent w i)
    (hwJ_in : wJ ∈ parabolic cs J) (hwJ_desc : ∀ i ∈ J, cs.IsRightDescent wJ i) :
    ∃ u : W, w = u * wJ ∧ cs.length w = cs.length u + cs.length wJ := by
  obtain ⟨u, ⟨v, hv, rfl⟩, hu_min⟩ := exists_min_in_coset cs J w
  have hv_desc : ∀ i ∈ J, cs.IsRightDescent v i := by
    intro i hi
    have h1 := length_mul_of_min_in_coset cs δ hthick hu_min hv
    have h2 := length_mul_of_min_in_coset cs δ hthick hu_min
      (Subgroup.mul_mem _ hv (Subgroup.subset_closure ⟨i, hi, rfl⟩))
    have hdesc := hw i hi
    rw [CoxeterSystem.IsRightDescent, mul_assoc, h2, h1] at hdesc
    exact lt_of_add_lt_add_left hdesc
  obtain ⟨w₀, ⟨_, _⟩, huniq⟩ := existsUnique_longest_in_parabolic cs δ hthick J
  have hv_eq : v = wJ := (huniq v ⟨hv, hv_desc⟩).trans (huniq wJ ⟨hwJ_in, hwJ_desc⟩).symm
  subst hv_eq
  exact ⟨u, rfl, length_mul_of_min_in_coset cs δ hthick hu_min hwJ_in⟩

/-- Length maximality of the longest element `w_J` in `W_J`, and `ℓ(w_J) = ℓ(v) + ℓ(v⁻¹ * w_J)`. -/
lemma length_le_longest_in_parabolic (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {J : Set B} {wJ : W} (hwJ_in : wJ ∈ parabolic cs J)
    (hwJ_desc : ∀ i ∈ J, cs.IsRightDescent wJ i) {v : W} (hv : v ∈ parabolic cs J) :
    cs.length v + cs.length (v⁻¹ * wJ) = cs.length wJ := by
  have h := length_mul_sub_of_all_rightDescent_in_J cs δ hthick hwJ_desc
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ hwJ_in) hv)
  rw [mul_inv_cancel_left] at h
  have hinv : cs.length (wJ⁻¹ * v) = cs.length (v⁻¹ * wJ) := by
    rw [← cs.length_inv, mul_inv_rev, inv_inv]
  omega

omit [IsWeylBuilding cs δ] in
/-- Every element of `W` belongs to `parabolic cs Set.univ`. -/
lemma mem_parabolic_univ (w : W) : w ∈ parabolic cs Set.univ := by
  obtain ⟨ω, _, rfl⟩ := cs.exists_isReduced w
  exact wordProd_mem_parabolic cs (fun _ _ => trivial)

/-- Existence and uniqueness of the global longest element `w₀ ∈ W`. -/
lemma existsUnique_longest [Finite W] (hthick : IsThickWeylBuilding cs δ) [Nonempty C] :
    ∃! w₀ : W, ∀ w : W, cs.length w ≤ cs.length w₀ := by
  obtain ⟨w₀, ⟨_, hw₀_desc⟩, huniq⟩ :=
    existsUnique_longest_in_parabolic cs δ hthick (Set.univ : Set B)
  refine ⟨w₀, ?_, ?_⟩
  · intro w
    have h := length_le_longest_in_parabolic cs δ hthick (mem_parabolic_univ cs w₀) hw₀_desc
      (mem_parabolic_univ cs w)
    omega
  · intro w' hw'
    refine huniq w' ⟨mem_parabolic_univ cs w', fun i _ => ?_⟩
    exact lt_of_le_of_ne (hw' (w' * cs.simple i)) (cs.length_mul_simple_ne w' i)

omit [IsWeylBuilding cs δ] in
lemma longest_all_rightDescent {w₀ : W} (hw₀ : ∀ w : W, cs.length w ≤ cs.length w₀) (i : B) :
    cs.IsRightDescent w₀ i :=
  lt_of_le_of_ne (hw₀ (w₀ * cs.simple i)) (cs.length_mul_simple_ne w₀ i)

lemma length_add_inv_mul_longest (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {w₀ : W} (hw₀ : ∀ w : W, cs.length w ≤ cs.length w₀) (w : W) :
    cs.length w + cs.length (w⁻¹ * w₀) = cs.length w₀ :=
  length_le_longest_in_parabolic cs δ hthick (mem_parabolic_univ cs w₀)
    (fun i _ => longest_all_rightDescent cs hw₀ i) (mem_parabolic_univ cs w)

/-- Helper: if `δ D P ∈ W_J` and `δ D F ∈ W_J`, then `δ P F ∈ W_J`. -/
lemma dist_mem_parabolic_trans (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {J : Set B} {D P F : C} (hDP : δ D P ∈ parabolic cs J) (hDF : δ D F ∈ parabolic cs J) :
    δ P F ∈ parabolic cs J := by
  have hPD : δ P D ∈ parabolic cs J := by
    rw [dist_symm cs δ D P]; exact Subgroup.inv_mem _ hDP
  obtain ⟨ω₁, hred₁, hJ₁, h₁⟩ := exists_isReduced_in_J_of_mem_parabolic cs δ hthick hPD
  obtain ⟨ω₂, hred₂, hJ₂, h₂⟩ := exists_isReduced_in_J_of_mem_parabolic cs δ hthick hDF
  have hg₁ := exists_isStrictGallery_of_isReduced cs δ hred₁ h₁.symm
  have hg₂ := exists_isStrictGallery_of_isReduced cs δ hred₂ h₂.symm
  obtain ⟨γ, hγ⟩ := isStrictGallery_to_isGalleryChain (isStrictGallery_append hg₁ hg₂)
  obtain ⟨ω', hsub, hPF_eq⟩ := exists_sublist_wordProd_of_isGalleryChain cs δ hγ
  rw [hPF_eq]
  exact wordProd_mem_parabolic cs fun i hi =>
    (List.mem_append.mp (hsub.subset hi)).elim (hJ₁ i) (hJ₂ i)

/-- `(B4)` + `(B5)` common opposite inside a parabolic residue `R = {E | δ D E ∈ W_J}`:
for any `D, P` with `δ D P ∈ W_J`, there exists `F` with `δ D F = w_J` and `δ P F = w_J`.
Taking `J = Set.univ` yields Tits (1974) Proposition 3.30 (`(B4)`). -/
lemma exists_common_residue_opposite [Finite W] (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {J : Set B} {wJ : W} (hwJ_in : wJ ∈ parabolic cs J)
    (hwJ_desc : ∀ i ∈ J, cs.IsRightDescent wJ i)
    {D P : C} (hDP : δ D P ∈ parabolic cs J) :
    ∃ F : C, δ D F = wJ ∧ δ P F = wJ := by
  suffices h : ∀ k : ℕ, ∀ F : C, δ D F = wJ →
      cs.length wJ - cs.length (δ P F) ≤ k →
      ∃ F' : C, δ D F' = wJ ∧ δ P F' = wJ by
    obtain ⟨F₀, hDF₀⟩ := exists_chamber_with_dist cs δ D wJ
    exact h (cs.length wJ) F₀ hDF₀ (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro F hDF hle
    have hPF_in : δ P F ∈ parabolic cs J :=
      dist_mem_parabolic_trans cs δ hthick hDP (hDF.symm ▸ hwJ_in)
    have hsum := length_le_longest_in_parabolic cs δ hthick hwJ_in hwJ_desc hPF_in
    have hzero : cs.length ((δ P F)⁻¹ * wJ) = 0 := by omega
    have h1 : (δ P F)⁻¹ * wJ = 1 := cs.length_eq_zero_iff.mp hzero
    exact ⟨F, hDF, inv_mul_eq_one.mp h1⟩
  | succ k ih =>
    intro F hDF hle
    by_cases heq : δ P F = wJ
    · exact ⟨F, hDF, heq⟩
    · have hPF_in : δ P F ∈ parabolic cs J :=
        dist_mem_parabolic_trans cs δ hthick hDP (hDF.symm ▸ hwJ_in)
      have hex_i : ∃ i ∈ J, ¬ cs.IsRightDescent (δ P F) i := by
        by_contra hall
        push Not at hall
        obtain ⟨w₀, _, huniq⟩ := existsUnique_longest_in_parabolic cs δ hthick J
        exact heq ((huniq (δ P F) ⟨hPF_in, hall⟩).trans (huniq wJ ⟨hwJ_in, hwJ_desc⟩).symm)
      obtain ⟨i, hiJ, hnot⟩ := hex_i
      obtain ⟨F', _, hFF', hDF'⟩ := exists_strictAdj_same_dist_of_isRightDescent cs δ hthick
        (hDF.symm ▸ hwJ_desc i hiJ)
      have hPF' : δ P F' = δ P F * cs.simple i :=
        IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnot hFF'
      have hlen' : cs.length (δ P F') = cs.length (δ P F) + 1 := by
        rw [hPF']; exact cs.not_isRightDescent_iff.mp hnot
      have hsum := length_le_longest_in_parabolic cs δ hthick hwJ_in hwJ_desc hPF_in
      exact ih F' (hDF'.trans hDF) (by omega)

/-- `(B4)` (Tits 1974 Proposition 3.30): Any two chambers in a thick spherical building have a
common opposite chamber (`δ D₁ E = w₀ ∧ δ D₂ E = w₀`). -/
lemma exists_common_opposite [Finite W] (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    {w₀ : W} (hw₀ : ∀ w : W, cs.length w ≤ cs.length w₀) (D₁ D₂ : C) :
    ∃ E : C, δ D₁ E = w₀ ∧ δ D₂ E = w₀ :=
  exists_common_residue_opposite cs δ hthick (J := Set.univ) (mem_parabolic_univ cs w₀)
    (fun i _ => longest_all_rightDescent cs hw₀ i) (mem_parabolic_univ cs (δ D₁ D₂))

/-- `(B5)` Gate projection onto a parabolic residue `R = {E | δ D E ∈ W_J}`: for every `E₁ : C`,
there exists `P ∈ R` such that `ℓ(δ E₁ F) = ℓ(δ E₁ P) + ℓ(δ P F)` for all `F ∈ R`. -/
lemma exists_residue_gate (hthick : IsThickWeylBuilding cs δ) [Nonempty C]
    (J : Set B) (D E₁ : C) :
    ∃ P : C, δ D P ∈ parabolic cs J ∧
      ∀ F : C, δ D F ∈ parabolic cs J →
        cs.length (δ E₁ F) = cs.length (δ E₁ P) + cs.length (δ P F) := by
  classical
  let Q : ℕ → Prop := fun n => ∃ P : C, δ D P ∈ parabolic cs J ∧ cs.length (δ E₁ P) = n
  have hex : ∃ n, Q n :=
    ⟨cs.length (δ E₁ D), D, by rw [dist_self cs δ D]; exact Subgroup.one_mem _, rfl⟩
  obtain ⟨P, hDP, hlenP⟩ := Nat.find_spec hex
  have hno_desc : ∀ i ∈ J, ¬ cs.IsRightDescent (δ E₁ P) i := by
    intro i hi hdesc
    obtain ⟨P', hPP', hE₁P'⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) E₁ P i
    have hDP' : δ D P' ∈ parabolic cs J := by
      rcases IsWeylBuilding.dist_step_right (cs := cs) (δ := δ) (x := D) hPP' with hmul | hsame
      · rw [hmul]
        exact Subgroup.mul_mem _ hDP (Subgroup.subset_closure ⟨i, hi, rfl⟩)
      · rwa [hsame]
    have hlt : cs.length (δ E₁ P') < cs.length (δ E₁ P) := by
      rw [hE₁P']; exact hdesc
    exact Nat.find_min hex (by omega) ⟨P', hDP', rfl⟩
  refine ⟨P, hDP, fun F hDF => ?_⟩
  have hPF_in : δ P F ∈ parabolic cs J := dist_mem_parabolic_trans cs δ hthick hDP hDF
  have hadd := length_mul_of_no_rightDescent_in_J cs δ hthick hno_desc hPF_in
  rw [dist_mul_of_length_add cs δ hadd, hadd]

end FiniteParabolic

end BasicWeyl

end SubgroupsCAT0Tits.WeylBuilding
