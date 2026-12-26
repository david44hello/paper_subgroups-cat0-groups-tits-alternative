-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Complex

/-!
# Amenability, Virtual Abelianness, and Free-Subgroup Closure Properties

Proves all group-theoretic closure lemmas used throughout the preprint directly from the
definitions `IsAmenableGroup`, `IsVirtuallyAbelian`, and `ContainsFreeSubgroup2` in
`SubgroupsCAT0Tits.Defs`, with zero external axioms:
- finite groups and commutative groups are amenable (the latter via Følner box ultrafilter limits);
- subgroups, finite-index overgroups, group extensions, isomorphic copies, and directed
  unions (locally amenable groups) preserve `IsAmenableGroup`;
- `ContainsFreeSubgroup2` lifts along subgroups, isomorphisms, and surjective homomorphisms;
- `IsVirtuallyAbelian` is preserved under finite-index overgroups, subgroups, and isomorphisms.
-/

@[expose] public section

namespace SubgroupsCAT0Tits

open scoped BoundedContinuousFunction

/-! ### Virtual Abelianness and Free Subgroups -/

/-- Any finite group is virtually abelian (the trivial subgroup has finite index). -/
theorem isVirtuallyAbelian_of_finite (G : Type*) [Group G] [Finite G] :
    IsVirtuallyAbelian G := by
  refine ⟨⊥, fun x y => ?_, ?_⟩
  · have hx : x.1 = 1 := Subgroup.mem_bot.mp x.2
    have hy : y.1 = 1 := Subgroup.mem_bot.mp y.2
    ext; simp [hx, hy]
  · exact Subgroup.finiteIndex_of_finite_quotient

/-- Any commutative group is virtually abelian. -/
theorem isVirtuallyAbelian_of_comm {G : Type*} [Group G] (hcomm : ∀ x y : G, x * y = y * x) :
    IsVirtuallyAbelian G := by
  refine ⟨⊤, fun x y => ?_, inferInstance⟩
  ext; exact hcomm x.1 y.1

/-- Virtual abelianness transfers across a group isomorphism `G ≃* H`. -/
theorem isVirtuallyAbelian_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsVirtuallyAbelian G) : IsVirtuallyAbelian H := by
  obtain ⟨A, hAcomm, hAfin⟩ := hG
  refine ⟨A.map e.toMonoidHom, ?_, ?_⟩
  · intro x y
    rcases x.2 with ⟨a, ha, hax⟩
    rcases y.2 with ⟨b, hb, hby⟩
    ext
    simp only [Subgroup.coe_mul, ← hax, ← hby, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hAcomm ⟨a, ha⟩ ⟨b, hb⟩)
  · have := hAfin
    have hidx : (A.map e.toMonoidHom).index = A.index := Subgroup.index_map_equiv A e
    exact ⟨by rw [hidx]; exact Subgroup.index_ne_zero_of_finite⟩

/-- If `K ≤ G` has finite index and is virtually abelian, then `G` is virtually abelian. -/
theorem isVirtuallyAbelian_of_finiteIndex {G : Type*} [Group G]
    (K : Subgroup G) [K.FiniteIndex] (hK : IsVirtuallyAbelian K) :
    IsVirtuallyAbelian G := by
  obtain ⟨A, hAcomm, hAfin⟩ := hK
  have := hAfin
  refine ⟨A.map K.subtype, ?_, ?_⟩
  · intro x y
    rcases x.2 with ⟨a, ha, hax⟩
    rcases y.2 with ⟨b, hb, hby⟩
    ext
    simp only [Subgroup.coe_mul, ← hax, ← hby, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hAcomm ⟨a, ha⟩ ⟨b, hb⟩)
  · have hle : A.map K.subtype ≤ K := Subgroup.map_subtype_le A
    have hsub : (A.map K.subtype).subgroupOf K = A := by
      ext k
      simp [Subgroup.mem_subgroupOf]
    have hrel : (A.map K.subtype).relIndex K = A.index := by
      rw [Subgroup.relIndex, hsub]
    have hmul : (A.map K.subtype).relIndex K * K.index = (A.map K.subtype).index :=
      Subgroup.relIndex_mul_index hle
    refine ⟨?_⟩
    rw [← hmul, hrel]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite

/-- `ContainsFreeSubgroup2` transfers along any injective group homomorphism. -/
theorem containsFreeSubgroup2_of_injective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Injective φ) (hG : ContainsFreeSubgroup2 G) :
    ContainsFreeSubgroup2 H := by
  obtain ⟨f, hf⟩ := hG
  exact ⟨φ.comp f, hφ.comp hf⟩

/-- `ContainsFreeSubgroup2` transfers from a subgroup `K ≤ G` to `G`. -/
theorem containsFreeSubgroup2_of_subgroup {G : Type*} [Group G] {K : Subgroup G}
    (hK : ContainsFreeSubgroup2 K) : ContainsFreeSubgroup2 G :=
  containsFreeSubgroup2_of_injective K.subtype Subtype.val_injective hK

/-- `ContainsFreeSubgroup2` transfers from a subgroup `K ≤ H` when `K ≤ H ≤ G`. -/
theorem containsFreeSubgroup2_of_le {G : Type*} [Group G] {K H : Subgroup G}
    (hKH : K ≤ H) (hK : ContainsFreeSubgroup2 K) : ContainsFreeSubgroup2 H :=
  containsFreeSubgroup2_of_injective (Subgroup.inclusion hKH) (Subgroup.inclusion_injective hKH) hK

/-- `ContainsFreeSubgroup2` lifts back along any surjective homomorphism `φ : G →* Q`
(by lifting two free generators of `F₂ ≤ Q` to `G`). -/
theorem containsFreeSubgroup2_of_surjective {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) (hsurj : Function.Surjective φ) (hQ : ContainsFreeSubgroup2 Q) :
    ContainsFreeSubgroup2 G := by
  obtain ⟨f, hf⟩ := hQ
  choose g hg using fun i : Fin 2 => hsurj (f (FreeGroup.of i))
  refine ⟨FreeGroup.lift g, ?_⟩
  have hcomp : φ.comp (FreeGroup.lift g) = f := by
    apply FreeGroup.ext_hom
    intro i
    simp [hg i]
  intro x y hxy
  apply hf
  have := congrArg φ hxy
  simpa [← MonoidHom.comp_apply, hcomp] using this

/-! ### Amenability Basics and Boundedness of Means -/

/-- Any positive normalized linear functional `m` on `G →ᵇ ℂ` maps real-valued functions
bounded by `[-M, M]` into `[-M, M]`, hence satisfies `‖m f‖ ≤ 2 * ‖f‖` (in fact `‖m f‖ ≤ ‖f‖`
for real functions and `‖m f‖ ≤ 2 * ‖f‖` for complex functions). -/
lemma mean_real_le {G : Type*} [Group G]
    (m : (@BoundedContinuousFunction G ℂ ⊥ _) →ₗ[ℂ] ℂ)
    (hm1 : m (@BoundedContinuousFunction.const G ℂ ⊥ _ 1) = 1)
    (hmpos : ∀ f : @BoundedContinuousFunction G ℂ ⊥ _,
      (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) → 0 ≤ (m f).re ∧ (m f).im = 0)
    (f : @BoundedContinuousFunction G ℂ ⊥ _) (hfim : ∀ x, (f x).im = 0)
    (M : ℝ) (hM : ∀ x, |(f x).re| ≤ M) :
    (m f).im = 0 ∧ |(m f).re| ≤ M := by
  let : TopologicalSpace G := ⊥
  let cM : G →ᵇ ℂ := (M : ℂ) • BoundedContinuousFunction.const G 1
  have hsub1 : ∀ x, 0 ≤ ((cM - f) x).re ∧ ((cM - f) x).im = 0 := by
    intro x
    have hx := abs_le.mp (hM x)
    simp only [cM, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.const_apply,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, hfim x, sub_zero]
    exact ⟨by linarith, trivial⟩
  have hsub2 : ∀ x, 0 ≤ ((cM + f) x).re ∧ ((cM + f) x).im = 0 := by
    intro x
    have hx := abs_le.mp (hM x)
    simp only [cM, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.const_apply,
      smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, hfim x, add_zero]
    exact ⟨by linarith, trivial⟩
  have hp1 := hmpos (cM - f) hsub1
  have hp2 := hmpos (cM + f) hsub2
  have hmcM : m cM = (M : ℂ) := by
    change m ((M : ℂ) • BoundedContinuousFunction.const G 1) = (M : ℂ)
    rw [map_smul, hm1, smul_eq_mul, mul_one]
  rw [map_sub, hmcM] at hp1
  rw [map_add, hmcM] at hp2
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im] at hp1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im] at hp2
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Uniform norm bound `‖m f‖ ≤ 2 * ‖f‖` for any positive normalized mean `m` on `G →ᵇ ℂ`. -/
lemma mean_norm_le {G : Type*} [Group G]
    (m : (@BoundedContinuousFunction G ℂ ⊥ _) →ₗ[ℂ] ℂ)
    (hm1 : m (@BoundedContinuousFunction.const G ℂ ⊥ _ 1) = 1)
    (hmpos : ∀ f : @BoundedContinuousFunction G ℂ ⊥ _,
      (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) → 0 ≤ (m f).re ∧ (m f).im = 0)
    (f : @BoundedContinuousFunction G ℂ ⊥ _) :
    ‖m f‖ ≤ 2 * ‖f‖ := by
  let : TopologicalSpace G := ⊥
  let fR : G →ᵇ ℂ :=
    ⟨⟨fun x => ((f x).re : ℂ), continuous_bot⟩, 2 * ‖f‖, fun x y => by
      calc dist ((f x).re : ℂ) ((f y).re : ℂ)
          ≤ ‖((f x).re : ℂ)‖ + ‖((f y).re : ℂ)‖ := dist_le_norm_add_norm _ _
        _ = |(f x).re| + |(f y).re| := by simp [Complex.norm_real]
        _ ≤ ‖f x‖ + ‖f y‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm y)
        _ = 2 * ‖f‖ := by ring⟩
  let fI : G →ᵇ ℂ :=
    ⟨⟨fun x => ((f x).im : ℂ), continuous_bot⟩, 2 * ‖f‖, fun x y => by
      calc dist ((f x).im : ℂ) ((f y).im : ℂ)
          ≤ ‖((f x).im : ℂ)‖ + ‖((f y).im : ℂ)‖ := dist_le_norm_add_norm _ _
        _ = |(f x).im| + |(f y).im| := by simp [Complex.norm_real]
        _ ≤ ‖f x‖ + ‖f y‖ := add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm y)
        _ = 2 * ‖f‖ := by ring⟩
  have hdecomp : f = fR + Complex.I • fI := by
    ext x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have hR := mean_real_le m hm1 hmpos fR (fun x => Complex.ofReal_im _) ‖f‖ (fun x => by
    simpa [fR] using (Complex.abs_re_le_norm (f x)).trans (f.norm_coe_le_norm x))
  have hI := mean_real_le m hm1 hmpos fI (fun x => Complex.ofReal_im _) ‖f‖ (fun x => by
    simpa [fI] using (Complex.abs_im_le_norm (f x)).trans (f.norm_coe_le_norm x))
  have hmf : m f = m fR + Complex.I * m fI := by
    rw [hdecomp, map_add, map_smul, smul_eq_mul]
  rw [hmf]
  calc ‖m fR + Complex.I * m fI‖
      ≤ ‖m fR‖ + ‖Complex.I * m fI‖ := norm_add_le _ _
    _ = ‖m fR‖ + ‖m fI‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ = |(m fR).re| + |(m fI).re| := by
        have h1 : ‖m fR‖ = |(m fR).re| := by
          have heq : m fR = ((m fR).re : ℂ) := Complex.ext rfl (by simp [hR.1])
          calc ‖m fR‖ = ‖((m fR).re : ℂ)‖ := congrArg norm heq
            _ = |(m fR).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
        have h2 : ‖m fI‖ = |(m fI).re| := by
          have heq : m fI = ((m fI).re : ℂ) := Complex.ext rfl (by simp [hI.1])
          calc ‖m fI‖ = ‖((m fI).re : ℂ)‖ := congrArg norm heq
            _ = |(m fI).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
        rw [h1, h2]
    _ ≤ ‖f‖ + ‖f‖ := add_le_add hR.2 hI.2
    _ = 2 * ‖f‖ := by ring

/-! ### Closure Properties of `IsAmenableGroup` -/

/-- Helper: lift a bounded function `G →ᵇ ℂ` along any function `φ : H → G`. -/
noncomputable def pullbackBCF {H G : Type*} (φ : H → G)
    (f : @BoundedContinuousFunction G ℂ ⊥ _) :
    @BoundedContinuousFunction H ℂ ⊥ _ :=
  letI : TopologicalSpace H := ⊥
  letI : TopologicalSpace G := ⊥
  f.compContinuous ⟨φ, continuous_bot⟩

/-- Amenability transfers across a group isomorphism `G ≃* H`. -/
theorem isAmenableGroup_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsAmenableGroup G) : IsAmenableGroup H := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace H := ⊥
  obtain ⟨m, hm1, hmpos, hminv⟩ := hG
  let pb : (H →ᵇ ℂ) →ₗ[ℂ] (G →ᵇ ℂ) :=
    { toFun := pullbackBCF e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨m.comp pb, ?_, ?_, ?_⟩
  · exact hm1
  · intro f hf
    exact hmpos (pb f) (fun x => hf (e x))
  · intro h f
    have hcomp : pb (leftTranslateDisc h f) = leftTranslateDisc (e.symm h) (pb f) := by
      ext x
      change f (h⁻¹ * e x) = f (e ((e.symm h)⁻¹ * x))
      simp
    change m (pb (leftTranslateDisc h f)) = m (pb f)
    rw [hcomp, hminv]

/-- Any finite group is amenable (uniform average over the group). -/
theorem isAmenableGroup_of_finite (G : Type*) [Group G] [Finite G] :
    IsAmenableGroup G := by
  let : Fintype G := Fintype.ofFinite G
  let : TopologicalSpace G := ⊥
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  let m : (G →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => (∑ x : G, f x) / (Fintype.card G : ℂ)
      map_add' := fun f g => by simp [Finset.sum_add_distrib, add_div]
      map_smul' := fun c f => by simp [← Finset.mul_sum, mul_div_assoc] }
  refine ⟨m, ?_, ?_, ?_⟩
  · change (∑ _x : G, (1 : ℂ)) / (Fintype.card G : ℂ) = 1
    simp
  · intro f hf
    change 0 ≤ ((∑ x : G, f x) / (Fintype.card G : ℂ)).re ∧
      ((∑ x : G, f x) / (Fintype.card G : ℂ)).im = 0
    have hre : ((∑ x : G, f x) / (Fintype.card G : ℂ)).re =
        (∑ x : G, (f x).re) / (Fintype.card G : ℝ) := by
      rw [show (Fintype.card G : ℂ) = ((Fintype.card G : ℝ) : ℂ) by norm_cast,
        Complex.div_ofReal_re, Complex.re_sum]
    have him : ((∑ x : G, f x) / (Fintype.card G : ℂ)).im =
        (∑ x : G, (f x).im) / (Fintype.card G : ℝ) := by
      rw [show (Fintype.card G : ℂ) = ((Fintype.card G : ℝ) : ℂ) by norm_cast,
        Complex.div_ofReal_im, Complex.im_sum]
    rw [hre, him]
    exact ⟨div_nonneg (Finset.sum_nonneg fun x _ => (hf x).1) hcard_pos.le,
      by simp [fun x => (hf x).2]⟩
  · intro g f
    change (∑ x : G, f (g⁻¹ * x)) / (Fintype.card G : ℂ) = (∑ x : G, f x) / (Fintype.card G : ℂ)
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun _ => rfl)

/-- Every subgroup `H ≤ G` of an amenable group `G` is amenable (via right-coset extension). -/
theorem isAmenableGroup_of_subgroup {G : Type*} [Group G] (H : Subgroup G)
    (hG : IsAmenableGroup G) : IsAmenableGroup H := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace H := ⊥
  obtain ⟨m, hm1, hmpos, hminv⟩ := hG
  -- Choose a representative `rep q ∈ G` for each right coset `q : Quotient (QuotientGroup.rightRel H)`.
  let rRel := QuotientGroup.rightRel H
  let proj : G → Quotient rRel := Quotient.mk rRel
  choose rep hrep using fun q : Quotient rRel => Quotient.exists_rep q
  -- For every `g : G`, `g * (rep (proj g))⁻¹ ∈ H` since `rRel g (rep (proj g))`?
  -- Wait: `QuotientGroup.rightRel H x y ↔ y * x⁻¹ ∈ H` (or `x * y⁻¹ ∈ H`); let's check directly:
  have hmem : ∀ g : G, g * (rep (proj g))⁻¹ ∈ H := by
    intro g
    have hq : proj (rep (proj g)) = proj g := hrep (proj g)
    have hrel : rRel (rep (proj g)) g := Quotient.exact hq
    exact (QuotientGroup.rightRel_apply.mp hrel)
  -- Check left H-equivariance: for `h : H` and `g : G`, `proj (h * g) = proj g`!
  have hproj_mul : ∀ (h : H) (g : G), proj (h.1 * g) = proj g := by
    intro h g
    apply Quotient.sound
    change rRel (h.1 * g) g
    rw [QuotientGroup.rightRel_apply]
    have : g * (h.1 * g)⁻¹ = h.1⁻¹ := by group
    rw [this]
    exact H.inv_mem h.2
  let extFun : G → H := fun g => ⟨g * (rep (proj g))⁻¹, hmem g⟩
  have hext_mul : ∀ (h : H) (g : G), extFun (h.1 * g) = h * extFun g := by
    intro h g
    ext
    change h.1 * g * (rep (proj (h.1 * g)))⁻¹ = h.1 * (g * (rep (proj g))⁻¹)
    rw [hproj_mul h g, mul_assoc]
  let extMap : (H →ᵇ ℂ) →ₗ[ℂ] (G →ᵇ ℂ) :=
    { toFun := pullbackBCF extFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨m.comp extMap, hm1, fun f hf => hmpos (extMap f) (fun x => hf (extFun x)), ?_⟩
  intro h f
  have htr : extMap (leftTranslateDisc h f) = leftTranslateDisc h.1 (extMap f) := by
    ext x
    change f (h⁻¹ * extFun x) = f (extFun (h.1⁻¹ * x))
    congr 1
    exact (hext_mul h⁻¹ x).symm
  change m (extMap (leftTranslateDisc h f)) = m (extMap f)
  rw [htr, hminv]

/-- Quotient of an amenable group by a normal subgroup is amenable. -/
theorem isAmenableGroup_of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hG : IsAmenableGroup G) : IsAmenableGroup (G ⧸ N) := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace (G ⧸ N) := ⊥
  obtain ⟨m, hm1, hmpos, hminv⟩ := hG
  let pb : ((G ⧸ N) →ᵇ ℂ) →ₗ[ℂ] (G →ᵇ ℂ) :=
    { toFun := pullbackBCF (QuotientGroup.mk : G → G ⧸ N)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨m.comp pb, hm1, fun f hf => hmpos (pb f) (fun x => hf _), ?_⟩
  intro q f
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have htr : pb (leftTranslateDisc (QuotientGroup.mk g) f) = leftTranslateDisc g (pb f) := by
    ext x
    change f ((QuotientGroup.mk g)⁻¹ * QuotientGroup.mk x) = f (QuotientGroup.mk (g⁻¹ * x))
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  change m (pb (leftTranslateDisc (QuotientGroup.mk g) f)) = m (pb f)
  rw [htr, hminv]

/-- An extension of an amenable quotient `G ⧸ N` by an amenable normal subgroup `N ◁ G` is amenable. -/
theorem isAmenableGroup_of_extension {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : IsAmenableGroup N) (hQ : IsAmenableGroup (G ⧸ N)) : IsAmenableGroup G := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace N := ⊥
  let : TopologicalSpace (G ⧸ N) := ⊥
  obtain ⟨mN, hmN1, hmNpos, hmNinv⟩ := hN
  obtain ⟨mQ, hmQ1, hmQpos, hmQinv⟩ := hQ
  -- For `f : G →ᵇ ℂ` and `g : G`, define `avgN f g = mN (fun n : N => f (g * n))`.
  let shiftN (f : G →ᵇ ℂ) (g : G) : N →ᵇ ℂ := pullbackBCF (fun n : N => g * n.1) f
  have hshiftN_norm : ∀ (f : G →ᵇ ℂ) (g : G), ‖mN (shiftN f g)‖ ≤ 2 * ‖f‖ := by
    intro f g
    have h1 := mean_norm_le mN hmN1 hmNpos (shiftN f g)
    have h2 : ‖shiftN f g‖ ≤ ‖f‖ :=
      BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr fun n => f.norm_coe_le_norm (g * n.1)
    linarith
  have hshiftN_coset : ∀ (f : G →ᵇ ℂ) (g : G) (n₀ : N),
      mN (shiftN f (g * n₀.1)) = mN (shiftN f g) := by
    intro f g n₀
    have heq : shiftN f (g * n₀.1) = leftTranslateDisc n₀⁻¹ (shiftN f g) := by
      ext n
      change f (g * n₀.1 * n.1) = f (g * ((n₀⁻¹)⁻¹ * n).1)
      simp [mul_assoc]
    rw [heq, hmNinv]
  let avgQFun (f : G →ᵇ ℂ) : (G ⧸ N) → ℂ :=
    Quotient.lift (fun g : G => mN (shiftN f g)) (fun g₁ g₂ hrel => by
      have hmem : g₁⁻¹ * g₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
      have hg₂ : g₂ = g₁ * (⟨g₁⁻¹ * g₂, hmem⟩ : N).1 := by group
      rw [hg₂, hshiftN_coset])
  let avgQ (f : G →ᵇ ℂ) : (G ⧸ N) →ᵇ ℂ :=
    ⟨⟨avgQFun f, continuous_bot⟩, 4 * ‖f‖, fun q₁ q₂ => by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      calc dist (avgQFun f (QuotientGroup.mk g₁)) (avgQFun f (QuotientGroup.mk g₂))
          ≤ ‖mN (shiftN f g₁)‖ + ‖mN (shiftN f g₂)‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * ‖f‖ + 2 * ‖f‖ := add_le_add (hshiftN_norm f g₁) (hshiftN_norm f g₂)
        _ = 4 * ‖f‖ := by ring⟩
  let avgQLin : (G →ᵇ ℂ) →ₗ[ℂ] ((G ⧸ N) →ᵇ ℂ) :=
    { toFun := avgQ
      map_add' := fun f₁ f₂ => by
        ext q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact map_add mN (shiftN f₁ g) (shiftN f₂ g)
      map_smul' := fun c f => by
        ext q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact map_smul mN c (shiftN f g) }
  refine ⟨mQ.comp avgQLin, ?_, ?_, ?_⟩
  · have h1 : avgQLin (BoundedContinuousFunction.const G 1) = BoundedContinuousFunction.const (G ⧸ N) 1 := by
      ext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact hmN1
    change mQ (avgQLin (BoundedContinuousFunction.const G 1)) = 1
    rw [h1, hmQ1]
  · intro f hf
    apply hmQpos
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hmNpos (shiftN f g) (fun n => hf (g * n.1))
  · intro g f
    have htr : avgQLin (leftTranslateDisc g f) = leftTranslateDisc (QuotientGroup.mk g) (avgQLin f) := by
      ext q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change mN (shiftN (leftTranslateDisc g f) x) =
        avgQFun f ((QuotientGroup.mk g)⁻¹ * QuotientGroup.mk x)
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      change mN (shiftN (leftTranslateDisc g f) x) = mN (shiftN f (g⁻¹ * x))
      congr 1
      ext n
      change f (g⁻¹ * (x * n.1)) = f (g⁻¹ * x * n.1)
      rw [mul_assoc]
    change mQ (avgQLin (leftTranslateDisc g f)) = mQ (avgQLin f)
    rw [htr, hmQinv]

/-- If `K ≤ G` has finite index and is amenable, then `G` is amenable (via finite-index normal core). -/
theorem isAmenableGroup_of_finiteIndex {G : Type*} [Group G]
    (K : Subgroup G) [K.FiniteIndex] (hK : IsAmenableGroup K) :
    IsAmenableGroup G := by
  let N := K.normalCore
  have : N.Normal := Subgroup.normalCore_normal K
  have : N.FiniteIndex := Subgroup.finiteIndex_normalCore K
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hN : IsAmenableGroup N := by
    have hNK : N ≤ K := Subgroup.normalCore_le K
    let e : N ≃* N.subgroupOf K :=
      { toFun := fun x => ⟨⟨x.1, hNK x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact isAmenableGroup_of_mulEquiv e.symm (isAmenableGroup_of_subgroup (N.subgroupOf K) hK)
  exact isAmenableGroup_of_extension N hN (isAmenableGroup_of_finite (G ⧸ N))

/-- Directed union of amenable subgroups is amenable (in particular, if every finitely generated
subgroup of `G` is amenable, then `G` is amenable). Proved via an ultrafilter weak-* limit on
the directed poset `Finset G`. -/
theorem isAmenableGroup_of_fg_amenable {G : Type*} [Group G]
    (hfg : ∀ H : Subgroup G, Group.FG H → IsAmenableGroup H) :
    IsAmenableGroup G := by
  classical
  let : TopologicalSpace G := ⊥
  let 𝒰 : Ultrafilter (Finset G) := Ultrafilter.of (Filter.atTop : Filter (Finset G))
  have h𝒰_le : (𝒰 : Filter (Finset G)) ≤ Filter.atTop := Ultrafilter.of_le _
  let H_of (F : Finset G) : Subgroup G := Subgroup.closure (F : Set G)
  have hH_amen : ∀ F : Finset G, IsAmenableGroup (H_of F) := by
    intro F
    apply hfg (H_of F)
    let Fsym : Finset G := insert 1 (F ∪ F.image Inv.inv)
    have hFsym_sub : ∀ x ∈ Fsym, x ∈ H_of F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Subgroup.one_mem _
      · rcases Finset.mem_union.mp hx1 with hx2 | hx3
        · exact Subgroup.subset_closure hx2
        · rcases Finset.mem_image.mp hx3 with ⟨a, ha, rfl⟩
          exact Subgroup.inv_mem _ (Subgroup.subset_closure ha)
    let Sgen : Finset (H_of F) := Fsym.attach.image fun x => ⟨x.1, hFsym_sub x.1 x.2⟩
    refine ⟨Sgen, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hy : y.1 ∈ H_of F := y.2
    have hmem : ∀ z, ∀ hz : z ∈ H_of F,
        (⟨z, hz⟩ : H_of F) ∈ Subsemigroup.closure (Sgen : Set (H_of F)) ∧
        (⟨z⁻¹, Subgroup.inv_mem _ hz⟩ : H_of F) ∈ Subsemigroup.closure (Sgen : Set (H_of F)) := by
      intro z hz
      refine Subgroup.closure_induction
        (p := fun w hw =>
          (⟨w, hw⟩ : H_of F) ∈ Subsemigroup.closure (Sgen : Set (H_of F)) ∧
          (⟨w⁻¹, Subgroup.inv_mem _ hw⟩ : H_of F) ∈ Subsemigroup.closure (Sgen : Set (H_of F)))
        ?_ ?_ ?_ ?_ hz
      · intro x hx
        constructor
        · apply Subsemigroup.subset_closure
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨x, Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)⟩, Finset.mem_attach _ _, rfl⟩)
        · apply Subsemigroup.subset_closure
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨x⁻¹, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩,
             Finset.mem_attach _ _, rfl⟩)
      · have h1mem : (⟨1, Subgroup.one_mem _⟩ : H_of F) ∈ Subsemigroup.closure (Sgen : Set (H_of F)) :=
          Subsemigroup.subset_closure
            (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨⟨1, Finset.mem_insert_self _ _⟩, Finset.mem_attach _ _, rfl⟩))
        have h1eq : (⟨(1 : G)⁻¹, Subgroup.inv_mem _ (Subgroup.one_mem _)⟩ : H_of F) =
            ⟨1, Subgroup.one_mem _⟩ := by ext; simp
        exact ⟨h1mem, h1eq ▸ h1mem⟩
      · intro a b ha hb hia hib
        constructor
        · exact Subsemigroup.mul_mem _ hia.1 hib.1
        · convert Subsemigroup.mul_mem _ hib.2 hia.2 using 1
          ext; exact mul_inv_rev a b
      · intro a ha hia
        refine ⟨hia.2, ?_⟩
        convert hia.1 using 1
        ext; exact inv_inv a
    exact (hmem y.1 hy).1
  choose mF hmF1 hmFpos hmFinv using hH_amen
  let evalF (F : Finset G) (f : G →ᵇ ℂ) : ℂ :=
    mF F (pullbackBCF (Subtype.val : H_of F → G) f)
  have hevalF_norm : ∀ (F : Finset G) (f : G →ᵇ ℂ), ‖evalF F f‖ ≤ 2 * ‖f‖ := by
    intro F f
    let : TopologicalSpace (H_of F) := ⊥
    have h1 := mean_norm_le (mF F) (hmF1 F) (hmFpos F) (pullbackBCF Subtype.val f)
    have h2 : ‖pullbackBCF (Subtype.val : H_of F → G) f‖ ≤ ‖f‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm x.1
    linarith
  have hex_lim : ∀ f : G →ᵇ ℂ, ∃ z : ℂ,
      Filter.Tendsto (fun F : Finset G => evalF F f) (𝒰 : Filter (Finset G)) (nhds z) := by
    intro f
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (2 * ‖f‖)) := isCompact_closedBall 0 _
    have hmem : ∀ F : Finset G, evalF F f ∈ Metric.closedBall (0 : ℂ) (2 * ‖f‖) := by
      intro F
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hevalF_norm F f
    obtain ⟨z, _, hz⟩ := hcomp.ultrafilter_le_nhds (𝒰.map (fun F => evalF F f))
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem)))
    exact ⟨z, hz⟩
  choose limVal hlimVal using hex_lim
  let m : (G →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := limVal
      map_add' := fun f₁ f₂ => by
        have h1 := (hlimVal f₁).add (hlimVal f₂)
        have h2 : (fun F => evalF F (f₁ + f₂)) = (fun F => evalF F f₁ + evalF F f₂) := by
          ext F
          change mF F (pullbackBCF Subtype.val f₁ + pullbackBCF Subtype.val f₂) =
            mF F (pullbackBCF Subtype.val f₁) + mF F (pullbackBCF Subtype.val f₂)
          exact map_add (mF F) _ _
        rw [← h2] at h1
        exact tendsto_nhds_unique (hlimVal (f₁ + f₂)) h1
      map_smul' := fun c f => by
        have h1 := (hlimVal f).const_mul c
        have h2 : (fun F => evalF F (c • f)) = (fun F => c * evalF F f) := by
          ext F
          change mF F (c • pullbackBCF Subtype.val f) = c * mF F (pullbackBCF Subtype.val f)
          rw [map_smul, smul_eq_mul]
        rw [← h2] at h1
        exact tendsto_nhds_unique (hlimVal (c • f)) h1 }
  refine ⟨m, ?_, ?_, ?_⟩
  · have hconst : (fun F : Finset G => evalF F (BoundedContinuousFunction.const G 1)) = fun _ => (1 : ℂ) := by
      ext F; exact hmF1 F
    have h1 := hlimVal (BoundedContinuousFunction.const G 1)
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · intro f hf
    let S : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.im = 0}
    have hSclosed : IsClosed S :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    have hmem : ∀ F : Finset G, evalF F f ∈ S := fun F => hmFpos F _ (fun x => hf x.1)
    exact hSclosed.mem_of_tendsto (hlimVal f) (Filter.Eventually.of_forall hmem)
  · intro g f
    have hev : ∀ᶠ (F : Finset G) in (𝒰 : Filter (Finset G)),
        evalF F (leftTranslateDisc g f) = evalF F f := by
      apply h𝒰_le
      exact Filter.eventually_atTop.mpr ⟨{g}, fun F hF => by
        have hg : g ∈ H_of F := Subgroup.subset_closure (hF (Finset.mem_singleton_self g))
        have htr : pullbackBCF (Subtype.val : H_of F → G) (leftTranslateDisc g f) =
            leftTranslateDisc ⟨g, hg⟩ (pullbackBCF (Subtype.val : H_of F → G) f) := by
          let : TopologicalSpace (H_of F) := ⊥
          exact BoundedContinuousFunction.ext fun _ => rfl
        change mF F (pullbackBCF Subtype.val (leftTranslateDisc g f)) =
          mF F (pullbackBCF Subtype.val f)
        rw [htr, hmFinv F]⟩
    exact tendsto_nhds_unique ((hlimVal (leftTranslateDisc g f)).congr' hev) (hlimVal f)

/-- Contrapositive of `isAmenableGroup_of_fg_amenable`: every nonamenable group contains a
finitely generated nonamenable subgroup. -/
theorem exists_fg_not_amenable {G : Type*} [Group G] (hnot : ¬ IsAmenableGroup G) :
    ∃ H : Subgroup G, Group.FG H ∧ ¬ IsAmenableGroup H := by
  by_contra hall
  push Not at hall
  exact hnot (isAmenableGroup_of_fg_amenable hall)

/-- Every commutative group is amenable (via Følner box averages over `Fin k → Fin (N + 1)`
and an ultrafilter limit). -/
theorem isAmenableGroup_of_comm {G : Type*} [Group G] (hcomm : ∀ x y : G, x * y = y * x) :
    IsAmenableGroup G := by
  apply isAmenableGroup_of_fg_amenable
  intro H hHfg
  let : TopologicalSpace H := ⊥
  let : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b => by ext; exact hcomm a.1 b.1 }
  obtain ⟨S, hS⟩ := hHfg
  let k := S.card
  let gen : Fin k → H := fun i => (S.equivFin.symm i).1
  let boxElem (N : ℕ) (v : Fin k → Fin (N + 1)) : H :=
    ∏ i : Fin k, (gen i) ^ (v i).1
  have hbox_mul : ∀ (N : ℕ) (i₀ : Fin k) (v : Fin k → Fin (N + 1))
      (hv : (v i₀).1 + 1 < N + 1),
      gen i₀ * boxElem N v = boxElem N (Function.update v i₀ ⟨(v i₀).1 + 1, hv⟩) := by
    intro N i₀ v hv
    dsimp only [boxElem]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (gen i) ^ (v i).1) (Finset.mem_univ i₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => (gen i) ^ ((Function.update v i₀ ⟨(v i₀).1 + 1, hv⟩) i).1) (Finset.mem_univ i₀)]
    rw [← mul_assoc, ← pow_succ']
    congr 1
    · simp [Function.update_self]
    · apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hne]
  let avg (N : ℕ) (f : H →ᵇ ℂ) : ℂ :=
    (∑ v : Fin k → Fin (N + 1), f (boxElem N v)) / (((N + 1 : ℕ) : ℂ) ^ k)
  have havg_norm : ∀ (N : ℕ) (f : H →ᵇ ℂ), ‖avg N f‖ ≤ ‖f‖ := by
    intro N f
    dsimp only [avg]
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hden_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hden_pos]
    calc ‖∑ v : Fin k → Fin (N + 1), f (boxElem N v)‖
        ≤ ∑ v : Fin k → Fin (N + 1), ‖f (boxElem N v)‖ := norm_sum_le _ _
      _ ≤ ∑ _v : Fin k → Fin (N + 1), ‖f‖ := Finset.sum_le_sum fun v _ => f.norm_coe_le_norm _
      _ = (Fintype.card (Fin k → Fin (N + 1)) : ℝ) * ‖f‖ := by simp
      _ = ((N + 1 : ℕ) : ℝ) ^ k * ‖f‖ := by simp [Fintype.card_pi]
      _ = ‖f‖ * ((N + 1 : ℕ) : ℝ) ^ k := mul_comm _ _
  -- Translation invariance of `avg N` on each generator `gen i₀`: error `≤ 2 ‖f‖ / (N + 1)`!
  have havg_gen : ∀ (N : ℕ) (i₀ : Fin k) (f : H →ᵇ ℂ),
      ‖avg N (leftTranslateDisc (gen i₀)⁻¹ f) - avg N f‖ ≤ 2 * ‖f‖ / (N + 1 : ℝ) := by
    intro N i₀ f
    let : DecidableEq (Fin k) := inferInstance
    let shift : (Fin k → Fin (N + 1)) → (Fin k → Fin (N + 1)) :=
      fun v => Function.update v i₀ ⟨((v i₀).1 + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
    have hshift_bij : Function.Bijective shift := by
      let unshift : (Fin k → Fin (N + 1)) → (Fin k → Fin (N + 1)) :=
        fun v => Function.update v i₀ ⟨((v i₀).1 + N) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
      refine Function.bijective_iff_has_inverse.mpr ⟨unshift, ?_, ?_⟩
      · intro v; funext i
        by_cases hi : i = i₀
        · subst hi; simp only [unshift, shift, Function.update_self]; ext
          have hv := (v i).2
          have hmod : (((v i).1 + 1) % (N + 1) + N) % (N + 1) = (v i).1 := by
            have h1 : (((v i).1 + 1) % (N + 1) + N) % (N + 1) = ((v i).1 + 1 + N) % (N + 1) := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h1, show (v i).1 + 1 + N = (v i).1 + (N + 1) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hv]
          exact hmod
        · simp [unshift, shift, Function.update_of_ne hi]
      · intro v; funext i
        by_cases hi : i = i₀
        · subst hi; simp only [unshift, shift, Function.update_self]; ext
          have hv := (v i).2
          have hmod : (((v i).1 + N) % (N + 1) + 1) % (N + 1) = (v i).1 := by
            have h1 : (((v i).1 + N) % (N + 1) + 1) % (N + 1) = ((v i).1 + N + 1) % (N + 1) := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h1, show (v i).1 + N + 1 = (v i).1 + (N + 1) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hv]
          exact hmod
        · simp [unshift, shift, Function.update_of_ne hi]
    have hsum_shift : ∑ v : Fin k → Fin (N + 1), f (boxElem N (shift v)) =
        ∑ v : Fin k → Fin (N + 1), f (boxElem N v) :=
      Fintype.sum_bijective shift hshift_bij _ _ (fun _ => rfl)
    dsimp only [avg]
    rw [← sub_div, ← hsum_shift, ← Finset.sum_sub_distrib, norm_div, norm_pow, Complex.norm_natCast]
    have hden_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ k := by positivity
    have hdiff_zero : ∀ v : Fin k → Fin (N + 1), (v i₀).1 < N →
        leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v) - f (boxElem N (shift v)) = 0 := by
      intro v hv
      have hv' : (v i₀).1 + 1 < N + 1 := by omega
      have hsh : shift v = Function.update v i₀ ⟨(v i₀).1 + 1, hv'⟩ := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [shift, Nat.mod_eq_of_lt hv']
        · simp [shift, Function.update_of_ne hi]
      rw [hsh]
      change f ((gen i₀)⁻¹⁻¹ * boxElem N v) - f (boxElem N (Function.update v i₀ ⟨(v i₀).1 + 1, hv'⟩)) = 0
      rw [inv_inv, hbox_mul N i₀ v hv', sub_self]
    let bdry : Finset (Fin k → Fin (N + 1)) :=
      Finset.univ.filter (fun v => (v i₀).1 = N)
    have hsum_bdry : ∑ v : Fin k → Fin (N + 1),
        (leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v) - f (boxElem N (shift v))) =
        ∑ v ∈ bdry, (leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v) - f (boxElem N (shift v))) := by
      rw [← Finset.sum_subset (Finset.subset_univ bdry)]
      intro v _ hv
      have hne : (v i₀).1 ≠ N := by simpa [bdry] using hv
      have hlt : (v i₀).1 < N := by have := (v i₀).2; omega
      exact hdiff_zero v hlt
    rw [hsum_bdry]
    have hbdry_card : (bdry.card : ℝ) * (N + 1 : ℝ) = ((N + 1 : ℕ) : ℝ) ^ k := by
      have hk_pos : 0 < k := Fin.pos i₀
      -- Bijection between `bdry × Fin (N + 1)` and `Fin k → Fin (N + 1)`
      have hcard_eq : bdry.card * (N + 1) = Fintype.card (Fin k → Fin (N + 1)) := by
        have hbij : (bdry ×ˢ (Finset.univ : Finset (Fin (N + 1)))).card =
            (Finset.univ : Finset (Fin k → Fin (N + 1))).card := by
          refine Finset.card_bij (fun p _ => Function.update p.1 i₀ p.2) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ heq
            have hp1_eq : (p₁.1 i₀).1 = N := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
            have hp2_eq : (p₂.1 i₀).1 = N := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
            have h2 : p₁.2 = p₂.2 := by
              have := congrFun heq i₀; simpa [Function.update_self] using this
            have h1 : p₁.1 = p₂.1 := by
              funext i
              by_cases hi : i = i₀
              · subst hi; ext; omega
              · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
            exact Prod.ext h1 h2
          · intro w _
            refine ⟨(Function.update w i₀ ⟨N, Nat.lt_succ_self N⟩, w i₀), ?_, ?_⟩
            · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
                Finset.mem_univ _⟩
            · funext i
              by_cases hi : i = i₀
              · subst hi; simp
              · simp [Function.update_of_ne hi]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hbij
        simpa using hbij
      have hcard_rhs : Fintype.card (Fin k → Fin (N + 1)) = (N + 1) ^ k := by simp
      rw [hcard_rhs] at hcard_eq
      exact_mod_cast hcard_eq
    have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hnorm_sum : ‖∑ v ∈ bdry, (leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v) - f (boxElem N (shift v)))‖ ≤
        (bdry.card : ℝ) * (2 * ‖f‖) := by
      calc ‖∑ v ∈ bdry, (leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v) - f (boxElem N (shift v)))‖
          ≤ ∑ v ∈ bdry, ‖leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v) - f (boxElem N (shift v))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _v ∈ bdry, (2 * ‖f‖) := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc ‖leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v) - f (boxElem N (shift v))‖
                ≤ ‖leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v)‖ + ‖f (boxElem N (shift v))‖ :=
                  norm_sub_le _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
              _ = 2 * ‖f‖ := by ring
        _ = (bdry.card : ℝ) * (2 * ‖f‖) := by simp
    rw [div_le_div_iff₀ hden_pos hNpos]
    calc ‖∑ v ∈ bdry, (leftTranslateDisc (gen i₀)⁻¹ f (boxElem N v) - f (boxElem N (shift v)))‖ * (N + 1 : ℝ)
        ≤ ((bdry.card : ℝ) * (2 * ‖f‖)) * (N + 1 : ℝ) := mul_le_mul_of_nonneg_right hnorm_sum hNpos.le
      _ = 2 * ‖f‖ * ((bdry.card : ℝ) * (N + 1 : ℝ)) := by ring
      _ = 2 * ‖f‖ * ((N + 1 : ℕ) : ℝ) ^ k := by rw [hbdry_card]
  -- Take a nonprincipal ultrafilter limit of `avg N` as `N → ∞`.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (Filter.atTop : Filter ℕ)
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  have hex_lim : ∀ f : H →ᵇ ℂ, ∃ z : ℂ,
      Filter.Tendsto (fun N : ℕ => avg N f) (𝒰 : Filter ℕ) (nhds z) := by
    intro f
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) ‖f‖) := isCompact_closedBall 0 _
    have hmem : ∀ N : ℕ, avg N f ∈ Metric.closedBall (0 : ℂ) ‖f‖ := by
      intro N
      rw [Metric.mem_closedBall, dist_zero_right]
      exact havg_norm N f
    obtain ⟨z, _, hz⟩ := hcomp.ultrafilter_le_nhds (𝒰.map (fun N => avg N f))
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem)))
    exact ⟨z, hz⟩
  choose limVal hlimVal using hex_lim
  let m : (H →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := limVal
      map_add' := fun f₁ f₂ => by
        have h1 := (hlimVal f₁).add (hlimVal f₂)
        have h2 : (fun N => avg N (f₁ + f₂)) = (fun N => avg N f₁ + avg N f₂) := by
          ext N; simp [avg, Finset.sum_add_distrib, add_div]
        rw [← h2] at h1
        exact tendsto_nhds_unique (hlimVal (f₁ + f₂)) h1
      map_smul' := fun c f => by
        have h1 := (hlimVal f).const_mul c
        have h2 : (fun N => avg N (c • f)) = (fun N => c * avg N f) := by
          ext N; simp [avg, ← Finset.mul_sum, mul_div_assoc]
        rw [← h2] at h1
        exact tendsto_nhds_unique (hlimVal (c • f)) h1 }
  have hm1 : m (BoundedContinuousFunction.const H 1) = 1 := by
    have hconst : (fun N : ℕ => avg N (BoundedContinuousFunction.const H 1)) = fun _ => (1 : ℂ) := by
      ext N
      dsimp only [avg]
      have hne : ((N + 1 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast Nat.succ_ne_zero N)
      simp [Fintype.card_pi, div_self hne]
    have h1 := hlimVal (BoundedContinuousFunction.const H 1)
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hmpos : ∀ f : H →ᵇ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      0 ≤ (m f).re ∧ (m f).im = 0 := by
    intro f hf
    let T : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.im = 0}
    have hTclosed : IsClosed T :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    refine hTclosed.mem_of_tendsto (hlimVal f) (Filter.Eventually.of_forall fun N => ?_)
    dsimp only [avg, T]
    have hden : (((N + 1 : ℕ) : ℂ) ^ k) = ((((N + 1 : ℕ) : ℝ) ^ k : ℝ) : ℂ) := by norm_cast
    have hden_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ k := by positivity
    rw [Set.mem_ofPred_eq, hden, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.re_sum, Complex.im_sum]
    exact ⟨div_nonneg (Finset.sum_nonneg fun v _ => (hf _).1) hden_pos.le,
      by simp [fun v => (hf (boxElem N v)).2]⟩
  -- Invariance on generators `(gen i₀)⁻¹`, hence on `Subgroup.closure S = ⊤ = H`.
  have hinv_gen_inv : ∀ (i₀ : Fin k) (f : H →ᵇ ℂ), m (leftTranslateDisc (gen i₀)⁻¹ f) = m f := by
    intro i₀ f
    have hdiff_lim : Filter.Tendsto (fun N : ℕ => avg N (leftTranslateDisc (gen i₀)⁻¹ f) - avg N f)
        (𝒰 : Filter ℕ) (nhds (m (leftTranslateDisc (gen i₀)⁻¹ f) - m f)) :=
      (hlimVal (leftTranslateDisc (gen i₀)⁻¹ f)).sub (hlimVal f)
    have hzero : Filter.Tendsto (fun N : ℕ => avg N (leftTranslateDisc (gen i₀)⁻¹ f) - avg N f)
        (𝒰 : Filter ℕ) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => havg_gen N i₀ f) ?_
      have h1 : Filter.Tendsto (fun N : ℕ => 2 * ‖f‖ / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
      exact h1.mono_left h𝒰_le
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hzero)
  have hinv_all : ∀ (g : H) (f : H →ᵇ ℂ), m (leftTranslateDisc g f) = m f := by
    -- The invariant elements form a subgroup containing `S`.
    let Inv : Subgroup H :=
      { carrier := {g : H | ∀ f : H →ᵇ ℂ, m (leftTranslateDisc g f) = m f}
        mul_mem' := fun {a b} ha hb f => by
          have hcomp : leftTranslateDisc (a * b) f = leftTranslateDisc a (leftTranslateDisc b f) := by
            ext x
            change f ((a * b)⁻¹ * x) = f (b⁻¹ * (a⁻¹ * x))
            rw [mul_inv_rev, mul_assoc]
          rw [hcomp, ha, hb]
        one_mem' := fun f => by
          have h1 : leftTranslateDisc (1 : H) f = f := by ext x; simp [leftTranslateDisc]
          rw [h1]
        inv_mem' := fun {a} ha f => by
          have h1 : leftTranslateDisc a (leftTranslateDisc a⁻¹ f) = f := by
            ext x
            change f (a⁻¹⁻¹ * (a⁻¹ * x)) = f x
            rw [inv_inv, mul_inv_cancel_left]
          have := ha (leftTranslateDisc a⁻¹ f)
          rw [h1] at this
          exact this.symm }
    have hS_sub : (S : Set H) ⊆ Inv := by
      intro x hx
      let i₀ : Fin k := S.equivFin ⟨x, hx⟩
      have hxi : gen i₀ = x := by simp [gen, i₀]
      have hmem_inv : (gen i₀)⁻¹ ∈ Inv := fun f => hinv_gen_inv i₀ f
      have hmem : gen i₀ ∈ Inv := by simpa using Inv.inv_mem hmem_inv
      rwa [hxi] at hmem
    have htop : (⊤ : Subgroup H) ≤ Inv := by
      intro g _
      have hmem_s : g ∈ Subsemigroup.closure (S : Set H) := by
        rw [hS]; trivial
      have hle : Subsemigroup.closure (S : Set H) ≤ Inv.toSubsemigroup :=
        Subsemigroup.closure_le.mpr hS_sub
      exact hle hmem_s
    intro g f
    exact htop (Subgroup.mem_top g) f
  exact ⟨m, hm1, hmpos, hinv_all⟩

/-- Every virtually abelian group is amenable. -/
theorem isAmenableGroup_of_virtuallyAbelian {G : Type*} [Group G] (h : IsVirtuallyAbelian G) :
    IsAmenableGroup G := by
  obtain ⟨A, hAcomm, hAfin⟩ := h
  have := hAfin
  exact isAmenableGroup_of_finiteIndex A (isAmenableGroup_of_comm hAcomm)

end SubgroupsCAT0Tits
