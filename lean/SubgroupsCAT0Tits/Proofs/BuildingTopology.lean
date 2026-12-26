-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubgroupsCAT0Tits.Proofs.VisualBoundary
public import SubgroupsCAT0Tits.Proofs.WeylBuilding

/-!
# Ping-Pong, Spherical Barycenter, Cone Topology on Chambers (Lemma 3.1), and Leading Sequences (Lemma 3.3)

This module proves:
- `freeGroup2_injective_of_pingPong`: elementary ping-pong lemma for `FreeGroup (Fin 2)`
- `spherical_barycenter_spec`: unique spherical barycenter fixed-point lemma (for Prop. 3.5 Step 5)
- `BuildingData`: chamber space `Ch`, point extraction `chamberPt`, finite-index type-preserving
  normal subgroup `G₀`, and full limit set of `G₀`
- **Lemma 3.1** (`lemma_3_1_1`–`lemma_3_1_4`): continuity of `θ`, compactness/first-countability
  of `Ch` and continuity of `C ↦ C(s)`, closedness of fixed-type galleries, openness of `Opp`
- **Lemma 3.3** (`lemma_3_3_1a`–`lemma_3_3_2b`): contraction along leading sequences and existence
  of leading sequences from/to any chamber
-/

@[expose] public section

namespace SubgroupsCAT0Tits.Building

open Filter Topology SubgroupsCAT0Tits.Boundary SubgroupsCAT0Tits.WeylBuilding

/-! ### 1. Elementary Ping-Pong Lemma for `FreeGroup (Fin 2)` -/

section PingPong

lemma freeGroup2_injective_of_pingPong {G α : Type*} [Group G]
    (act : G → α → α) (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (a b : G) (E : α) (U₁ U₂ U₃ U₄ : Set α)
    (hE₁ : E ∉ U₁) (hE₂ : E ∉ U₂) (hE₃ : E ∉ U₃) (hE₄ : E ∉ U₄)
    (ha : ∀ x, x = E ∨ x ∈ U₁ ∨ x ∈ U₃ ∨ x ∈ U₄ → act a x ∈ U₁)
    (ha' : ∀ x, x = E ∨ x ∈ U₂ ∨ x ∈ U₃ ∨ x ∈ U₄ → act a⁻¹ x ∈ U₂)
    (hb : ∀ x, x = E ∨ x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ U₃ → act b x ∈ U₃)
    (hb' : ∀ x, x = E ∨ x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ U₄ → act b⁻¹ x ∈ U₄) :
    Function.Injective (FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b)) := by
  let φ : FreeGroup (Fin 2) →* G := FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b)
  let letter : Fin 2 × Bool → G := fun p =>
    match p with
    | (0, true) => a
    | (0, false) => a⁻¹
    | (1, true) => b
    | (1, false) => b⁻¹
  let target : Fin 2 × Bool → Set α := fun p =>
    match p with
    | (0, true) => U₁
    | (0, false) => U₂
    | (1, true) => U₃
    | (1, false) => U₄
  have hE_not : ∀ p : Fin 2 × Bool, E ∉ target p := by
    rintro ⟨i, s⟩; fin_cases i <;> cases s <;> simpa [target]
  have hstep_E : ∀ p : Fin 2 × Bool, act (letter p) E ∈ target p := by
    rintro ⟨i, s⟩; fin_cases i <;> cases s
    · exact ha' E (Or.inl rfl)
    · exact ha E (Or.inl rfl)
    · exact hb' E (Or.inl rfl)
    · exact hb E (Or.inl rfl)
  have hstep_ne : ∀ (p q : Fin 2 × Bool), q ≠ (p.1, !p.2) →
      ∀ x ∈ target q, act (letter p) x ∈ target p := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hne x hx
    fin_cases i <;> cases s <;> fin_cases j <;> cases t
    all_goals simp only [target, letter] at hx ⊢
    · exact ha' x (Or.inr (Or.inl hx))
    · exact absurd rfl hne
    · exact ha' x (Or.inr (Or.inr (Or.inr hx)))
    · exact ha' x (Or.inr (Or.inr (Or.inl hx)))
    · exact absurd rfl hne
    · exact ha x (Or.inr (Or.inl hx))
    · exact ha x (Or.inr (Or.inr (Or.inr hx)))
    · exact ha x (Or.inr (Or.inr (Or.inl hx)))
    · exact hb' x (Or.inr (Or.inr (Or.inl hx)))
    · exact hb' x (Or.inr (Or.inl hx))
    · exact hb' x (Or.inr (Or.inr (Or.inr hx)))
    · exact absurd rfl hne
    · exact hb x (Or.inr (Or.inr (Or.inl hx)))
    · exact hb x (Or.inr (Or.inl hx))
    · exact absurd rfl hne
    · exact hb x (Or.inr (Or.inr (Or.inr hx)))
  have hφ_mk : ∀ L : List (Fin 2 × Bool),
      φ (FreeGroup.mk L) = (L.map letter).prod := by
    intro L
    induction L with
    | nil => simp [φ]
    | cons p rest ih =>
      have hcons : FreeGroup.mk (p :: rest) = FreeGroup.mk [p] * FreeGroup.mk rest := rfl
      rw [hcons, map_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      rcases p with ⟨i, s⟩
      fin_cases i <;> cases s
      · change φ (FreeGroup.of 0)⁻¹ = a⁻¹; simp [φ]
      · change φ (FreeGroup.of 0) = a; simp [φ]
      · change φ (FreeGroup.of 1)⁻¹ = b⁻¹; simp [φ]
      · change φ (FreeGroup.of 1) = b; simp [φ]
  have hred_hit : ∀ (p : Fin 2 × Bool) (rest : List (Fin 2 × Bool)),
      FreeGroup.IsReduced (p :: rest) →
      act (φ (FreeGroup.mk (p :: rest))) E ∈ target p := by
    intro p rest
    induction rest generalizing p with
    | nil =>
      intro _
      rw [hφ_mk]; simp [hstep_E p]
    | cons q tail ih =>
      intro hred
      have hred_tail : FreeGroup.IsReduced (q :: tail) :=
        List.isChain_cons_cons.mp hred |>.2
      have hpair : q ≠ (p.1, !p.2) := by
        have hrel := (List.isChain_cons_cons.mp hred).1
        intro heq
        rw [heq] at hrel
        simp at hrel
      have hsub := ih q hred_tail
      rw [hφ_mk, List.map_cons, List.prod_cons, hact_mul, ← hφ_mk]
      exact hstep_ne p q hpair _ hsub
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  let L := FreeGroup.toWord w
  have hL_red : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hL_mk : FreeGroup.mk L = w := FreeGroup.mk_toWord
  cases hL : L with
  | nil =>
    rw [hL] at hL_mk
    exact hne hL_mk.symm
  | cons p rest =>
    rw [hL] at hL_red hL_mk
    have hhit := hred_hit p rest hL_red
    rw [hL_mk, hw, hact_one] at hhit
    exact hE_not p hhit

end PingPong

/-! ### 2. Spherical Barycenter Fixed-Point Lemma (for Proposition 3.5 Step 5) -/

section SphericalBarycenter

lemma cos_sphereDist {d : ℕ} (u v : SphereVec d) :
    Real.cos (sphereDist u v) = inner ℝ u.1 v.1 := by
  unfold sphereDist
  have h1 : |inner ℝ u.1 v.1| ≤ 1 := by
    calc |inner ℝ u.1 v.1| ≤ ‖u.1‖ * ‖v.1‖ := abs_real_inner_le_norm u.1 v.1
      _ = 1 := by rw [u.2, v.2, mul_one]
  exact Real.cos_arccos (abs_le.mp h1).1 (abs_le.mp h1).2

lemma sphereDist_eq_zero_iff {d : ℕ} (u v : SphereVec d) :
    sphereDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hc : inner ℝ u.1 v.1 = 1 := by
      have := cos_sphereDist u v; rw [h, Real.cos_zero] at this; exact this.symm
    have hsq : ‖u.1 - v.1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, u.2, v.2, hc]; ring
    have hnorm : ‖u.1 - v.1‖ = 0 := sq_eq_zero_iff.mp hsq
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  · rintro rfl
    unfold sphereDist
    have h1 : inner ℝ u.1 u.1 = 1 := by rw [real_inner_self_eq_norm_sq, u.2, one_pow]
    rw [h1, Real.arccos_one]

lemma sphereDist_symm {d : ℕ} (u v : SphereVec d) : sphereDist u v = sphereDist v u := by
  unfold sphereDist; rw [real_inner_comm]

lemma sphereDist_nonneg {d : ℕ} (u v : SphereVec d) : 0 ≤ sphereDist u v :=
  Real.arccos_nonneg _

lemma sphereDist_le_pi {d : ℕ} (u v : SphereVec d) : sphereDist u v ≤ Real.pi :=
  Real.arccos_le_pi _

lemma sphereDist_eq_pi_iff {d : ℕ} (u v : SphereVec d) :
    sphereDist u v = Real.pi ↔ v.1 = -u.1 := by
  constructor
  · intro h
    have hc : inner ℝ u.1 v.1 = -1 := by
      have := cos_sphereDist u v; rw [h, Real.cos_pi] at this; exact this.symm
    have hsq : ‖v.1 + u.1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, u.2, v.2, real_inner_comm, hc]; ring
    have hnorm : ‖v.1 + u.1‖ = 0 := sq_eq_zero_iff.mp hsq
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hnorm)
  · intro h
    unfold sphereDist
    rw [h, inner_neg_right, real_inner_self_eq_norm_sq, u.2, one_pow, Real.arccos_neg_one]

lemma sphereDist_applyOrth {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u v : SphereVec d) :
    sphereDist (applyOrth w u) (applyOrth w v) = sphereDist u v := by
  unfold sphereDist applyOrth
  simp [w.inner_map_map]

lemma continuous_sphereDist {d : ℕ} :
    Continuous (fun p : SphereVec d × SphereVec d => sphereDist p.1 p.2) :=
  Real.continuous_arccos.comp
    ((continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd))

/-- If `V₀ : Finset (SphereVec d)` is nonempty with pairwise inner products `≥ 0`, then its
sum `S = ∑ v ∈ V₀, v.1` is nonzero, its normalization `c₀ = ‖S‖⁻¹ • S` lies in every
spherically convex set `K` containing `V₀`, and `c₀` is the unique maximizer of
`u ↦ ∑ v ∈ V₀, cos (sphereDist u v)` on `SphereVec d`. -/
lemma spherical_barycenter_spec {d : ℕ} (V₀ : Finset (SphereVec d)) (hVne : V₀.Nonempty)
    (hnonneg : ∀ u ∈ V₀, ∀ v ∈ V₀, 0 ≤ inner ℝ u.1 v.1) :
    let S : EuclideanSpace ℝ (Fin d) := ∑ v ∈ V₀, v.1
    0 < ‖S‖ ∧
    ∃ c₀ : SphereVec d,
      c₀.1 = ‖S‖⁻¹ • S ∧
      (∀ K : Set (SphereVec d), IsSphericallyConvex K → (∀ v ∈ V₀, v ∈ K) → c₀ ∈ K) ∧
      (∀ u : SphereVec d, ∑ v ∈ V₀, Real.cos (sphereDist u v) ≤ ‖S‖) ∧
      (∀ u : SphereVec d, ∑ v ∈ V₀, Real.cos (sphereDist u v) = ‖S‖ → u = c₀) := by
  classical
  intro S
  have hS_sq : (1 : ℝ) ≤ inner ℝ S S := by
    dsimp [S]
    rw [sum_inner]
    simp_rw [inner_sum]
    have hdiag : (1 : ℝ) ≤ ∑ x ∈ V₀, inner ℝ x.1 x.1 := by
      have h1 : ∀ x ∈ V₀, inner ℝ x.1 x.1 = (1 : ℝ) := fun x _ => by
        rw [real_inner_self_eq_norm_sq, x.2, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.Nonempty.card_pos hVne
    calc (1 : ℝ) ≤ ∑ x ∈ V₀, inner ℝ x.1 x.1 := hdiag
      _ ≤ ∑ x ∈ V₀, ∑ y ∈ V₀, inner ℝ x.1 y.1 := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact Finset.single_le_sum (fun y hy => hnonneg x hx y hy) hx
  have hS_pos : 0 < ‖S‖ := by
    rw [real_inner_self_eq_norm_sq] at hS_sq
    nlinarith [norm_nonneg S]
  let c₀ : SphereVec d := ⟨‖S‖⁻¹ • S, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), inv_mul_cancel₀ hS_pos.ne']⟩
  refine ⟨hS_pos, c₀, rfl, ?_, ?_, ?_⟩
  · -- Membership in every spherically convex set `K` containing `V₀`: induction on `V₀`.
    intro K hK hVK
    suffices h : ∀ (T : Finset (SphereVec d)), T.Nonempty →
        (∀ u ∈ T, ∀ v ∈ T, 0 ≤ inner ℝ u.1 v.1) → (∀ v ∈ T, v ∈ K) →
        ∀ (w : SphereVec d), (∃ c : ℝ, 0 < c ∧ w.1 = c • ∑ v ∈ T, v.1) → w ∈ K by
      exact h V₀ hVne hnonneg hVK c₀ ⟨‖S‖⁻¹, inv_pos.mpr hS_pos, rfl⟩
    intro T
    induction T using Finset.induction with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | insert a T' ha ih =>
      intro _ hnn hTK w ⟨c, hcpos, hw⟩
      by_cases hT' : T'.Nonempty
      · have hnn' : ∀ u ∈ T', ∀ v ∈ T', 0 ≤ inner ℝ u.1 v.1 :=
          fun u hu v hv => hnn u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
        let S' : EuclideanSpace ℝ (Fin d) := ∑ v ∈ T', v.1
        have hS'_sq : (1 : ℝ) ≤ inner ℝ S' S' := by
          dsimp [S']
          rw [sum_inner]; simp_rw [inner_sum]
          have hdiag : (1 : ℝ) ≤ ∑ x ∈ T', inner ℝ x.1 x.1 := by
            have h1 : ∀ x ∈ T', inner ℝ x.1 x.1 = (1 : ℝ) := fun x _ => by
              rw [real_inner_self_eq_norm_sq, x.2, one_pow]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.Nonempty.card_pos hT'
          exact hdiag.trans (Finset.sum_le_sum fun x hx =>
            Finset.single_le_sum (fun y hy => hnn' x hx y hy) hx)
        have hS'_pos : 0 < ‖S'‖ := by
          rw [real_inner_self_eq_norm_sq] at hS'_sq; nlinarith [norm_nonneg S']
        let u' : SphereVec d := ⟨‖S'‖⁻¹ • S', by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS'_pos.le),
            inv_mul_cancel₀ hS'_pos.ne']⟩
        have hu'_K : u' ∈ K := ih hT' hnn' (fun v hv => hTK v (Finset.mem_insert_of_mem hv)) u'
          ⟨‖S'‖⁻¹, inv_pos.mpr hS'_pos, rfl⟩
        have ha_K : a ∈ K := hTK a (Finset.mem_insert_self a T')
        have ha_inner : 0 ≤ inner ℝ a.1 u'.1 := by
          dsimp [u', S']
          rw [inner_smul_right, inner_sum]
          exact mul_nonneg (inv_nonneg.mpr hS'_pos.le)
            (Finset.sum_nonneg fun v hv => hnn a (Finset.mem_insert_self _ _) v
              (Finset.mem_insert_of_mem hv))
        have hne_anti : a.1 + u'.1 ≠ 0 := by
          intro h0
          have h1 : inner ℝ a.1 (a.1 + u'.1) = 0 := by rw [h0, inner_zero_right]
          rw [inner_add_right, real_inner_self_eq_norm_sq, a.2, one_pow] at h1
          linarith
        let t : ℝ := ‖S'‖ / (1 + ‖S'‖)
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg hS'_pos.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have hcomb : w.1 = (c * (1 + ‖S'‖)) • ((1 - t) • a.1 + t • u'.1) := by
          have h1 : 1 - t = 1 / (1 + ‖S'‖) := by dsimp [t]; field_simp; ring
          have h2 : (1 + ‖S'‖) • ((1 - t) • a.1 + t • u'.1) = a.1 + S' := by
            rw [h1, smul_add, smul_smul, smul_smul]
            have hc1 : (1 + ‖S'‖) * (1 / (1 + ‖S'‖)) = 1 := by field_simp
            have hc2 : (1 + ‖S'‖) * t = ‖S'‖ := by dsimp [t]; field_simp
            rw [hc1, one_smul, hc2]
            dsimp [u']
            rw [smul_smul, mul_inv_cancel₀ hS'_pos.ne', one_smul]
          rw [mul_smul, h2]
          simpa [S', Finset.sum_insert ha] using hw
        exact hK a ha_K u' hu'_K hne_anti t ht01 w ⟨c * (1 + ‖S'‖), by positivity, hcomb⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hT'
        subst hT'
        simp at hw
        have hc1 : c = 1 := by
          have hnorm := congrArg norm hw
          rw [w.2, norm_smul, Real.norm_of_nonneg hcpos.le, a.2, mul_one] at hnorm
          exact hnorm.symm
        have hwa : w = a := Subtype.ext (by rw [hw, hc1, one_smul])
        rw [hwa]
        exact hTK a (Finset.mem_insert_self _ _)
  · intro u
    have hsum : ∑ v ∈ V₀, Real.cos (sphereDist u v) = inner ℝ u.1 S := by
      simp_rw [cos_sphereDist, ← inner_sum]; rfl
    rw [hsum]
    calc inner ℝ u.1 S ≤ ‖u.1‖ * ‖S‖ := real_inner_le_norm u.1 S
      _ = ‖S‖ := by rw [u.2, one_mul]
  · intro u hu
    have hsum : ∑ v ∈ V₀, Real.cos (sphereDist u v) = inner ℝ u.1 S := by
      simp_rw [cos_sphereDist, ← inner_sum]; rfl
    rw [hsum] at hu
    have hinner_c0 : inner ℝ u.1 c₀.1 = 1 := by
      dsimp [c₀]; rw [inner_smul_right, hu, inv_mul_cancel₀ hS_pos.ne']
    have hsq : ‖u.1 - c₀.1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, u.2, c₀.2, hinner_c0]; ring
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))

end SphericalBarycenter

/-! ### 3. Unpacked Building Context, Lemma 3.1, and Lemma 3.3 -/

/-- Bundled building data extracted from `IsThickSphericalBuilding` and `SphericalBuildingWeylTheory`
for cleaner lemma signatures across Lemmas 3.1, 3.3, 3.4, Proposition 3.5, Lemma 3.6, and Thm 1.5. -/
structure BuildingData {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X]
    (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (o : X) where
  d : ℕ
  W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
  A : Set (SphereVec d → GeodesicRay o)
  hA : IsKleinerLeebThickAtlas titsAngle W A
  v₀ : SphereVec d
  hv₀ : IsRegularVec W v₀
  t : modelChamber W v₀
  op : modelChamber W v₀ → modelChamber W v₀
  M : CoxeterMatrix (Fin d)
  cs : CoxeterSystem M W
  θ : GeodesicRay o → modelChamber W v₀
  δ : BuildingChambers A (modelChamber W v₀) → BuildingChambers A (modelChamber W v₀) → W
  ht_reg : IsRegularVec W t.1
  hΔ_acute : ∀ u v : modelChamber W v₀, 0 ≤ inner ℝ u.1.1 v.1.1
  hop_inv : ∀ s, op (op s) = s
  hop_iso : ∀ u v, sphereDist (op u).1 (op v).1 = sphereDist u.1 v.1
  ht_max : ∀ (w : W) (s : modelChamber W v₀),
    inner ℝ t.1.1 (applyOrth w.1 s.1).1 ≤ inner ℝ t.1.1 s.1.1 ∧
    (inner ℝ t.1.1 (applyOrth w.1 s.1).1 = inner ℝ t.1.1 s.1.1 → applyOrth w.1 s.1 = s.1)
  hAut_fin : Finite {f : modelChamber W v₀ ≃ modelChamber W v₀ |
    ∀ u v, sphereDist (f u).1 (f v).1 = sphereDist u.1 v.1}
  hθ_lip : ∀ x y, sphereDist (θ x).1 (θ y).1 ≤ titsAngle x y
  hθ_orb : ∀ ι ∈ A, ∀ u : SphereVec d, ∃ w ∈ W, (θ (ι u)).1 = applyOrth w u
  hθ_chart : ∀ ι ∈ A, ∀ u : modelChamber W v₀, θ (ι u.1) = u
  hθ_anti : ∀ ι ∈ A, ∀ u : SphereVec d, θ (ι ⟨-u.1, by simp [u.2]⟩) = op (θ (ι u))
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
    ∃ u : modelChamber W v₀, ∀ C D,
      (δ C D = 1 ∨ δ C D = cs.simple i) ↔ ∀ x ∈ C.1, θ x = u → x ∈ D.1
  hface : ∀ J : Set (Fin d), J ≠ Set.univ →
    ∃ p : modelChamber W v₀, ∀ C D, δ C D ∈ Subgroup.closure (cs.simple '' J) →
      ∀ x ∈ C.1, θ x = p → x ∈ D.1
  hopp : ∀ w₀ : W, (∀ w : W, cs.length w ≤ cs.length w₀) →
    ∀ C D, δ C D = w₀ ↔
      ∀ x ∈ C.1, θ x = t → ∀ y ∈ D.1, θ y = op t → titsAngle x y = Real.pi
  hant : ∀ ξ : GeodesicRay o, ∀ ι ∈ A,
    let Antσ := {u : SphereVec d | titsAngle ξ (ι u) = Real.pi}
    Antσ.Nonempty ∧ ∀ u : SphereVec d, titsAngle ξ (ι u) = Real.pi - ⨅ a : Antσ, sphereDist u a.1
  hrigid : ∀ φ : GeodesicRay o ≃ GeodesicRay o,
    (∀ x y, titsAngle (φ x) (φ y) = titsAngle x y) →
    (∀ C : BuildingChambers A (modelChamber W v₀), (φ '' C.1) ∈ BuildingChambers A (modelChamber W v₀)) ∧
    ∃ φ_Δ : modelChamber W v₀ ≃ modelChamber W v₀,
      (∀ u v, sphereDist (φ_Δ u).1 (φ_Δ v).1 = sphereDist u.1 v.1) ∧
      (∀ x, θ (φ x) = φ_Δ (θ x)) ∧
      (φ_Δ = Equiv.refl _ →
        ∀ (C D : BuildingChambers A (modelChamber W v₀))
          (hC : φ '' C.1 ∈ BuildingChambers A (modelChamber W v₀))
          (hD : φ '' D.1 ∈ BuildingChambers A (modelChamber W v₀)),
          δ ⟨φ '' C.1, hC⟩ ⟨φ '' D.1, hD⟩ = δ C D)

abbrev ΔSet {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X]
    {hcat : IsCAT0 X} {hiso : ∀ g : G, Isometry (fun x : X => g • x)} {o : X}
    (B : BuildingData hcat hiso o) := modelChamber B.W B.v₀
abbrev ChType {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X]
    {hcat : IsCAT0 X} {hiso : ∀ g : G, Isometry (fun x : X => g • x)} {o : X}
    (B : BuildingData hcat hiso o) := BuildingChambers B.A (ΔSet B)

namespace BuildingData

variable {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X]
variable {hcat : IsCAT0 X} {hiso : ∀ g : G, Isometry (fun x : X => g • x)} {o : X}
variable (B : BuildingData hcat hiso o)

lemma isWeylBuilding : IsWeylBuilding B.cs B.δ where
  dist_eq_one_iff := B.hWD1
  dist_step_right := fun h => B.hWD2a _ _ _ _ h
  dist_step_right_of_not_isRightDescent := fun hnd h => B.hWD2b _ _ _ _ hnd h
  exists_step_right := B.hWD3

lemma isThickWeylBuilding : IsThickWeylBuilding B.cs B.δ := B.hthick

lemma finite_W : Finite B.W := B.hA.2.1.1

lemma nonempty_Ch : Nonempty (ChType B) := by
  obtain ⟨ι, hι⟩ := B.hA.2.2.1
  exact ⟨⟨ι '' ΔSet B, ι, hι, rfl⟩⟩

/-- Every chart `ι ∈ A` is injective (since `d_Z(ι u, ι v) = sphereDist u v`). -/
lemma chart_injective {ι} (hι : ι ∈ B.A) : Function.Injective ι := by
  intro u v huv
  have h0 : sphereDist u v = 0 := by
    rw [← B.hA.2.2.2.1 ι hι u v, huv, titsAngle_self]
  exact (sphereDist_eq_zero_iff u v).mp h0

/-- Choose a chart `ι ∈ A` representing chamber `C`. -/
noncomputable def chamberChart (C : ChType B) : SphereVec B.d → GeodesicRay o :=
  Classical.choose C.2

lemma chamberChart_mem (C : ChType B) : B.chamberChart C ∈ B.A :=
  (Classical.choose_spec C.2).1

lemma chamberChart_image (C : ChType B) : C.1 = B.chamberChart C '' ΔSet B :=
  (Classical.choose_spec C.2).2

/-- The unique point `C(s)` of chamber `C` having type `s ∈ Δ`. -/
noncomputable def chamberPt (C : ChType B) (s : ΔSet B) : GeodesicRay o :=
  B.chamberChart C s.1

lemma chamberPt_mem (C : ChType B) (s : ΔSet B) : B.chamberPt C s ∈ C.1 := by
  rw [B.chamberChart_image C]
  exact ⟨s.1, s.2, rfl⟩

lemma theta_chamberPt (C : ChType B) (s : ΔSet B) : B.θ (B.chamberPt C s) = s :=
  B.hθ_chart (B.chamberChart C) (B.chamberChart_mem C) s

lemma eq_chamberPt_of_mem {C : ChType B} {x : GeodesicRay o} {s : ΔSet B}
    (hx : x ∈ C.1) (hθ : B.θ x = s) : x = B.chamberPt C s := by
  rw [B.chamberChart_image C] at hx
  rcases hx with ⟨u, hu, rfl⟩
  have hus : (⟨u, hu⟩ : ΔSet B) = s := by
    rw [← hθ]; exact (B.hθ_chart _ (B.chamberChart_mem C) ⟨u, hu⟩).symm
  dsimp [chamberPt]
  exact congrArg (B.chamberChart C) (congrArg Subtype.val hus)

lemma chamberPt_t_injective : Function.Injective (fun C : ChType B => B.chamberPt C B.t) := by
  intro C D hCD
  dsimp only at hCD
  refine B.hCh_uniq C D ⟨B.chamberPt C B.t, ⟨B.chamberPt_mem C B.t, ?_⟩, B.theta_chamberPt C B.t⟩
  rw [hCD]; exact B.chamberPt_mem D B.t

lemma titsAngle_chamberPt (C : ChType B) (s₁ s₂ : ΔSet B) :
    titsAngle (B.chamberPt C s₁) (B.chamberPt C s₂) = sphereDist s₁.1 s₂.1 :=
  B.hA.2.2.2.1 (B.chamberChart C) (B.chamberChart_mem C) s₁.1 s₂.1

/-- Topology on `ChType B` induced from `C ↦ C(t)` in `GeodesicRay o`. -/
@[instance_reducible]
noncomputable def chTop : TopologicalSpace (ChType B) :=
  TopologicalSpace.induced (fun C : ChType B => B.chamberPt C B.t) inferInstance

/-- `ΔSet B` is compact (closed subset of the compact unit sphere `SphereVec B.d`). -/
lemma isCompact_delta : IsCompact (ΔSet B) := by
  have hSphere_eq : {v : EuclideanSpace ℝ (Fin B.d) | ‖v‖ = 1} =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin B.d)) 1 := by
    ext v; simp
  have hSphere_compact : CompactSpace (SphereVec B.d) := by
    refine isCompact_iff_compactSpace.mp ?_
    change IsCompact {v : EuclideanSpace ℝ (Fin B.d) | ‖v‖ = 1}
    rw [hSphere_eq]
    exact isCompact_sphere (0 : EuclideanSpace ℝ (Fin B.d)) 1
  have hclosed : IsClosed (ΔSet B) := by
    change IsClosed {u : SphereVec B.d | ∀ α, IsWallNormal B.W α →
      0 ≤ inner ℝ B.v₀.1 α → 0 ≤ inner ℝ u.1 α}
    have hEq : {u : SphereVec B.d | ∀ α, IsWallNormal B.W α →
        0 ≤ inner ℝ B.v₀.1 α → 0 ≤ inner ℝ u.1 α} =
        ⋂ (α : EuclideanSpace ℝ (Fin B.d)),
          ⋂ (_ : IsWallNormal B.W α),
            ⋂ (_ : 0 ≤ inner ℝ B.v₀.1 α),
              {u : SphereVec B.d | 0 ≤ inner ℝ u.1 α} := by
      ext u; simp
    rw [hEq]
    exact isClosed_iInter fun α => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  exact hclosed.isCompact

/-- Continuity of `op : Δ → Δ` (immediate from `hop_iso`: `op` is an isometry!). -/
lemma continuous_op : Continuous B.op := by
  have hiso_op : Isometry B.op := by
    refine Isometry.of_dist_eq fun u v => ?_
    change dist (B.op u).1.1 (B.op v).1.1 = dist u.1.1 v.1.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖(B.op u).1.1 - (B.op v).1.1‖ ^ 2 = ‖u.1.1 - v.1.1‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, (B.op u).1.2, (B.op v).1.2, u.1.2, v.1.2,
        ← cos_sphereDist, ← cos_sphereDist, B.hop_iso]
    nlinarith [norm_nonneg ((B.op u).1.1 - (B.op v).1.1), norm_nonneg (u.1.1 - v.1.1)]
  exact hiso_op.continuous

/-- Equation (2): for fixed `s, s' ∈ Δ`, `{∠_T(ξ, η) | θ(ξ) = s, θ(η) = s'}` is finite. -/
lemma finite_angles_of_types (s s' : ΔSet B) :
    {r : ℝ | ∃ ξ η : GeodesicRay o, B.θ ξ = s ∧ B.θ η = s' ∧ titsAngle ξ η = r}.Finite := by
  have : Finite B.W := B.finite_W
  refine (Set.finite_range (fun w : B.W => sphereDist s.1 (applyOrth w.1 s'.1))).subset ?_
  rintro r ⟨ξ, η, hξ, hη, rfl⟩
  obtain ⟨ι, hι, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := B.hA.2.2.2.2.2.2.1 ξ η
  obtain ⟨w₁, hw₁, hwu⟩ := B.hθ_orb ι hι u
  obtain ⟨w₂, hw₂, hwv⟩ := B.hθ_orb ι hι v
  rw [hξ] at hwu; rw [hη] at hwv
  refine ⟨⟨w₁, hw₁⟩ * ⟨w₂, hw₂⟩⁻¹, ?_⟩
  have hdist : titsAngle (ι u) (ι v) = sphereDist u v := B.hA.2.2.2.1 ι hι u v
  rw [hdist]
  have hu : applyOrth w₁ u = s.1 := hwu.symm
  have hv : applyOrth w₂ v = s'.1 := hwv.symm
  have h1 : sphereDist u v = sphereDist (applyOrth w₁ u) (applyOrth w₁ v) :=
    (sphereDist_applyOrth w₁ u v).symm
  have h2 : applyOrth w₁ v = applyOrth (⟨w₁, hw₁⟩ * ⟨w₂, hw₂⟩⁻¹ : B.W).1 s'.1 := by
    rw [← hv]; ext; simp [applyOrth]
  rw [h1, hu, h2]

/-- **Lemma 3.1 (1):** The type map `θ : ∂X → Δ` is continuous for the cone topology. -/
theorem lemma_3_1_1 : Continuous B.θ := by
  have : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  have : CompactSpace (ΔSet B) := isCompact_iff_compactSpace.mp B.isCompact_delta
  have : Finite B.W := B.finite_W
  have : Fintype B.W := Fintype.ofFinite B.W
  rw [continuous_iff_seqContinuous]
  intro ξ_seq ξ hξ_lim
  -- Show `θ (ξ_seq n) → θ ξ` via compactness of `Δ`: any convergent subsequence `θ (ξ_seq (φ n)) → s`
  -- must satisfy `s = θ ξ`.
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hU_open, hU_mem, hfreq⟩
  have hfreq' : ∃ᶠ n in atTop, B.θ (ξ_seq n) ∉ U := Filter.not_eventually.mp hfreq
  obtain ⟨φ, hφ_mono, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨s, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => B.θ (ξ_seq (φ n))) (fun _ => Set.mem_univ _)
  suffices hs_eq : s = B.θ ξ by
    rw [hs_eq] at hψ_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ_lim.eventually (hU_open.mem_nhds hU_mem))
    exact hφ_not (ψ N) (hN N le_rfl)
  -- Let `η_n = ξ_seq (φ (ψ n)) → ξ` and `θ (η_n) → s`.
  let η : ℕ → GeodesicRay o := fun n => ξ_seq (φ (ψ n))
  have hη_lim : Tendsto η atTop (nhds ξ) :=
    hξ_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  -- Choose an apartment `σ = ι(S)` containing `ξ = ι u₀`.
  obtain ⟨ι, hι, ⟨u₀, hu₀⟩, _⟩ := B.hA.2.2.2.2.2.2.1 ξ ξ
  let neg_u₀ : SphereVec B.d := ⟨-u₀.1, by simp [u₀.2]⟩
  -- For each `n`, every `u ∈ Antσ(η n)` lies in the `W`-orbit of `(op (θ (η n))).1`.
  have hant_sub : ∀ n (u : SphereVec B.d), titsAngle (η n) (ι u) = Real.pi →
      ∃ w : B.W, u = applyOrth w.1 (B.op (B.θ (η n))).1 := by
    intro n u hu
    obtain ⟨ι', hι', ⟨a, ha⟩, ⟨b, hb⟩⟩ := B.hA.2.2.2.2.2.2.1 (η n) (ι u)
    have hdist_pi : sphereDist a b = Real.pi := by
      rw [← B.hA.2.2.2.1 ι' hι' a b, ha, hb, hu]
    have hb_neg : b = ⟨-a.1, by simp [a.2]⟩ := Subtype.ext ((sphereDist_eq_pi_iff a b).mp hdist_pi)
    have hθ_u : B.θ (ι u) = B.op (B.θ (η n)) := by
      rw [← hb, hb_neg, B.hθ_anti ι' hι' a, ha]
    obtain ⟨w, hw, hwu⟩ := B.hθ_orb ι hι u
    rw [hθ_u] at hwu
    refine ⟨⟨w, hw⟩⁻¹, ?_⟩
    have h1 := congrArg (fun v : SphereVec B.d => (applyOrth (⟨w, hw⟩⁻¹ : B.W).1 v).1) hwu
    have h2 : (applyOrth (⟨w, hw⟩⁻¹ : B.W).1 (B.op (B.θ (η n))).1).1 = u.1 := by
      simpa [applyOrth] using h1
    exact Subtype.ext h2.symm
  -- By pigeonhole on nonempty subsets `S_n : Finset B.W` corresponding to `Antσ(η n)`:
  classical
  let S_of : ℕ → Finset B.W := fun n =>
    Finset.univ.filter fun w : B.W =>
      titsAngle (η n) (ι (applyOrth w.1 (B.op (B.θ (η n))).1)) = Real.pi
  have hS_ne : ∀ n, (S_of n).Nonempty := by
    intro n
    obtain ⟨u, hu⟩ := (B.hant (η n) ι hι).1
    obtain ⟨w, rfl⟩ := hant_sub n u hu
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hu⟩⟩
  -- Since `Finset B.W` is finite, some `S₀` occurs infinitely often!
  have hfin_pow : Finite (Finset B.W) := inferInstance
  obtain ⟨S₀, hS₀_inf⟩ := Finite.exists_infinite_fiber S_of
  have hS₀_freq : ∃ᶠ n in atTop, S_of n = S₀ := by
    rw [Filter.frequently_atTop]
    intro N
    have hne : ((S_of ⁻¹' {S₀}) \ Set.Iio N).Nonempty :=
      ((Set.infinite_coe_iff.mp hS₀_inf).sdiff (Set.finite_Iio N)).nonempty
    rcases hne with ⟨n, hn1, hn2⟩
    exact ⟨n, not_lt.mp hn2, hn1⟩
  obtain ⟨ρ, hρ_mono, hρ_eq⟩ := Filter.extraction_of_frequently_atTop hS₀_freq
  have hS₀_ne : S₀.Nonempty := hρ_eq 0 ▸ hS_ne (ρ 0)
  -- Along `ρ n`, compute `titsAngle (η (ρ n)) (ι neg_u₀)` using `B.hant`!
  have hval : ∀ n, titsAngle (η (ρ n)) (ι neg_u₀) =
      Real.pi - (S₀.inf' hS₀_ne fun w : B.W =>
        sphereDist neg_u₀ (applyOrth w.1 (B.op (B.θ (η (ρ n)))).1)) := by
    intro n
    set y := η (ρ n) with hy_def
    have hant_y := B.hant y ι hι
    rw [hant_y.2 neg_u₀]
    congr 1
    have hne_ant : Nonempty {u : SphereVec B.d | titsAngle y (ι u) = Real.pi} :=
      hant_y.1.to_subtype
    have hbd : BddBelow (Set.range fun a : {u : SphereVec B.d | titsAngle y (ι u) = Real.pi} =>
        sphereDist neg_u₀ a.1) := ⟨0, by rintro _ ⟨a, rfl⟩; exact sphereDist_nonneg _ _⟩
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro w hw
      rw [← hρ_eq n] at hw
      have hw' : titsAngle y (ι (applyOrth w.1 (B.op (B.θ y)).1)) = Real.pi :=
        (Finset.mem_filter.mp hw).2
      exact ciInf_le hbd ⟨applyOrth w.1 (B.op (B.θ y)).1, hw'⟩
    · refine le_ciInf fun a => ?_
      obtain ⟨w, hw_eq⟩ := hant_sub (ρ n) a.1 a.2
      have hwS : w ∈ S₀ := by
        rw [← hρ_eq n]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        rw [← hw_eq]; exact a.2
      rw [hw_eq]
      exact Finset.inf'_le (f := fun w : B.W => sphereDist neg_u₀ (applyOrth w.1 (B.op (B.θ y)).1)) hwS
  -- Take `n → ∞`: the RHS converges to `π - inf'_{w ∈ S₀} sphereDist neg_u₀ (w (op s))`.
  have hlim_rhs : Tendsto (fun n =>
      Real.pi - (S₀.inf' hS₀_ne fun w : B.W =>
        sphereDist neg_u₀ (applyOrth w.1 (B.op (B.θ (η (ρ n)))).1)))
      atTop (nhds (Real.pi - (S₀.inf' hS₀_ne fun w : B.W =>
        sphereDist neg_u₀ (applyOrth w.1 (B.op s).1)))) := by
    refine tendsto_const_nhds.sub ?_
    -- `Finset.inf'` of finitely many continuous functions converges!
    have hterm : ∀ w ∈ S₀, Tendsto (fun n =>
        sphereDist neg_u₀ (applyOrth w.1 (B.op (B.θ (η (ρ n)))).1))
        atTop (nhds (sphereDist neg_u₀ (applyOrth w.1 (B.op s).1))) := by
      intro w _
      have hcont_w : Continuous (fun u : ΔSet B => sphereDist neg_u₀ (applyOrth w.1 (B.op u).1)) := by
        unfold sphereDist applyOrth
        exact Real.continuous_arccos.comp
          (continuous_const.inner
            (w.1.continuous.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp B.continuous_op))))
      exact hcont_w.continuousAt.tendsto.comp (hψ_lim.comp hρ_mono.tendsto_atTop)
    -- Prove `Tendsto (fun n => S₀.inf' hS₀_ne (f · n)) atTop (nhds (S₀.inf' hS₀_ne g))` by induction!
    have hinf_lim : ∀ (T : Finset B.W) (hT : T.Nonempty),
        (∀ w ∈ T, Tendsto (fun n =>
          sphereDist neg_u₀ (applyOrth w.1 (B.op (B.θ (η (ρ n)))).1))
          atTop (nhds (sphereDist neg_u₀ (applyOrth w.1 (B.op s).1)))) →
        Tendsto (fun n => T.inf' hT fun w : B.W =>
          sphereDist neg_u₀ (applyOrth w.1 (B.op (B.θ (η (ρ n)))).1))
          atTop (nhds (T.inf' hT fun w : B.W =>
            sphereDist neg_u₀ (applyOrth w.1 (B.op s).1))) := by
      intro T
      induction T using Finset.induction with
      | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
      | insert a T' ha ih =>
        intro _ hTterm
        by_cases hT' : T'.Nonempty
        · simp only [Finset.inf'_insert hT']
          exact (hTterm a (Finset.mem_insert_self a T')).min
            (ih hT' fun w hw => hTterm w (Finset.mem_insert_of_mem hw))
        · rw [Finset.not_nonempty_iff_eq_empty] at hT'
          subst hT'
          simpa using hTterm a (Finset.mem_insert_self a ∅)
    exact hinf_lim S₀ hS₀_ne hterm
  have hlim_ang : Tendsto (fun n => titsAngle (η (ρ n)) (ι neg_u₀)) atTop
      (nhds (Real.pi - (S₀.inf' hS₀_ne fun w : B.W =>
        sphereDist neg_u₀ (applyOrth w.1 (B.op s).1)))) := by
    simpa [← hval] using hlim_rhs
  have hlsc := titsAngle_le_of_tendsto_lim (hη_lim.comp hρ_mono.tendsto_atTop)
    tendsto_const_nhds hlim_ang
  have hxi_pi : titsAngle ξ (ι neg_u₀) = Real.pi := by
    rw [← hu₀, B.hA.2.2.2.1 ι hι u₀ neg_u₀]
    exact (sphereDist_eq_pi_iff u₀ neg_u₀).mpr rfl
  rw [hxi_pi] at hlsc
  have hinf_le : (S₀.inf' hS₀_ne fun w : B.W =>
      sphereDist neg_u₀ (applyOrth w.1 (B.op s).1)) ≤ 0 := by linarith
  obtain ⟨w, hwS, hw_eq⟩ := Finset.exists_mem_eq_inf' hS₀_ne
    (fun w : B.W => sphereDist neg_u₀ (applyOrth w.1 (B.op s).1))
  have hdist0 : sphereDist neg_u₀ (applyOrth w.1 (B.op s).1) = 0 :=
    le_antisymm (hw_eq ▸ hinf_le) (sphereDist_nonneg _ _)
  have hneg_eq : neg_u₀ = applyOrth w.1 (B.op s).1 := (sphereDist_eq_zero_iff _ _).mp hdist0
  have hθ_anti : B.op (B.θ ξ) = B.op s := by
    calc B.op (B.θ ξ) = B.op (B.θ (ι u₀)) := by rw [hu₀]
      _ = B.θ (ι neg_u₀) := (B.hθ_anti ι hι u₀).symm
      _ = B.θ (ι (applyOrth w.1 (B.op s).1)) := by rw [hneg_eq]
      _ = B.op s := B.hθ_chart (fun u => ι (applyOrth w.1 u)) (B.hA.2.2.2.2.1 ι hι w.1 w.2) (B.op s)
  have := congrArg B.op hθ_anti
  rw [B.hop_inv, B.hop_inv] at this
  exact this.symm

/-- **Lemma 3.1 (2a):** With the topology induced from `θ⁻¹(t) ⊆ ∂X`, `ChType B` is compact,
Hausdorff, and first countable. -/
lemma ch_t2Space : @T2Space (ChType B) B.chTop := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : T2Space (GeodesicRay o) := ray_t2Space o
  exact Topology.IsEmbedding.t2Space ⟨Topology.IsInducing.induced _, B.chamberPt_t_injective⟩

lemma ch_firstCountable : @FirstCountableTopology (ChType B) B.chTop := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  exact (Topology.IsInducing.induced _).firstCountableTopology

lemma ch_compactSpace : @CompactSpace (ChType B) B.chTop := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have hrange : Set.range (fun C : ChType B => B.chamberPt C B.t) = B.θ ⁻¹' {B.t} := by
    ext ξ
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨C, rfl⟩; exact B.theta_chamberPt C B.t
    · intro hθ
      obtain ⟨ι, hι, ⟨u, hu⟩, _⟩ := B.hA.2.2.2.2.2.2.1 ξ ξ
      obtain ⟨w, hw, hwu⟩ := B.hθ_orb ι hι u
      rw [hu, hθ] at hwu
      let ι' : SphereVec B.d → GeodesicRay o := fun v => ι (applyOrth (⟨w, hw⟩⁻¹ : B.W).1 v)
      have hι' : ι' ∈ B.A := B.hA.2.2.2.2.1 ι hι _ (Subgroup.inv_mem _ hw)
      let C : ChType B := ⟨ι' '' ΔSet B, ι', hι', rfl⟩
      refine ⟨C, ?_⟩
      have hmem : ξ ∈ C.1 := ⟨B.t.1, B.t.2, by
        dsimp [ι']; rw [hwu]; simp [applyOrth, hu]⟩
      exact (B.eq_chamberPt_of_mem hmem hθ).symm
  have hclosed : IsClosed (Set.range (fun C : ChType B => B.chamberPt C B.t)) := by
    rw [hrange]
    exact isClosed_singleton.preimage B.lemma_3_1_1
  rw [← isCompact_univ_iff, (Topology.IsInducing.induced _).isCompact_iff, Set.image_univ]
  exact hclosed.isCompact

/-- **Lemma 3.1 (2b):** For every `s ∈ Δ`, the map `Ch → ∂X`, `C ↦ C(s)`, is continuous. -/
theorem lemma_3_1_2 (s : ΔSet B) :
    @Continuous (ChType B) (GeodesicRay o) B.chTop _ (fun C => B.chamberPt C s) := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : FirstCountableTopology (ChType B) := B.ch_firstCountable
  have : CompactSpace (GeodesicRay o) := ray_compactSpace o
  have : FirstCountableTopology (GeodesicRay o) := ray_firstCountable hcat o
  rw [continuous_iff_seqContinuous]
  intro C_seq C hC_lim
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hU_open, hU_mem, hfreq⟩
  have hfreq' : ∃ᶠ n in atTop, B.chamberPt (C_seq n) s ∉ U := Filter.not_eventually.mp hfreq
  obtain ⟨φ, hφ_mono, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨p, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => B.chamberPt (C_seq (φ n)) s) (fun _ => Set.mem_univ _)
  suffices hp_eq : p = B.chamberPt C s by
    rw [hp_eq] at hψ_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ_lim.eventually (hU_open.mem_nhds hU_mem))
    exact hφ_not (ψ N) (hN N le_rfl)
  -- Step 1: `θ p = s` by Lemma 3.1(1).
  have hθp : B.θ p = s := by
    have h1 := B.lemma_3_1_1.continuousAt.tendsto.comp hψ_lim
    have hconst : (B.θ ∘ (fun n => B.chamberPt (C_seq (φ n)) s) ∘ ψ) = fun _ => s :=
      funext fun n => B.theta_chamberPt _ s
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Step 2: `titsAngle (C t) p = sphereDist t s` by lower semicontinuity + 1-Lipschitz `θ`.
  have hCt_lim : Tendsto (fun n => B.chamberPt (C_seq (φ (ψ n))) B.t) atTop
      (nhds (B.chamberPt C B.t)) :=
    ((Topology.IsInducing.induced _).tendsto_nhds_iff.mp hC_lim).comp
      (hφ_mono.comp hψ_mono).tendsto_atTop
  have hang_le : titsAngle (B.chamberPt C B.t) p ≤ sphereDist B.t.1 s.1 := by
    refine titsAngle_le_of_tendsto hCt_lim hψ_lim fun n => ?_
    dsimp only [Function.comp_apply]
    rw [B.titsAngle_chamberPt]
  have hang_ge : sphereDist B.t.1 s.1 ≤ titsAngle (B.chamberPt C B.t) p := by
    have := B.hθ_lip (B.chamberPt C B.t) p
    rwa [B.theta_chamberPt C B.t, hθp] at this
  have hang_eq : titsAngle (B.chamberPt C B.t) p = sphereDist B.t.1 s.1 :=
    le_antisymm hang_le hang_ge
  -- Step 3: Put `C(t)` and `p` in a common apartment `ι(S)` with `ι t = C(t)`; then `ι(Δ) = C`
  -- and `p = ι(w s)` with `sphereDist t (w s) = sphereDist t s`, so `w s = s` by `ht_max`!
  obtain ⟨ι, hι, ⟨u, hu⟩, ⟨v, hv⟩⟩ := B.hA.2.2.2.2.2.2.1 (B.chamberPt C B.t) p
  obtain ⟨w₁, hw₁, hwu⟩ := B.hθ_orb ι hι u
  rw [hu, B.theta_chamberPt C B.t] at hwu
  let ι' : SphereVec B.d → GeodesicRay o := fun z => ι (applyOrth (⟨w₁, hw₁⟩⁻¹ : B.W).1 z)
  have hι' : ι' ∈ B.A := B.hA.2.2.2.2.1 ι hι _ (Subgroup.inv_mem _ hw₁)
  have hι'_t : ι' B.t.1 = B.chamberPt C B.t := by
    dsimp [ι']; rw [hwu]; simp [applyOrth, hu]
  let C' : ChType B := ⟨ι' '' ΔSet B, ι', hι', rfl⟩
  have hC'_eq : C' = C := B.hCh_uniq C' C
    ⟨B.chamberPt C B.t, ⟨⟨B.t.1, B.t.2, hι'_t⟩, B.chamberPt_mem C B.t⟩, B.theta_chamberPt C B.t⟩
  let v' : SphereVec B.d := applyOrth w₁ v
  have hι'_v' : ι' v' = p := by dsimp [ι', v']; simp [applyOrth, hv]
  obtain ⟨w₂, hw₂, hwv'⟩ := B.hθ_orb ι' hι' v'
  rw [hι'_v', hθp] at hwv'
  have hv'_eq : v' = applyOrth (⟨w₂, hw₂⟩⁻¹ : B.W).1 s.1 := by
    have h1 := congrArg (fun z : SphereVec B.d => (applyOrth (⟨w₂, hw₂⟩⁻¹ : B.W).1 z).1) hwv'
    have h2 : (applyOrth (⟨w₂, hw₂⟩⁻¹ : B.W).1 s.1).1 = v'.1 := by simpa [applyOrth] using h1
    exact Subtype.ext h2.symm
  have hdist_eq : sphereDist B.t.1 (applyOrth (⟨w₂, hw₂⟩⁻¹ : B.W).1 s.1) = sphereDist B.t.1 s.1 := by
    rw [← hv'_eq, ← B.hA.2.2.2.1 ι' hι' B.t.1 v', hι'_t, hι'_v', hang_eq]
  have hinner_eq : inner ℝ B.t.1.1 (applyOrth (⟨w₂, hw₂⟩⁻¹ : B.W).1 s.1).1 = inner ℝ B.t.1.1 s.1.1 := by
    rw [← cos_sphereDist, ← cos_sphereDist, hdist_eq]
  have hws : applyOrth (⟨w₂, hw₂⟩⁻¹ : B.W).1 s.1 = s.1 := (B.ht_max ⟨w₂, hw₂⟩⁻¹ s).2 hinner_eq
  have hp_mem : p ∈ C.1 := by
    rw [← hC'_eq]
    exact ⟨s.1, s.2, by rw [← hws, ← hv'_eq, hι'_v']⟩
  exact B.eq_chamberPt_of_mem hp_mem hθp

/-- **Lemma 3.1 (3):** For any fixed gallery type `ω : List (Fin d)`, the set of pairs
`(C, D) ∈ Ch × Ch` joined by a gallery of type `ω` is closed. -/
theorem lemma_3_1_3 (ω : List (Fin B.d)) :
    @IsClosed (ChType B × ChType B) (@instTopologicalSpaceProd _ _ B.chTop B.chTop)
      {p | IsGallery B.cs B.δ ω p.1 p.2} := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : T2Space (GeodesicRay o) := ray_t2Space o
  have : CompactSpace (ChType B) := B.ch_compactSpace
  have : FirstCountableTopology (ChType B) := B.ch_firstCountable
  have : T2Space (ChType B) := B.ch_t2Space
  -- Step 1: length-1 adjacency `Adj i` is closed in `Ch × Ch`.
  have hadj_closed : ∀ i : Fin B.d, IsClosed {p : ChType B × ChType B | Adj B.cs B.δ i p.1 p.2} := by
    intro i
    rcases B.hpanel i with ⟨_, hall⟩ | ⟨u, hu⟩
    · have : {p : ChType B × ChType B | Adj B.cs B.δ i p.1 p.2} = Set.univ :=
        Set.eq_univ_of_forall fun p => hall p.1 p.2
      rw [this]; exact isClosed_univ
    · have hEq : {p : ChType B × ChType B | Adj B.cs B.δ i p.1 p.2} =
          {p : ChType B × ChType B | B.chamberPt p.1 u = B.chamberPt p.2 u} := by
        ext ⟨C, D⟩
        simp only [Set.mem_ofPred_eq, Adj]
        rw [hu C D]
        constructor
        · intro h
          exact B.eq_chamberPt_of_mem (h (B.chamberPt C u) (B.chamberPt_mem C u) (B.theta_chamberPt C u))
            (B.theta_chamberPt C u)
        · intro h x hx hθx
          rw [B.eq_chamberPt_of_mem hx hθx, h]
          exact B.chamberPt_mem D u
      rw [hEq]
      exact isClosed_eq ((B.lemma_3_1_2 u).comp continuous_fst) ((B.lemma_3_1_2 u).comp continuous_snd)
  -- Step 2: induction on `ω` using compactness of `Ch`.
  induction ω with
  | nil =>
    have hEq : {p : ChType B × ChType B | IsGallery B.cs B.δ [] p.1 p.2} =
        {p : ChType B × ChType B | p.1 = p.2} := by
      ext ⟨C, D⟩; simp [IsGallery, IsGalleryChain]
    rw [hEq]; exact isClosed_eq continuous_fst continuous_snd
  | cons i ω' ih =>
    rw [← isSeqClosed_iff_isClosed]
    intro seq p hmem hlim
    have hstep : ∀ n, ∃ E : ChType B, Adj B.cs B.δ i (seq n).1 E ∧ IsGallery B.cs B.δ ω' E (seq n).2 := by
      intro n
      rcases hmem n with ⟨_, E, γ', h1, h2, _⟩
      exact ⟨E, h1, γ', h2⟩
    choose E hE1 hE2 using hstep
    obtain ⟨E₀, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (x := E) (fun _ => Set.mem_univ _)
    have h1_lim : Tendsto (fun n => ((seq (φ n)).1, E (φ n))) atTop (nhds (p.1, E₀)) :=
      ((continuous_fst.continuousAt.tendsto.comp hlim).comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim
    have h2_lim : Tendsto (fun n => (E (φ n), (seq (φ n)).2)) atTop (nhds (E₀, p.2)) :=
      hφ_lim.prodMk_nhds ((continuous_snd.continuousAt.tendsto.comp hlim).comp hφ_mono.tendsto_atTop)
    have h1_E₀ : Adj B.cs B.δ i p.1 E₀ := (hadj_closed i).mem_of_tendsto h1_lim (Eventually.of_forall fun n => hE1 (φ n))
    have h2_E₀ : IsGallery B.cs B.δ ω' E₀ p.2 := ih.mem_of_tendsto h2_lim (Eventually.of_forall fun n => hE2 (φ n))
    rcases h2_E₀ with ⟨γ', hγ'⟩
    exact ⟨p.1 :: γ', E₀, γ', h1_E₀, hγ', rfl⟩

/-- **Lemma 3.1 (4):** The set of pairs of opposite chambers is open in `Ch × Ch`. -/
theorem lemma_3_1_4 {w₀ : B.W} (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀) :
    @IsOpen (ChType B × ChType B) (@instTopologicalSpaceProd _ _ B.chTop B.chTop)
      {p | B.δ p.1 p.2 = w₀} := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : FirstCountableTopology (ChType B) := B.ch_firstCountable
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro seq p hmem hlim
  -- Every non-opposite pair `(C, D)` has `titsAngle (C t) (D (op t)) < π`.
  -- Since the set of possible values is finite (Eq. 2), there is `L < π` bounding all values `< π`!
  let Vals : Set ℝ := {r | ∃ ξ η : GeodesicRay o, B.θ ξ = B.t ∧ B.θ η = B.op B.t ∧ titsAngle ξ η = r}
  have hVals_fin : Vals.Finite := B.finite_angles_of_types B.t (B.op B.t)
  let SubVals : Set ℝ := Vals \ {Real.pi}
  have hSub_fin : SubVals.Finite := hVals_fin.subset Set.sdiff_subset
  have hnot_pi : ∀ n, titsAngle (B.chamberPt (seq n).1 B.t) (B.chamberPt (seq n).2 (B.op B.t)) < Real.pi := by
    intro n
    have hne : B.δ (seq n).1 (seq n).2 ≠ w₀ := hmem n
    have hne_pi : titsAngle (B.chamberPt (seq n).1 B.t) (B.chamberPt (seq n).2 (B.op B.t)) ≠ Real.pi := by
      intro hpi
      apply hne
      rw [B.hopp w₀ hw₀]
      intro x hx hθx y hy hθy
      rw [B.eq_chamberPt_of_mem hx hθx, B.eq_chamberPt_of_mem hy hθy, hpi]
    exact lt_of_le_of_ne (titsAngle_le_pi _ _) hne_pi
  -- Choose `L < π` with `∀ n, titsAngle ((seq n).1 t) ((seq n).2 (op t)) ≤ L`.
  obtain ⟨L, hL_lt, hL_bound⟩ : ∃ L < Real.pi, ∀ n,
      titsAngle (B.chamberPt (seq n).1 B.t) (B.chamberPt (seq n).2 (B.op B.t)) ≤ L := by
    have hmem_sub : ∀ n, titsAngle (B.chamberPt (seq n).1 B.t) (B.chamberPt (seq n).2 (B.op B.t)) ∈ SubVals :=
      fun n => ⟨⟨_, _, B.theta_chamberPt _ _, B.theta_chamberPt _ _, rfl⟩, (hnot_pi n).ne⟩
    have hSub_ne : SubVals.Nonempty := ⟨_, hmem_sub 0⟩
    obtain ⟨L, hL_mem, hL_max⟩ := hSub_fin.toFinset.exists_max_image id
      (by rwa [Set.Finite.toFinset_nonempty])
    have hL_in : L ∈ SubVals := hSub_fin.mem_toFinset.mp hL_mem
    have hL_le_pi : L ≤ Real.pi := by
      rcases hL_in.1 with ⟨ξ, η, _, _, rfl⟩; exact titsAngle_le_pi ξ η
    refine ⟨L, lt_of_le_of_ne hL_le_pi hL_in.2, fun n => ?_⟩
    exact hL_max _ (hSub_fin.mem_toFinset.mpr (hmem_sub n))
  have h1 : Tendsto (fun n => B.chamberPt (seq n).1 B.t) atTop (nhds (B.chamberPt p.1 B.t)) :=
    (B.lemma_3_1_2 B.t).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hlim)
  have h2 : Tendsto (fun n => B.chamberPt (seq n).2 (B.op B.t)) atTop (nhds (B.chamberPt p.2 (B.op B.t))) :=
    (B.lemma_3_1_2 (B.op B.t)).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hlim)
  have hle_p := titsAngle_le_of_tendsto h1 h2 hL_bound
  intro hp_opp
  have hp_pi : titsAngle (B.chamberPt p.1 B.t) (B.chamberPt p.2 (B.op B.t)) = Real.pi :=
    (B.hopp w₀ hw₀ p.1 p.2).mp hp_opp _ (B.chamberPt_mem p.1 B.t) (B.theta_chamberPt p.1 B.t)
      _ (B.chamberPt_mem p.2 (B.op B.t)) (B.theta_chamberPt p.2 (B.op B.t))
  linarith

/-! ### 4. Group Action on Chambers, Finite-Index Subgroup `G₀`, and Lemma 3.3 -/

/-- Action of `g : G` on chambers `ChType B`. -/
noncomputable def actCh (g : G) (C : ChType B) : ChType B :=
  ⟨boundaryEquiv hcat hiso o g '' C.1,
    (B.hrigid (boundaryEquiv hcat hiso o g) (titsAngle_boundaryAct hcat hiso o g)).1 C⟩

lemma actCh_one (C : ChType B) : B.actCh (1 : G) C = C := by
  apply Subtype.ext
  ext x
  simp [actCh, boundaryEquiv, boundaryAct_one]

lemma actCh_mul (g h : G) (C : ChType B) : B.actCh (g * h) C = B.actCh g (B.actCh h C) := by
  apply Subtype.ext
  ext x
  simp only [actCh, Set.mem_image, boundaryEquiv, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨boundaryAct hcat hiso o h y, ⟨y, hy, rfl⟩, (boundaryAct_mul hcat hiso o g h y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, boundaryAct_mul hcat hiso o g h y⟩

/-- Induced simplex isometry `φ_Δ(g) : Δ ≃ Δ` for each `g : G`. -/
noncomputable def deltaEquiv (g : G) : ΔSet B ≃ ΔSet B :=
  Classical.choose (B.hrigid (boundaryEquiv hcat hiso o g) (titsAngle_boundaryAct hcat hiso o g)).2

lemma deltaEquiv_spec (g : G) :
    (∀ u v, sphereDist (B.deltaEquiv g u).1 (B.deltaEquiv g v).1 = sphereDist u.1 v.1) ∧
    (∀ x, B.θ (boundaryAct hcat hiso o g x) = B.deltaEquiv g (B.θ x)) ∧
    (B.deltaEquiv g = Equiv.refl _ → ∀ C D : ChType B, B.δ (B.actCh g C) (B.actCh g D) = B.δ C D) := by
  have h := Classical.choose_spec
    (B.hrigid (boundaryEquiv hcat hiso o g) (titsAngle_boundaryAct hcat hiso o g)).2
  exact ⟨h.1, h.2.1, fun hid C D => h.2.2 hid C D _ _⟩

lemma chamberPt_actCh (g : G) (C : ChType B) (s : ΔSet B) :
    B.chamberPt (B.actCh g C) (B.deltaEquiv g s) = boundaryAct hcat hiso o g (B.chamberPt C s) := by
  refine (B.eq_chamberPt_of_mem ?_ ?_).symm
  · exact ⟨B.chamberPt C s, B.chamberPt_mem C s, rfl⟩
  · rw [(B.deltaEquiv_spec g).2.1, B.theta_chamberPt]

/-- The finite-index normal subgroup `G₀ ≤ G` acting trivially on `Δ`. -/
def G0 : Subgroup G where
  carrier := {g : G | B.deltaEquiv g = Equiv.refl _}
  one_mem' := by
    refine Equiv.ext fun u => ?_
    have hC := B.nonempty_Ch.some
    have h1 := (B.deltaEquiv_spec (1 : G)).2.1 (B.chamberPt hC u)
    rw [boundaryAct_one, B.theta_chamberPt] at h1
    exact h1.symm
  mul_mem' := by
    intro g h hg hh
    refine Equiv.ext fun u => ?_
    have hC := B.nonempty_Ch.some
    have h1 := (B.deltaEquiv_spec (g * h)).2.1 (B.chamberPt hC u)
    rw [boundaryAct_mul, (B.deltaEquiv_spec g).2.1, (B.deltaEquiv_spec h).2.1,
      hg, hh, B.theta_chamberPt] at h1
    exact h1.symm
  inv_mem' := by
    intro g hg
    refine Equiv.ext fun u => ?_
    have hC := B.nonempty_Ch.some
    have h1 := (B.deltaEquiv_spec g).2.1 (boundaryAct hcat hiso o g⁻¹ (B.chamberPt hC u))
    rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one, (B.deltaEquiv_spec g⁻¹).2.1,
      hg, B.theta_chamberPt] at h1
    exact h1.symm

lemma G0_normal : B.G0.Normal := by
  refine ⟨fun n hn g => ?_⟩
  change B.deltaEquiv (g * n * g⁻¹) = Equiv.refl _
  refine Equiv.ext fun u => ?_
  have hC := B.nonempty_Ch.some
  have h1 := (B.deltaEquiv_spec (g * n * g⁻¹)).2.1 (B.chamberPt hC u)
  rw [boundaryAct_mul, boundaryAct_mul, (B.deltaEquiv_spec g).2.1, (B.deltaEquiv_spec n).2.1,
    (B.deltaEquiv_spec g⁻¹).2.1, hn, Equiv.refl_apply, B.theta_chamberPt] at h1
  have h3 := (B.deltaEquiv_spec (g * g⁻¹)).2.1 (B.chamberPt hC u)
  rw [boundaryAct_mul, (B.deltaEquiv_spec g).2.1, (B.deltaEquiv_spec g⁻¹).2.1,
    B.theta_chamberPt, mul_inv_cancel] at h3
  have h1mem : B.deltaEquiv (1 : G) = Equiv.refl _ := B.G0.one_mem
  rw [h1mem, Equiv.refl_apply] at h3
  exact (h3.symm.trans h1).symm

lemma G0_finiteIndex : B.G0.FiniteIndex := by
  have : Finite {f : ΔSet B ≃ ΔSet B | ∀ u v, sphereDist (f u).1 (f v).1 = sphereDist u.1 v.1} :=
    B.hAut_fin
  -- Map `G ⧸ G0` injectively into the finite set of simplex isometries of `Δ`.
  let ψ : G → {f : ΔSet B ≃ ΔSet B | ∀ u v, sphereDist (f u).1 (f v).1 = sphereDist u.1 v.1} :=
    fun g => ⟨B.deltaEquiv g, (B.deltaEquiv_spec g).1⟩
  have hker : ∀ g h : G, g⁻¹ * h ∈ B.G0 ↔ ψ g = ψ h := by
    intro g h
    constructor
    · intro hmem
      refine Subtype.ext (Equiv.ext fun u => ?_)
      have hC := B.nonempty_Ch.some
      have h1 := (B.deltaEquiv_spec (g * (g⁻¹ * h))).2.1 (B.chamberPt hC u)
      rw [boundaryAct_mul, (B.deltaEquiv_spec g).2.1, (B.deltaEquiv_spec (g⁻¹ * h)).2.1,
        hmem, Equiv.refl_apply, B.theta_chamberPt, mul_inv_cancel_left] at h1
      exact h1
    · intro heq
      have hdeq : B.deltaEquiv g = B.deltaEquiv h := congrArg Subtype.val heq
      change B.deltaEquiv (g⁻¹ * h) = Equiv.refl _
      refine Equiv.ext fun u => ?_
      have hC := B.nonempty_Ch.some
      have h1 := (B.deltaEquiv_spec g).2.1 (boundaryAct hcat hiso o (g⁻¹ * h) (B.chamberPt hC u))
      rw [← boundaryAct_mul, mul_inv_cancel_left, (B.deltaEquiv_spec h).2.1,
        (B.deltaEquiv_spec (g⁻¹ * h)).2.1, B.theta_chamberPt, ← hdeq] at h1
      exact (B.deltaEquiv g).injective h1.symm
  have hfin_quot : Finite (G ⧸ B.G0) := by
    let f_quot : G ⧸ B.G0 → {f : ΔSet B ≃ ΔSet B | ∀ u v, sphereDist (f u).1 (f v).1 = sphereDist u.1 v.1} :=
      Quotient.lift ψ fun g h hrel => (hker g h).mp (QuotientGroup.leftRel_apply.mp hrel)
    refine Finite.of_injective f_quot ?_
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h g =>
      induction q₂ using Quotient.inductionOn with
      | h h =>
        exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((hker g h).mpr hq))
  exact Subgroup.finiteIndex_of_finite_quotient

lemma G0_actCh_preserves_theta (g : B.G0) (x : GeodesicRay o) :
    B.θ (boundaryAct hcat hiso o g.1 x) = B.θ x := by
  have hg : B.deltaEquiv g.1 = Equiv.refl _ := g.2
  rw [(B.deltaEquiv_spec g.1).2.1, hg, Equiv.refl_apply]

lemma G0_actCh_chamberPt (g : B.G0) (C : ChType B) (s : ΔSet B) :
    B.chamberPt (B.actCh g.1 C) s = boundaryAct hcat hiso o g.1 (B.chamberPt C s) := by
  have hg : B.deltaEquiv g.1 = Equiv.refl _ := g.2
  have h := B.chamberPt_actCh g.1 C s
  rw [hg, Equiv.refl_apply] at h
  exact h

lemma G0_actCh_preserves_delta (g : B.G0) (C D : ChType B) :
    B.δ (B.actCh g.1 C) (B.actCh g.1 D) = B.δ C D :=
  (B.deltaEquiv_spec g.1).2.2 g.2 C D

lemma continuous_actCh (g : G) :
    @Continuous (ChType B) (ChType B) B.chTop B.chTop (B.actCh g) := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  rw [(Topology.IsInducing.induced _).continuous_iff]
  change Continuous (fun C : ChType B => B.chamberPt (B.actCh g C) B.t)
  have heq : (fun C : ChType B => B.chamberPt (B.actCh g C) B.t) =
      (fun C : ChType B => boundaryAct hcat hiso o g (B.chamberPt C ((B.deltaEquiv g).symm B.t))) := by
    funext C
    have h := B.chamberPt_actCh g C ((B.deltaEquiv g).symm B.t)
    simpa using h
  rw [heq]
  exact (continuous_boundaryAct hcat hiso o g).comp (B.lemma_3_1_2 ((B.deltaEquiv g).symm B.t))

/-- Since `G₀` has finite index in `G` and `G` has full limit set `∂X`, `G₀` also has full
limit set `∂X`. -/
lemma G0_hasFullLimitSet (hlim : HasFullLimitSet G o) :
    ∀ ξ : GeodesicRay o, ∃ g : ℕ → B.G0, TendstoRay o (fun n => (g n).1 • o) ξ := by
  have : B.G0.FiniteIndex := B.G0_finiteIndex
  have : Finite (G ⧸ B.G0) := Subgroup.finite_quotient_of_finiteIndex
  -- Since `G₀` is normal in `G`, every `g : G` can be written as `(g * (rep q)⁻¹) * rep q`
  -- with `g * (rep q)⁻¹ ∈ G₀`.
  have hnorm : B.G0.Normal := B.G0_normal
  let rep : G ⧸ B.G0 → G := Quotient.out
  intro ξ
  obtain ⟨g, hg⟩ := hlim ξ
  let q : ℕ → G ⧸ B.G0 := fun n => QuotientGroup.mk (g n)
  obtain ⟨q₀, hq₀_inf⟩ := Finite.exists_infinite_fiber q
  have hfreq : ∃ᶠ n in atTop, q n = q₀ := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn1, hn2⟩ := ((Set.infinite_coe_iff.mp hq₀_inf).sdiff (Set.finite_Iio N)).nonempty
    exact ⟨n, not_lt.mp hn2, hn1⟩
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hmem : ∀ n, g (φ n) * (rep q₀)⁻¹ ∈ B.G0 := by
    intro n
    have hrel : (rep q₀)⁻¹ * g (φ n) ∈ B.G0 := by
      have hmk : (QuotientGroup.mk (rep q₀) : G ⧸ B.G0) = QuotientGroup.mk (g (φ n)) :=
        (Quotient.out_eq q₀).trans (hφ_eq n).symm
      exact QuotientGroup.eq.mp hmk
    have hconj := hnorm.conj_mem _ hrel (rep q₀)
    simpa [mul_assoc] using hconj
  refine ⟨fun n => ⟨g (φ n) * (rep q₀)⁻¹, hmem n⟩, ?_⟩
  have hsub : TendstoRay o (fun n => g (φ n) • o) ξ := by
    rw [tendstoRay_iff_rayProj hcat] at hg ⊢
    exact ⟨hg.1.comp hφ_mono.tendsto_atTop, fun r => (hg.2 r).comp hφ_mono.tendsto_atTop⟩
  exact tendstoRay_smul_right hcat hiso hsub (rep q₀)⁻¹

/-- A sequence `(g_n)` in `G₀` *leads from `D` to `C`* if `g_n • o → C(t)` and `g_n⁻¹ • o → D(op t)`. -/
def Leads (g : ℕ → B.G0) (D C : ChType B) : Prop :=
  TendstoRay o (fun n => (g n).1 • o) (B.chamberPt C B.t) ∧
  TendstoRay o (fun n => (g n).1⁻¹ • o) (B.chamberPt D (B.op B.t))

/-- **Lemma 3.3 (1a):** If `(g_n)` leads from `D` to `C` and `E_n → E ∈ Opp(D)`, then `g_n • E_n → C`. -/
theorem lemma_3_3_1a {w₀ : B.W} (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀)
    {g : ℕ → B.G0} {D C : ChType B} (hlead : B.Leads g D C)
    {E_seq : ℕ → ChType B} {E : ChType B}
    (hE_lim : @Tendsto ℕ (ChType B) E_seq atTop (@nhds _ B.chTop E))
    (hE_opp : B.δ E D = w₀) :
    @Tendsto ℕ (ChType B) (fun n => B.actCh (g n).1 (E_seq n)) atTop (@nhds _ B.chTop C) := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  rw [(Topology.IsInducing.induced _).tendsto_nhds_iff]
  change Tendsto (fun n => B.chamberPt (B.actCh (g n).1 (E_seq n)) B.t) atTop (nhds (B.chamberPt C B.t))
  simp_rw [B.G0_actCh_chamberPt]
  have hang : titsAngle (B.chamberPt E B.t) (B.chamberPt D (B.op B.t)) = Real.pi :=
    (B.hopp w₀ hw₀ E D).mp hE_opp _ (B.chamberPt_mem E B.t) (B.theta_chamberPt E B.t)
      _ (B.chamberPt_mem D (B.op B.t)) (B.theta_chamberPt D (B.op B.t))
  exact lemma_3_2_contraction hcat hiso hlead.1 hlead.2
    ((Topology.IsInducing.induced _).tendsto_nhds_iff.mp hE_lim) hang

/-- **Lemma 3.3 (1b):** If `(g_n)` leads from `D` to `C` and `E_n → E ∈ Opp(C)`, then `g_n⁻¹ • E_n → D`. -/
theorem lemma_3_3_1b {w₀ : B.W} (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀)
    {g : ℕ → B.G0} {D C : ChType B} (hlead : B.Leads g D C)
    {E_seq : ℕ → ChType B} {E : ChType B}
    (hE_lim : @Tendsto ℕ (ChType B) E_seq atTop (@nhds _ B.chTop E))
    (hE_opp : B.δ C E = w₀) :
    @Tendsto ℕ (ChType B) (fun n => B.actCh (g n).1⁻¹ (E_seq n)) atTop (@nhds _ B.chTop D) := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : CompactSpace (ChType B) := B.ch_compactSpace
  have : FirstCountableTopology (ChType B) := B.ch_firstCountable
  have : T2Space (GeodesicRay o) := ray_t2Space o
  -- Show `(g_n⁻¹ • E_n)(op t) → D(op t)` by Lemma 3.2, then deduce `g_n⁻¹ • E_n → D` by compactness!
  have hopt_lim : Tendsto (fun n => B.chamberPt (B.actCh (g n).1⁻¹ (E_seq n)) (B.op B.t))
      atTop (nhds (B.chamberPt D (B.op B.t))) := by
    have hinv_inv : (fun n => ((g n).1⁻¹)⁻¹ • o) = (fun n => (g n).1 • o) := by ext n; simp
    have hang : titsAngle (B.chamberPt E (B.op B.t)) (B.chamberPt C B.t) = Real.pi := by
      rw [titsAngle_symm]
      exact (B.hopp w₀ hw₀ C E).mp hE_opp _ (B.chamberPt_mem C B.t) (B.theta_chamberPt C B.t)
        _ (B.chamberPt_mem E (B.op B.t)) (B.theta_chamberPt E (B.op B.t))
    have hp_lim : Tendsto (fun n => B.chamberPt (E_seq n) (B.op B.t)) atTop
        (nhds (B.chamberPt E (B.op B.t))) :=
      (B.lemma_3_1_2 (B.op B.t)).continuousAt.tendsto.comp hE_lim
    have hact : ∀ n, B.chamberPt (B.actCh (g n).1⁻¹ (E_seq n)) (B.op B.t) =
        boundaryAct hcat hiso o (g n).1⁻¹ (B.chamberPt (E_seq n) (B.op B.t)) :=
      fun n => B.G0_actCh_chamberPt (g n)⁻¹ (E_seq n) (B.op B.t)
    simp_rw [hact]
    exact lemma_3_2_contraction hcat hiso hlead.2 (hinv_inv ▸ hlead.1) hp_lim hang
  -- Every cluster point `F` of `g_n⁻¹ • E_n` has `F(op t) = D(op t)`, hence `F = D`!
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hU_open, hU_mem, hfreq⟩
  have hfreq' : ∃ᶠ n in atTop, B.actCh (g n).1⁻¹ (E_seq n) ∉ U := Filter.not_eventually.mp hfreq
  obtain ⟨φ, hφ_mono, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨F, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => B.actCh (g (φ n)).1⁻¹ (E_seq (φ n))) (fun _ => Set.mem_univ _)
  have hF_opt : B.chamberPt F (B.op B.t) = B.chamberPt D (B.op B.t) := by
    have h1 := (B.lemma_3_1_2 (B.op B.t)).continuousAt.tendsto.comp hψ_lim
    have h2 := hopt_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  -- From `F(op t) = D(op t)` and `B.hopp`, `F` and `D` have the same opposite chambers.
  -- If `F ≠ D`, taking `v = (δ F D)⁻¹ * w₀` (so `ℓ(v) < ℓ(w₀)`) and choosing `H` with `δ D H = v`
  -- gives `δ F H = w₀` (hence `δ H F = w₀`), while `δ H D = v⁻¹ ≠ w₀`, a contradiction.
  have hFD : F = D := by
    have : IsWeylBuilding B.cs B.δ := B.isWeylBuilding
    have : Finite B.W := B.finite_W
    have : Nonempty (ChType B) := B.nonempty_Ch
    by_contra hne
    have hlen_pos : 0 < B.cs.length (B.δ F D) := by
      by_contra h0
      have h1 : B.δ F D = 1 := B.cs.length_eq_zero_iff.mp (by omega)
      exact hne (eq_of_dist_eq_one B.cs B.δ h1)
    let v := (B.δ F D)⁻¹ * w₀
    have hadd := length_add_inv_mul_longest B.cs B.δ B.isThickWeylBuilding hw₀ (B.δ F D)
    obtain ⟨H, hDH⟩ := exists_chamber_with_dist B.cs B.δ D v
    have hFH : B.δ F H = w₀ := by
      have hmul : B.δ F D * B.δ D H = w₀ := by rw [hDH]; simp [v]
      have hlen_add : B.cs.length (B.δ F D * B.δ D H) =
          B.cs.length (B.δ F D) + B.cs.length (B.δ D H) := by rw [hmul, hDH, hadd]
      rw [dist_mul_of_length_add B.cs B.δ hlen_add, hmul]
    have hw₀_inv : w₀⁻¹ = w₀ := by
      obtain ⟨w₀', _, huniq⟩ := existsUnique_longest B.cs B.δ B.isThickWeylBuilding
      have hw1 : w₀ = w₀' := huniq w₀ hw₀
      have hw2 : w₀⁻¹ = w₀' := huniq w₀⁻¹ fun w => by rw [B.cs.length_inv]; exact hw₀ w
      exact hw2.trans hw1.symm
    have hHF : B.δ H F = w₀ := by rw [dist_symm B.cs B.δ F H, hFH, hw₀_inv]
    have hHF_pi : titsAngle (B.chamberPt H B.t) (B.chamberPt F (B.op B.t)) = Real.pi :=
      (B.hopp w₀ hw₀ H F).mp hHF _ (B.chamberPt_mem H B.t) (B.theta_chamberPt H B.t)
        _ (B.chamberPt_mem F (B.op B.t)) (B.theta_chamberPt F (B.op B.t))
    rw [hF_opt] at hHF_pi
    have hHD : B.δ H D = w₀ := by
      rw [B.hopp w₀ hw₀]
      intro x hx hθx y hy hθy
      rw [B.eq_chamberPt_of_mem hx hθx, B.eq_chamberPt_of_mem hy hθy, hHF_pi]
    have hlen_HD : B.cs.length (B.δ H D) = B.cs.length ((B.δ F D)⁻¹ * w₀) := by
      rw [dist_symm B.cs B.δ D H, hDH, B.cs.length_inv]
    rw [hHD] at hlen_HD
    omega
  rw [hFD] at hψ_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ_lim.eventually (hU_open.mem_nhds hU_mem))
  exact hφ_not (ψ N) (hN N le_rfl)

/-- **Lemma 3.3 (1c):** If `(g_n)` leads from `D` to `C` and `h, k ∈ G₀`, then `(h g_n k)` leads
from `k⁻¹ • D` to `h • C`. -/
theorem lemma_3_3_1c {g : ℕ → B.G0} {D C : ChType B} (hlead : B.Leads g D C) (h k : B.G0) :
    B.Leads (fun n => h * g n * k) (B.actCh k.1⁻¹ D) (B.actCh h.1 C) := by
  constructor
  · have h1 := tendstoRay_smul_right hcat hiso (tendstoRay_smul_left hcat hiso hlead.1 h.1) k.1
    rw [B.G0_actCh_chamberPt h C B.t]
    simpa [Subgroup.coe_mul, mul_assoc] using h1
  · have h2 := tendstoRay_smul_right hcat hiso (tendstoRay_smul_left hcat hiso hlead.2 k.1⁻¹) h.1⁻¹
    have heq : (fun n => ((h * g n * k : B.G0).1)⁻¹ • o) =
        (fun n => (k.1⁻¹ * (g n).1⁻¹ * h.1⁻¹) • o) := by
      ext n; simp [Subgroup.coe_mul, mul_assoc]
    have hpt : B.chamberPt (B.actCh k.1⁻¹ D) (B.op B.t) =
        boundaryAct hcat hiso o k.1⁻¹ (B.chamberPt D (B.op B.t)) :=
      B.G0_actCh_chamberPt k⁻¹ D (B.op B.t)
    rw [heq, hpt]
    exact h2

/-- **Lemma 3.3 (2a):** For every `D ∈ Ch`, there exists a chamber `C` and a sequence `(g_n)` in
`G₀` leading from `D` to `C`. -/
theorem lemma_3_3_2a (hlim : HasFullLimitSet G o) {w₀ : B.W}
    (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀) (D : ChType B) :
    ∃ (C : ChType B) (g : ℕ → B.G0), B.Leads g D C := by
  have : IsWeylBuilding B.cs B.δ := B.isWeylBuilding
  have : T2Space (ΔSet B) := inferInstance
  obtain ⟨g', hg'⟩ := B.G0_hasFullLimitSet hlim (B.chamberPt D (B.op B.t))
  -- Take `g n = (g' n)⁻¹`, so `(g n)⁻¹ • o = g' n • o → D(op t)`.
  have hinf : Tendsto (fun n => dist o ((g' n).1⁻¹ • o)) atTop atTop := by
    have heq : (fun n => dist o ((g' n).1⁻¹ • o)) = (fun n => dist o ((g' n).1 • o)) := by
      ext n
      have h1 := (hiso (g' n).1).dist_eq ((g' n).1⁻¹ • o) o
      rw [smul_inv_smul, dist_comm ((g' n).1⁻¹ • o) o] at h1
      exact h1.symm
    rw [heq]; exact hg'.1
  obtain ⟨φ, ξ, hφ_mono, hξ⟩ := exists_tendstoRay_subseq hcat hinf
  let g : ℕ → B.G0 := fun n => (g' (φ n))⁻¹
  have hg_inv : TendstoRay o (fun n => (g n).1⁻¹ • o) (B.chamberPt D (B.op B.t)) := by
    have heq : (fun n => (g n).1⁻¹ • o) = (fun n => (g' (φ n)).1 • o) := by ext n; simp [g]
    rw [heq, tendstoRay_iff_rayProj hcat]
    rw [tendstoRay_iff_rayProj hcat] at hg'
    exact ⟨hg'.1.comp hφ_mono.tendsto_atTop, fun r => (hg'.2 r).comp hφ_mono.tendsto_atTop⟩
  have hg_fwd : TendstoRay o (fun n => (g n).1 • o) ξ := hξ
  -- Pick `E` opposite to `D` (`δ E D = w₀`); then `g_n • E(t) → ξ`, so `θ ξ = t` by Lemma 3.1(1)!
  obtain ⟨E, hED⟩ := exists_chamber_with_dist B.cs B.δ D w₀⁻¹
  have hED' : B.δ E D = w₀ := by rw [dist_symm B.cs B.δ D E, hED, inv_inv]
  have hang : titsAngle (B.chamberPt E B.t) (B.chamberPt D (B.op B.t)) = Real.pi :=
    (B.hopp w₀ hw₀ E D).mp hED' _ (B.chamberPt_mem E B.t) (B.theta_chamberPt E B.t)
      _ (B.chamberPt_mem D (B.op B.t)) (B.theta_chamberPt D (B.op B.t))
  have hcontr := lemma_3_2_contraction hcat hiso hg_fwd hg_inv (tendsto_const_nhds (x := B.chamberPt E B.t)) hang
  have hθξ : B.θ ξ = B.t := by
    have h1 := B.lemma_3_1_1.continuousAt.tendsto.comp hcontr
    have hconst : (B.θ ∘ fun n => boundaryAct hcat hiso o (g n).1 (B.chamberPt E B.t)) = fun _ => B.t :=
      funext fun n => by dsimp only [Function.comp_apply]; rw [B.G0_actCh_preserves_theta, B.theta_chamberPt]
    rw [hconst] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  -- Find `C : ChType B` with `C(t) = ξ`.
  obtain ⟨ι, hι, ⟨u, hu⟩, _⟩ := B.hA.2.2.2.2.2.2.1 ξ ξ
  obtain ⟨w, hw, hwu⟩ := B.hθ_orb ι hι u
  rw [hu, hθξ] at hwu
  let ι' : SphereVec B.d → GeodesicRay o := fun v => ι (applyOrth (⟨w, hw⟩⁻¹ : B.W).1 v)
  have hι' : ι' ∈ B.A := B.hA.2.2.2.2.1 ι hι _ (Subgroup.inv_mem _ hw)
  let C : ChType B := ⟨ι' '' ΔSet B, ι', hι', rfl⟩
  have hCt : B.chamberPt C B.t = ξ :=
    (B.eq_chamberPt_of_mem (C := C) ⟨B.t.1, B.t.2, by dsimp [ι']; rw [hwu]; simp [applyOrth, hu]⟩ hθξ).symm
  exact ⟨C, g, hCt.symm ▸ hg_fwd, hg_inv⟩

/-- **Lemma 3.3 (2b):** For every `C ∈ Ch`, there exists a chamber `D` and a sequence `(g_n)` in
`G₀` leading from `D` to `C`. -/
theorem lemma_3_3_2b (hlim : HasFullLimitSet G o) {w₀ : B.W}
    (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀) (C : ChType B) :
    ∃ (D : ChType B) (g : ℕ → B.G0), B.Leads g D C := by
  have : IsWeylBuilding B.cs B.δ := B.isWeylBuilding
  have : T2Space (ΔSet B) := inferInstance
  obtain ⟨g', hg'⟩ := B.G0_hasFullLimitSet hlim (B.chamberPt C B.t)
  have hinf : Tendsto (fun n => dist o ((g' n).1⁻¹ • o)) atTop atTop := by
    have heq : (fun n => dist o ((g' n).1⁻¹ • o)) = (fun n => dist o ((g' n).1 • o)) := by
      ext n
      have h1 := (hiso (g' n).1).dist_eq ((g' n).1⁻¹ • o) o
      rw [smul_inv_smul, dist_comm ((g' n).1⁻¹ • o) o] at h1
      exact h1.symm
    rw [heq]; exact hg'.1
  obtain ⟨φ, η, hφ_mono, hη⟩ := exists_tendstoRay_subseq hcat hinf
  let g : ℕ → B.G0 := fun n => g' (φ n)
  have hg_fwd : TendstoRay o (fun n => (g n).1 • o) (B.chamberPt C B.t) := by
    rw [tendstoRay_iff_rayProj hcat] at hg' ⊢
    exact ⟨hg'.1.comp hφ_mono.tendsto_atTop, fun r => (hg'.2 r).comp hφ_mono.tendsto_atTop⟩
  have hg_inv : TendstoRay o (fun n => (g n).1⁻¹ • o) η := hη
  obtain ⟨E, hCE⟩ := exists_chamber_with_dist B.cs B.δ C w₀
  have hang : titsAngle (B.chamberPt E (B.op B.t)) (B.chamberPt C B.t) = Real.pi := by
    rw [titsAngle_symm]
    exact (B.hopp w₀ hw₀ C E).mp hCE _ (B.chamberPt_mem C B.t) (B.theta_chamberPt C B.t)
      _ (B.chamberPt_mem E (B.op B.t)) (B.theta_chamberPt E (B.op B.t))
  have hinv_inv : (fun n => ((g n).1⁻¹)⁻¹ • o) = (fun n => (g n).1 • o) := by ext n; simp
  have hcontr := lemma_3_2_contraction hcat hiso hg_inv (hinv_inv ▸ hg_fwd)
    (tendsto_const_nhds (x := B.chamberPt E (B.op B.t))) hang
  have hθη : B.θ η = B.op B.t := by
    have h1 := B.lemma_3_1_1.continuousAt.tendsto.comp hcontr
    have hconst : (B.θ ∘ fun n => boundaryAct hcat hiso o (g n).1⁻¹ (B.chamberPt E (B.op B.t))) =
        fun _ => B.op B.t :=
      funext fun n => by
        dsimp only [Function.comp_apply]
        have h := B.G0_actCh_preserves_theta (g n)⁻¹ (B.chamberPt E (B.op B.t))
        rwa [B.theta_chamberPt] at h
    rw [hconst] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  obtain ⟨ι, hι, ⟨u, hu⟩, _⟩ := B.hA.2.2.2.2.2.2.1 η η
  obtain ⟨w, hw, hwu⟩ := B.hθ_orb ι hι u
  rw [hu, hθη] at hwu
  let ι' : SphereVec B.d → GeodesicRay o := fun v => ι (applyOrth (⟨w, hw⟩⁻¹ : B.W).1 v)
  have hι' : ι' ∈ B.A := B.hA.2.2.2.2.1 ι hι _ (Subgroup.inv_mem _ hw)
  let D : ChType B := ⟨ι' '' ΔSet B, ι', hι', rfl⟩
  have hDopt : B.chamberPt D (B.op B.t) = η :=
    (B.eq_chamberPt_of_mem (C := D) ⟨(B.op B.t).1, (B.op B.t).2,
      by dsimp [ι']; rw [hwu]; simp [applyOrth, hu]⟩ hθη).symm
  exact ⟨D, g, hg_fwd, hDopt.symm ▸ hg_inv⟩

end BuildingData

end SubgroupsCAT0Tits.Building

