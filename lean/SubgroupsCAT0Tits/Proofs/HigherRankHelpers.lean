-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Subadditive
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Schreier
public import SubgroupsCAT0Tits.Defs
public import SubgroupsCAT0Tits.Paper.Statements
public import SubgroupsCAT0Tits.Proofs.Amenability
public import SubgroupsCAT0Tits.Proofs.VisualBoundary
public import SubgroupsCAT0Tits.Proofs.CAT0Basics
public import SubgroupsCAT0Tits.Proofs.WalkBasics

/-!
# Helper Lemmas for Theorem 3.1 (Higher-Rank Subgroups)

Self-contained building blocks used in `HigherRank.lean`:
1. Countability and uniform finite-support probability measures on finitely generated groups.
2. Fekete's lemma for `walkExpectedDist` and positive drift on at least one factor of the
   minimal splitting (`exists_factor_positive_drift`).
3. Complete deduction of `Theorem_3_1_Part2_Stmt` from `Theorem_3_1_Part1_Stmt` and
   `lem:zero_drift_eucl` (`theorem_3_1_part2_of_part1`).
4. Centralizing stabilization in a finite-index subgroup `Γ₀' ≤ S.Γ₀` (`stabilize_in_factor_centralizing`).
5. Arzelà–Ascoli extraction of a `(j + 1)`-flat from half-`(j + 1)`-flats (`extract_half_flat_limit`)
   and cone-topology convergence of all positive-orthant rays.
6. Closedness and `π`-convexity of `⋂_{p ∈ M} B(p, π/2)` in a thick spherical building
   (`closed_ball_inter_pi_convex`).
-/

@[expose] public section

namespace SubgroupsCAT0Tits

open MeasureTheory Filter SubgroupsCAT0Tits.Boundary SubgroupsCAT0Tits.WalkBasics

/-! ### Section 1: Countability and Uniform Measures on Finitely Generated Groups -/

/-- Every finitely generated group is countable. -/
lemma countable_of_fg {G : Type*} [Group G] (hfg : Group.FG G) : Countable G := by
  obtain ⟨S, hS, hS_fin⟩ := Group.fg_iff.mp hfg
  let φ : FreeGroup S →* G := FreeGroup.lift Subtype.val
  have hsurj : Function.Surjective φ := by
    intro g
    have hg : g ∈ Subgroup.closure S := by
      rw [hS]; exact Subgroup.mem_top g
    have hle : Subgroup.closure S ≤ φ.range := by
      rw [Subgroup.closure_le]
      intro s hs
      exact ⟨FreeGroup.of ⟨s, hs⟩, by simp [φ]⟩
    exact hle hg
  have : Countable S := hS_fin.to_subtype.to_countable
  have : Countable (FreeGroup S) :=
    Function.Surjective.countable (f := fun l : List (S × Bool) => FreeGroup.mk l)
      Quot.exists_rep
  exact hsurj.countable

/-- `Group.FG` transfers across a multiplicative equivalence. -/
lemma fg_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (hG : Group.FG G) :
    Group.FG H := by
  obtain ⟨S, hS, hS_fin⟩ := Group.fg_iff.mp hG
  rw [Group.fg_iff]
  refine ⟨e '' S, ?_, hS_fin.image e⟩
  rw [eq_top_iff]
  intro y _
  have hx : e.symm y ∈ Subgroup.closure S := by
    rw [hS]; exact Subgroup.mem_top _
  have hmap : e (e.symm y) ∈ (Subgroup.closure S).map e.toMonoidHom :=
    Subgroup.mem_map_of_mem e.toMonoidHom hx
  rw [e.apply_symm_apply, MonoidHom.map_closure] at hmap
  exact hmap

/-- Uniform probability measure on a finite symmetric generating set containing `1` for any
finitely generated group `H`. -/
theorem exists_uniform_finset_prob {H : Type*} [Group H] (hfg : Group.FG H) :
    ∃ μ : CountableProb H,
      μ.IsSymmetric ∧
      μ.IsGenerating ∧
      μ.supp.Finite ∧
      (1 : H) ∈ μ.supp ∧
      (∃ c : ℝ, 0 < c ∧ ∀ g ∈ μ.supp, μ.weight g = c) ∧
      ∀ {X : Type*} [MetricSpace X] [MulAction H X] (o : X), μ.HasFiniteFirstMoment o := by
  classical
  obtain ⟨S₀_set, hS₀, hS₀_fin⟩ := Group.fg_iff.mp hfg
  let S₀ : Finset H := hS₀_fin.toFinset
  let S : Finset H := insert 1 (S₀ ∪ S₀.image (·⁻¹))
  have h1S : (1 : H) ∈ S := Finset.mem_insert_self 1 _
  have hS_ne : S.Nonempty := ⟨1, h1S⟩
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  let c : ℝ := 1 / (S.card : ℝ)
  have hc_pos : 0 < c := one_div_pos.mpr hcard_pos
  have hS_inv : ∀ g : H, g⁻¹ ∈ S ↔ g ∈ S := by
    have hdir : ∀ g : H, g ∈ S → g⁻¹ ∈ S := by
      intro g hg
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hg ⊢
      rcases hg with rfl | hg | ⟨a, ha, rfl⟩
      · left; simp
      · right; right; exact ⟨g, hg, rfl⟩
      · right; left; simpa using ha
    intro g
    exact ⟨fun h => by simpa using hdir g⁻¹ h, hdir g⟩
  let w : H → ℝ := fun g => if g ∈ S then c else 0
  have hw_nonneg : ∀ g, 0 ≤ w g := fun g => by
    dsimp [w]; split_ifs; exact hc_pos.le; exact le_rfl
  have hw_sum : HasSum w 1 := by
    have h1 : HasSum w (∑ g ∈ S, w g) :=
      hasSum_sum_of_ne_finset_zero fun g hg => by simp [w, hg]
    have h2 : ∑ g ∈ S, w g = 1 := by
      have : ∀ g ∈ S, w g = c := fun g hg => by simp [w, hg]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      dsimp [c]
      field_simp [hcard_pos.ne']
    rwa [h2] at h1
  let μ : CountableProb H :=
    { weight := w
      nonneg := hw_nonneg
      summable := hw_sum.summable
      tsum_eq_one := hw_sum.tsum_eq }
  have hsupp_eq : μ.supp = (S : Set H) := by
    ext g
    simp only [CountableProb.supp, Set.mem_ofPred_eq, Finset.mem_coe, μ, w]
    split_ifs with hg
    · simp [hc_pos, hg]
    · simp [hg]
  refine ⟨μ, ?_, ?_, ?_, ?_, ⟨c, hc_pos, ?_⟩, ?_⟩
  · intro g
    simp only [μ, w, hS_inv g]
  · rw [CountableProb.IsGenerating, hsupp_eq, eq_top_iff]
    intro g _
    have hg : g ∈ Subgroup.closure S₀_set := by
      rw [hS₀]; exact Subgroup.mem_top g
    exact (Subgroup.closure_mono (fun x hx => by
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_union]
      right; left; exact hS₀_fin.mem_toFinset.mpr hx)) hg
  · rw [hsupp_eq]; exact S.finite_toSet
  · rw [hsupp_eq]; exact Finset.mem_coe.mpr h1S
  · intro g hg
    rw [hsupp_eq] at hg
    simp only [Finset.mem_coe] at hg
    simp [μ, w, hg]
  · intro X _ _ o
    refine summable_of_ne_finset_zero (s := S) fun g hg => ?_
    simp [μ, w, hg]

/-! ### Section 2: Fekete's Lemma for Walk Drift & Factor Splitting -/

/-- Existence of a nonnegative linear drift limit `ℓ ≥ 0` for any walk with finite first moment
acting by isometries (Fekete's subadditive lemma applied to `walkExpectedDist`). -/
theorem exists_linearDrift {G X : Type*} [Group G] [Countable G] [MetricSpace X] [MulAction G X]
    (μ : CountableProb G) (o : X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (hmom : μ.HasFiniteFirstMoment o) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ HasLinearDrift μ o ℓ := by
  let h : Subadditive (fun n : ℕ => walkExpectedDist μ o n) :=
    fun m n => walkExpectedDist_add_le μ o hiso hmom m n
  have hnonneg : ∀ n : ℕ, 0 ≤ walkExpectedDist μ o n := fun n =>
    integral_nonneg fun _ => dist_nonneg
  have hbdd : BddBelow (Set.range fun n : ℕ => walkExpectedDist μ o n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hnonneg n) (Nat.cast_nonneg _)
  have htend : HasLinearDrift μ o h.lim := h.tendsto_lim hbdd
  have hlim_nonneg : 0 ≤ h.lim :=
    ge_of_tendsto htend (Eventually.of_forall fun n => div_nonneg (hnonneg n) (Nat.cast_nonneg n))
  exact ⟨h.lim, hlim_nonneg, htend⟩

/-- If a symmetric generating finite-first-moment random walk on `H₀ ≤ S.Γ₀` has positive linear
drift on `X' = ℝ^m × X₁ × ⋯ × X_k` and zero drift on `ℝ^m`, then it has positive linear drift
on some irreducible factor `X_i`. -/
theorem exists_factor_positive_drift
    {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (S : MinimalSplittingData Γ X) (H₀ : Subgroup S.Γ₀) [Countable H₀]
    (μ : CountableProb H₀)
    (hX_mom :
      letI : MulAction H₀ X :=
        { smul := fun h x => h.1.1 • x
          one_smul := fun x => one_smul Γ x
          mul_smul := fun a b x => mul_smul a.1.1 b.1.1 x }
      μ.HasFiniteFirstMoment (S.embed 0 S.o_i))
    (hX_pos :
      letI : MulAction H₀ X :=
        { smul := fun h x => h.1.1 • x
          one_smul := fun x => one_smul Γ x
          mul_smul := fun a b x => mul_smul a.1.1 b.1.1 x }
      HasPositiveLinearDrift μ (S.embed 0 S.o_i))
    (hE_zero :
      letI : MulAction H₀ (EuclideanSpace ℝ (Fin S.m)) :=
        { smul := fun h v => S.act_E.smul h.1 v
          one_smul := fun v => S.act_E.one_smul v
          mul_smul := fun a b v => S.act_E.mul_smul a.1 b.1 v }
      ¬ HasPositiveLinearDrift μ (0 : EuclideanSpace ℝ (Fin S.m))) :
    ∃ i : Fin S.k,
      letI := S.instMetric i
      letI := S.factorAction H₀ i
      μ.HasFiniteFirstMoment (S.o_i i) ∧ HasPositiveLinearDrift μ (S.o_i i) := by
  let actX : MulAction H₀ X :=
    { smul := fun h x => h.1.1 • x
      one_smul := fun x => one_smul Γ x
      mul_smul := fun a b x => mul_smul a.1.1 b.1.1 x }
  let actE : MulAction H₀ (EuclideanSpace ℝ (Fin S.m)) :=
    { smul := fun h v => S.act_E.smul h.1 v
      one_smul := fun v => S.act_E.one_smul v
      mul_smul := fun a b v => S.act_E.mul_smul a.1 b.1 v }
  let o' : X := S.embed 0 S.o_i
  have hdist_sq : ∀ h : H₀,
      dist o' (h • o') ^ 2 =
        dist (0 : EuclideanSpace ℝ (Fin S.m)) (h • (0 : EuclideanSpace ℝ (Fin S.m))) ^ 2 +
          ∑ i : Fin S.k, (@dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
            ((S.factorAction H₀ i).smul h (S.o_i i))) ^ 2 := by
    intro h
    change dist (S.embed 0 S.o_i) (h.1.1 • S.embed 0 S.o_i) ^ 2 = _
    rw [S.embed_equivar h.1 0 S.o_i, S.embed_dist_sq]
    rfl
  have hE_le : ∀ h : H₀,
      dist (0 : EuclideanSpace ℝ (Fin S.m)) (h • (0 : EuclideanSpace ℝ (Fin S.m))) ≤
        dist o' (h • o') := by
    intro h
    have hsq : dist (0 : EuclideanSpace ℝ (Fin S.m)) (h • (0 : EuclideanSpace ℝ (Fin S.m))) ^ 2 ≤
        dist o' (h • o') ^ 2 := by
      rw [hdist_sq h]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
    nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin S.m))) (y := h • (0 : EuclideanSpace ℝ (Fin S.m))),
               dist_nonneg (x := o') (y := h • o')]
  have hi_le : ∀ (i : Fin S.k) (h : H₀),
      @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i) ((S.factorAction H₀ i).smul h (S.o_i i)) ≤
        dist o' (h • o') := by
    intro i h
    have hsq : (@dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
        ((S.factorAction H₀ i).smul h (S.o_i i))) ^ 2 ≤ dist o' (h • o') ^ 2 := by
      rw [hdist_sq h]
      have hterm : (@dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
          ((S.factorAction H₀ i).smul h (S.o_i i))) ^ 2 ≤
          ∑ j : Fin S.k, (@dist (S.X_i j) (S.instMetric j).toDist (S.o_i j)
            ((S.factorAction H₀ j).smul h (S.o_i j))) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin S.k =>
          (@dist (S.X_i j) (S.instMetric j).toDist (S.o_i j)
            ((S.factorAction H₀ j).smul h (S.o_i j))) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [sq_nonneg (dist (0 : EuclideanSpace ℝ (Fin S.m)) (h • (0 : EuclideanSpace ℝ (Fin S.m))))]
    have hnn1 : 0 ≤ @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
        ((S.factorAction H₀ i).smul h (S.o_i i)) :=
      @dist_nonneg (S.X_i i) (S.instMetric i).toPseudoMetricSpace _ _
    nlinarith [dist_nonneg (x := o') (y := h • o')]
  have hdist_le_sum : ∀ h : H₀,
      dist o' (h • o') ≤
        dist (0 : EuclideanSpace ℝ (Fin S.m)) (h • (0 : EuclideanSpace ℝ (Fin S.m))) +
          ∑ i : Fin S.k, @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
            ((S.factorAction H₀ i).smul h (S.o_i i)) := by
    intro h
    have hsum_sq : ∀ (s : Finset (Fin S.k)) (f : Fin S.k → ℝ), (∀ i ∈ s, 0 ≤ f i) →
        ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_sq]
        have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
        have hfs : 0 ≤ ∑ i ∈ s, f i :=
          Finset.sum_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
        have ih' := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
        nlinarith
    have hS1 := hsum_sq Finset.univ
      (fun i => @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
        ((S.factorAction H₀ i).smul h (S.o_i i)))
      (fun i _ => @dist_nonneg (S.X_i i) (S.instMetric i).toPseudoMetricSpace _ _)
    have hS2 : 0 ≤ ∑ i : Fin S.k, @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
        ((S.factorAction H₀ i).smul h (S.o_i i)) :=
      Finset.sum_nonneg fun i _ => @dist_nonneg (S.X_i i) (S.instMetric i).toPseudoMetricSpace _ _
    have hsq : dist o' (h • o') ^ 2 ≤
        (dist (0 : EuclideanSpace ℝ (Fin S.m)) (h • (0 : EuclideanSpace ℝ (Fin S.m))) +
          ∑ i : Fin S.k, @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
            ((S.factorAction H₀ i).smul h (S.o_i i))) ^ 2 := by
      rw [hdist_sq h, add_sq]
      nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin S.m)))
        (y := h • (0 : EuclideanSpace ℝ (Fin S.m)))]
    nlinarith [dist_nonneg (x := o') (y := h • o'),
               dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin S.m)))
                 (y := h • (0 : EuclideanSpace ℝ (Fin S.m)))]
  have hE_mom : μ.HasFiniteFirstMoment (0 : EuclideanSpace ℝ (Fin S.m)) :=
    Summable.of_nonneg_of_le (fun g => mul_nonneg (μ.nonneg g) dist_nonneg)
      (fun g => mul_le_mul_of_nonneg_left (hE_le g) (μ.nonneg g)) hX_mom
  have hi_mom : ∀ i : Fin S.k,
      letI := S.instMetric i
      letI := S.factorAction H₀ i
      μ.HasFiniteFirstMoment (S.o_i i) := by
    intro i
    let _ := S.instMetric i
    let _ := S.factorAction H₀ i
    exact Summable.of_nonneg_of_le (fun g => mul_nonneg (μ.nonneg g) dist_nonneg)
      (fun g => mul_le_mul_of_nonneg_left (hi_le i g) (μ.nonneg g)) hX_mom
  have hE_iso : ∀ h : H₀, Isometry (fun v : EuclideanSpace ℝ (Fin S.m) => h • v) :=
    fun h => S.act_E_isom h.1
  obtain ⟨ℓ_E, hℓE_nn, hℓE_lim⟩ := exists_linearDrift μ (0 : EuclideanSpace ℝ (Fin S.m)) hE_iso hE_mom
  have hℓE_eq0 : ℓ_E = 0 := by
    rcases lt_or_eq_of_le hℓE_nn with hpos | heq
    · exact (hE_zero ⟨ℓ_E, hpos, hℓE_lim⟩).elim
    · exact heq.symm
  have hi_drift_ex : ∀ i : Fin S.k,
      letI := S.instMetric i
      letI := S.factorAction H₀ i
      ∃ ℓ_i : ℝ, 0 ≤ ℓ_i ∧ HasLinearDrift μ (S.o_i i) ℓ_i := by
    intro i
    let _ := S.instMetric i
    let _ := S.factorAction H₀ i
    exact exists_linearDrift μ (S.o_i i) (fun h => S.act_i_isom i h.1) (hi_mom i)
  choose ℓ_i hℓi_nn hℓi_lim using hi_drift_ex
  obtain ⟨ℓ_X, hℓX_pos, hℓX_lim⟩ := hX_pos
  have hexp_le : ∀ n : ℕ,
      walkExpectedDist μ o' n ≤
        walkExpectedDist μ (0 : EuclideanSpace ℝ (Fin S.m)) n +
          ∑ i : Fin S.k,
            letI := S.instMetric i
            letI := S.factorAction H₀ i
            walkExpectedDist μ (S.o_i i) n := by
    intro n
    dsimp [walkExpectedDist]
    let _ : ∀ _ : ℤ, MeasurableSpace H₀ := fun _ => ⊤
    have hint_E := integrable_dist_walkPos μ (0 : EuclideanSpace ℝ (Fin S.m)) hE_iso hE_mom n
    have hint_i : ∀ i : Fin S.k,
        letI := S.instMetric i
        letI := S.factorAction H₀ i
        Integrable (fun ω : ℤ → H₀ => dist (S.o_i i) (walkPos ω n • S.o_i i))
          (walkSpaceMeasure μ) := by
      intro i
      let _ := S.instMetric i
      let _ := S.factorAction H₀ i
      exact integrable_dist_walkPos μ (S.o_i i) (fun h => S.act_i_isom i h.1) (hi_mom i) n
    have hint_sum : Integrable
        (fun ω : ℤ → H₀ => ∑ i : Fin S.k,
          @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
            ((S.factorAction H₀ i).smul (walkPos ω n) (S.o_i i)))
        (walkSpaceMeasure μ) :=
      integrable_finsetSum Finset.univ fun i _ => hint_i i
    have hint_X : Integrable (fun ω : ℤ → H₀ => dist o' (walkPos ω n • o'))
        (walkSpaceMeasure μ) := by
      refine Integrable.mono' (hint_E.add hint_sum)
        ((measurable_from_top (f := fun g : H₀ => dist o' (g • o'))).comp
          (measurable_walkPos n)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg dist_nonneg]
      exact hdist_le_sum (walkPos ω n)
    calc ∫ ω, dist o' (walkPos ω n • o') ∂(walkSpaceMeasure μ)
        ≤ ∫ ω, (dist (0 : EuclideanSpace ℝ (Fin S.m))
            (walkPos ω n • (0 : EuclideanSpace ℝ (Fin S.m))) +
            ∑ i : Fin S.k, @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
              ((S.factorAction H₀ i).smul (walkPos ω n) (S.o_i i))) ∂(walkSpaceMeasure μ) :=
          integral_mono hint_X (hint_E.add hint_sum) (fun ω => hdist_le_sum (walkPos ω n))
      _ = (∫ ω, dist (0 : EuclideanSpace ℝ (Fin S.m))
            (walkPos ω n • (0 : EuclideanSpace ℝ (Fin S.m))) ∂(walkSpaceMeasure μ)) +
          ∫ ω, (∑ i : Fin S.k, @dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
            ((S.factorAction H₀ i).smul (walkPos ω n) (S.o_i i))) ∂(walkSpaceMeasure μ) :=
          integral_add hint_E hint_sum
      _ = _ := by
          congr 1
          exact integral_finsetSum Finset.univ fun i _ => hint_i i
  have hsum_tendsto :
      Tendsto (fun n : ℕ =>
        walkExpectedDist μ (0 : EuclideanSpace ℝ (Fin S.m)) n / (n : ℝ) +
          ∑ i : Fin S.k,
            (letI := S.instMetric i
             letI := S.factorAction H₀ i
             walkExpectedDist μ (S.o_i i) n) / (n : ℝ))
        atTop (nhds (ℓ_E + ∑ i : Fin S.k, ℓ_i i)) :=
    hℓE_lim.add (tendsto_finsetSum Finset.univ fun i _ => hℓi_lim i)
  have hℓX_le : ℓ_X ≤ ℓ_E + ∑ i : Fin S.k, ℓ_i i := by
    refine le_of_tendsto_of_tendsto' hℓX_lim hsum_tendsto fun n => ?_
    rw [← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right (hexp_le n) (Nat.cast_nonneg n)
  rw [hℓE_eq0, zero_add] at hℓX_le
  have hex_pos : ∃ i : Fin S.k, 0 < ℓ_i i := by
    by_contra hall
    push Not at hall
    have hsum_le0 : ∑ i : Fin S.k, ℓ_i i ≤ 0 :=
      Finset.sum_nonpos fun i _ => hall i
    linarith
  obtain ⟨i, hi_pos⟩ := hex_pos
  exact ⟨i, hi_mom i, ⟨ℓ_i i, hi_pos, hℓi_lim i⟩⟩

/-! ### Section 3: Complete Deduction of Theorem 3.1(2) from Theorem 3.1(1) + Zero Drift on `ℝ^m` -/

/-- Deduction of `Theorem_3_1_Part2_Stmt` from `Theorem_3_1_Part1_Stmt` and `lem:zero_drift_eucl`. -/
theorem theorem_3_1_part2_of_part1
    (hpart1 : Paper.Theorem_3_1_Part1_Stmt)
    (hzero_eucl : ∀ (_hrw : RandomWalkPublishedInputs) (m : ℕ) (H : Type) [Group H] [Countable H]
      [MulAction H (EuclideanSpace ℝ (Fin m))]
      (_hiso : ∀ h : H, Isometry (fun x : EuclideanSpace ℝ (Fin m) => h • x))
      (μ : CountableProb H),
      μ.IsSymmetric → μ.IsGenerating → μ.HasFiniteFirstMoment (0 : EuclideanSpace ℝ (Fin m)) →
      ¬ HasPositiveLinearDrift μ (0 : EuclideanSpace ℝ (Fin m))) :
    Paper.Theorem_3_1_Part2_Stmt := by
  intro hinp Γ X _ _ _ _ _ hact S hpart2 hfactors H
  by_cases ham : IsAmenableGroup H
  · exact Or.inl (hpart2.hAB H ham)
  · right
    obtain ⟨H', hH'_fg, hH'_notam⟩ := exists_fg_not_amenable ham
    let K : Subgroup Γ := H'.map H.subtype
    have hK_equiv : H' ≃* K := Subgroup.equivMapOfInjective H' H.subtype Subtype.val_injective
    have hK_fg : Group.FG K := fg_of_mulEquiv hK_equiv hH'_fg
    have hK_notam : ¬ IsAmenableGroup K := fun h =>
      hH'_notam (isAmenableGroup_of_mulEquiv hK_equiv.symm h)
    let K₀ : Subgroup K := S.Γ₀.subgroupOf K
    have : S.Γ₀.FiniteIndex := S.Γ₀_finIdx
    have : K₀.FiniteIndex := by
      have : Finite (Γ ⧸ S.Γ₀) := Subgroup.finite_quotient_of_finiteIndex
      let ψ : K ⧸ K₀ → Γ ⧸ S.Γ₀ :=
        Quotient.lift (fun k : K => (k.1 : Γ ⧸ S.Γ₀)) (fun a b hab => by
          have h1 : a⁻¹ * b ∈ K₀ := QuotientGroup.leftRel_apply.mp hab
          exact QuotientGroup.eq.mpr h1)
      have hψ_inj : Function.Injective ψ := by
        intro x y hxy
        induction x using QuotientGroup.induction_on with
        | H a =>
          induction y using QuotientGroup.induction_on with
          | H b =>
            have h1 : (a.1 : Γ ⧸ S.Γ₀) = (b.1 : Γ ⧸ S.Γ₀) := hxy
            have h2 : a.1⁻¹ * b.1 ∈ S.Γ₀ := QuotientGroup.eq.mp h1
            exact QuotientGroup.eq.mpr h2
      have : Finite (K ⧸ K₀) := Finite.of_injective ψ hψ_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    have hK₀_fg : Group.FG K₀ := by
      have := hK_fg
      exact Subgroup.fg_of_index_ne_zero K₀
    have hK₀_notam : ¬ IsAmenableGroup K₀ := fun h =>
      hK_notam (isAmenableGroup_of_finiteIndex K₀ h)
    let H₀ : Subgroup S.Γ₀ := K.subgroupOf S.Γ₀
    let eH₀ : K₀ ≃* H₀ :=
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have hH₀_fg : Group.FG H₀ := fg_of_mulEquiv eH₀ hK₀_fg
    have hH₀_notam : ¬ IsAmenableGroup H₀ := fun h =>
      hK₀_notam (isAmenableGroup_of_mulEquiv eH₀.symm h)
    have : Countable H₀ := countable_of_fg hH₀_fg
    obtain ⟨μ, hsym, hgen, hfin, h1supp, hunif, hmom_all⟩ := exists_uniform_finset_prob hH₀_fg
    let o' : X := S.embed 0 S.o_i
    have ho'_mem : o' ∈ Set.range (fun p : EuclideanSpace ℝ (Fin S.m) × (∀ i : Fin S.k, S.X_i i) =>
        S.embed p.1 p.2) := ⟨(0, S.o_i), rfl⟩
    let actX : MulAction H₀ X :=
      { smul := fun h x => h.1.1 • x
        one_smul := fun x => one_smul Γ x
        mul_smul := fun a b x => mul_smul a.1.1 b.1.1 x }
    have hX_pos : HasPositiveLinearDrift μ o' :=
      hpart2.kesten_pos_drift H₀ o' μ hH₀_fg hH₀_notam hsym hgen hfin h1supp hunif ho'_mem
    have hE_zero :
        letI : MulAction H₀ (EuclideanSpace ℝ (Fin S.m)) :=
          { smul := fun h v => S.act_E.smul h.1 v
            one_smul := fun v => S.act_E.one_smul v
            mul_smul := fun a b v => S.act_E.mul_smul a.1 b.1 v }
        ¬ HasPositiveLinearDrift μ (0 : EuclideanSpace ℝ (Fin S.m)) := by
      let _ : MulAction H₀ (EuclideanSpace ℝ (Fin S.m)) :=
        { smul := fun h v => S.act_E.smul h.1 v
          one_smul := fun v => S.act_E.one_smul v
          mul_smul := fun a b v => S.act_E.mul_smul a.1 b.1 v }
      exact hzero_eucl hinp.rw_inputs S.m H₀ (fun h => S.act_E_isom h.1) μ hsym hgen (hmom_all 0)
    obtain ⟨i, hi_mom, hi_pos⟩ :=
      exists_factor_positive_drift S H₀ μ (hmom_all o') hX_pos hE_zero
    have hfactor_hyp :
        letI := S.instMetric i
        HasFlatRankLE (S.X_i i) 1 ∨
          IsThickSphericalBuilding (GeodesicRay (S.o_i i)) titsAngle := by
      rcases hfactors i with hfr1 | hnor1
      · exact Or.inl hfr1
      · exact Or.inr (hpart2.wta26_rank_rigidity i hnor1)
    have hF2_H₀ : ContainsFreeSubgroup2 H₀ :=
      hpart1 hinp Γ X hact S H₀ hH₀_fg i μ hsym hgen hi_mom hi_pos hfactor_hyp
    have hF2_K₀ : ContainsFreeSubgroup2 K₀ :=
      containsFreeSubgroup2_of_injective eH₀.symm.toMonoidHom eH₀.symm.injective hF2_H₀
    have hF2_K : ContainsFreeSubgroup2 K := containsFreeSubgroup2_of_subgroup hF2_K₀
    have hF2_H' : ContainsFreeSubgroup2 H' :=
      containsFreeSubgroup2_of_injective hK_equiv.symm.toMonoidHom hK_equiv.symm.injective hF2_K
    exact containsFreeSubgroup2_of_subgroup hF2_H'

/-! ### Section 4: Centralizing Parallel-Set Stabilization in a Factor `X_i` -/

/-- Apply `parallel_set_stabilization` on `X` to a finitely generated subgroup `H_j ≤ Γ₀' ≤ S.Γ₀`
(where `Γ₀'` has finite index in `S.Γ₀`) fixing a ray `r₀` in the `i`-th factor `S.X_i i`,
and pass to a single left coset of `Γ₀'` to obtain a sequence `h_seq : ℕ → Γ₀'` that
**centralizes** `H_j` while pushing `r₀(t_n + ·)` locally uniformly to a geodesic line `σ` in `S.X_i i`. -/
theorem stabilize_in_factor_centralizing
    {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) (S : MinimalSplittingData Γ X) (i : Fin S.k)
    (Γ₀' : Subgroup S.Γ₀) [Γ₀'.FiniteIndex]
    (H_j : Subgroup Γ₀') (hfg : Group.FG H_j)
    (w₀ : S.X_i i)
    (r₀ : @GeodesicRay (S.X_i i) (S.instMetric i) w₀)
    (hfix :
      letI := S.instMetric i
      letI : MulAction H_j (S.X_i i) :=
        { smul := fun h x => (S.act_i i).smul h.1.1 x
          one_smul := fun x => (S.act_i i).one_smul x
          mul_smul := fun a b x => (S.act_i i).mul_smul a.1.1 b.1.1 x }
      ∀ h : H_j, BoundaryFixes h r₀) :
    letI := S.instMetric i
    ∃ (h_seq : ℕ → Γ₀') (t : ℕ → ℝ) (σ : ℝ → S.X_i i),
      (∀ n : ℕ, 0 ≤ t n) ∧
      Tendsto t atTop atTop ∧
      (∀ (n : ℕ) (h : H_j), h_seq n * h.1 * (h_seq n)⁻¹ = h.1) ∧
      IsGeodesicLine σ ∧
      (∀ (R ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (-R) R,
        0 ≤ t n + s ∧
        ∀ (hnn : 0 ≤ t n + s),
          dist ((S.act_i i).smul (h_seq n).1 (r₀ ⟨t n + s, hnn⟩)) (σ s) < ε) := by
  classical
  let _ := S.instMetric i
  let _ := S.instProper i
  -- Lift `r₀` to a ray `R₀` in `X` via `S.embed`
  let x₀ : ∀ l : Fin S.k, S.X_i l := Function.update S.o_i i w₀
  let o_X : X := S.embed 0 x₀
  have hdist_upd : ∀ a b : S.X_i i,
      dist (S.embed 0 (Function.update S.o_i i a)) (S.embed 0 (Function.update S.o_i i b)) =
        dist a b := by
    intro a b
    have hsq : dist (S.embed 0 (Function.update S.o_i i a))
        (S.embed 0 (Function.update S.o_i i b)) ^ 2 = dist a b ^ 2 := by
      rw [S.embed_dist_sq, dist_self, zero_pow two_ne_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        simp [Function.update_of_ne hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    nlinarith [dist_nonneg (x := S.embed 0 (Function.update S.o_i i a))
                 (y := S.embed 0 (Function.update S.o_i i b)),
               dist_nonneg (x := a) (y := b)]
  let R₀ : GeodesicRay o_X :=
    { toFun := fun s => S.embed 0 (Function.update S.o_i i (r₀ s))
      map_zero' := by simp [o_X, x₀, r₀.map_zero']
      dist_eq := fun s t => by rw [hdist_upd, r₀.dist_eq] }
  -- Map `H_j` and `Γ₀'` into `Γ`
  let incl : Γ₀' →* Γ := S.Γ₀.subtype.comp Γ₀'.subtype
  have hincl_inj : Function.Injective incl :=
    Subtype.val_injective.comp Subtype.val_injective
  let H_Γ : Subgroup Γ := H_j.map incl
  let hH_Γ_equiv : H_j ≃* H_Γ := Subgroup.equivMapOfInjective H_j incl hincl_inj
  have hH_Γ_fg : Group.FG H_Γ := fg_of_mulEquiv hH_Γ_equiv hfg
  have hH_Γ_fix : ∀ h : H_Γ, BoundaryFixes h.1 R₀ := by
    intro h
    obtain ⟨h', hh'⟩ := hH_Γ_equiv.surjective h
    have hval : h.1 = h'.1.1.1 := by
      rw [← hh']; rfl
    obtain ⟨C_i, hC_i⟩ := hfix h'
    let C_other : ℝ :=
      dist (0 : EuclideanSpace ℝ (Fin S.m)) (S.act_E.smul h'.1.1 0) ^ 2 +
        ∑ l : Fin S.k, (@dist (S.X_i l) (S.instMetric l).toDist (S.o_i l)
          ((S.act_i l).smul h'.1.1 (S.o_i l))) ^ 2
    refine ⟨Real.sqrt (max 0 C_other + max 0 C_i ^ 2), fun s => ?_⟩
    have hsq : dist (R₀ s) (h.1 • R₀ s) ^ 2 ≤ max 0 C_other + max 0 C_i ^ 2 := by
      rw [hval]
      change dist (S.embed 0 (Function.update S.o_i i (r₀ s)))
          (h'.1.1.1 • S.embed 0 (Function.update S.o_i i (r₀ s))) ^ 2 ≤ _
      rw [S.embed_equivar h'.1.1 0 (Function.update S.o_i i (r₀ s)), S.embed_dist_sq]
      have hsum_le :
          ∑ l : Fin S.k, (@dist (S.X_i l) (S.instMetric l).toDist
            (Function.update S.o_i i (r₀ s) l)
            ((S.act_i l).smul h'.1.1 (Function.update S.o_i i (r₀ s) l))) ^ 2 ≤
          (∑ l : Fin S.k, (@dist (S.X_i l) (S.instMetric l).toDist (S.o_i l)
            ((S.act_i l).smul h'.1.1 (S.o_i l))) ^ 2) + max 0 C_i ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hterm_i : (@dist (S.X_i i) (S.instMetric i).toDist
            (Function.update S.o_i i (r₀ s) i)
            ((S.act_i i).smul h'.1.1 (Function.update S.o_i i (r₀ s) i))) ^ 2 ≤ max 0 C_i ^ 2 := by
          simp only [Function.update_self]
          have hci := hC_i s
          have hle : dist (r₀ s) ((S.act_i i).smul h'.1.1 (r₀ s)) ≤ max 0 C_i :=
            le_trans hci (le_max_right 0 C_i)
          nlinarith [dist_nonneg (x := r₀ s) (y := (S.act_i i).smul h'.1.1 (r₀ s)),
                     le_max_left (0 : ℝ) C_i]
        have hrest : ∑ l ∈ Finset.univ.erase i,
            (@dist (S.X_i l) (S.instMetric l).toDist
              (Function.update S.o_i i (r₀ s) l)
              ((S.act_i l).smul h'.1.1 (Function.update S.o_i i (r₀ s) l))) ^ 2 =
            ∑ l ∈ Finset.univ.erase i,
            (@dist (S.X_i l) (S.instMetric l).toDist (S.o_i l)
              ((S.act_i l).smul h'.1.1 (S.o_i l))) ^ 2 := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          simp [Function.update_of_ne hli]
        rw [hrest]
        linarith [sq_nonneg (@dist (S.X_i i) (S.instMetric i).toDist (S.o_i i)
          ((S.act_i i).smul h'.1.1 (S.o_i i)))]
      have hC_other_le : C_other ≤ max 0 C_other := le_max_right 0 C_other
      linarith
    calc dist (R₀ s) (h.1 • R₀ s)
        = Real.sqrt (dist (R₀ s) (h.1 • R₀ s) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (max 0 C_other + max 0 C_i ^ 2) := Real.sqrt_le_sqrt hsq
  -- Apply `parallel_set_stabilization` on `X`
  obtain ⟨γ, g, t₀, Sigma_line, ht₀_nn, ht₀_top, hg_conj, _hS_line, hS_unif⟩ :=
    parallel_set_stabilization hact H_Γ hH_Γ_fg R₀ hH_Γ_fix
  -- Pass to a subsequence in a single left coset of `Γ₀'' = Γ₀'.map S.Γ₀.subtype ≤ Γ`
  let Γ₀'' : Subgroup Γ := Γ₀'.map S.Γ₀.subtype
  have : S.Γ₀.FiniteIndex := S.Γ₀_finIdx
  have : Γ₀''.FiniteIndex := by
    have hle : Γ₀'' ≤ S.Γ₀ := fun x hx => by
      rcases hx with ⟨y, _, rfl⟩; exact y.2
    have hrel : (Γ₀''.subgroupOf S.Γ₀).FiniteIndex := by
      have heq : Γ₀''.subgroupOf S.Γ₀ = Γ₀' := by
        ext y
        simp only [Subgroup.mem_subgroupOf, Γ₀'', Subgroup.mem_map, Subgroup.coe_subtype]
        exact ⟨fun ⟨z, hz, hzy⟩ => by rwa [← Subtype.ext hzy], fun hy => ⟨y, hy, rfl⟩⟩
      rw [heq]; infer_instance
    have hprod := Subgroup.relIndex_mul_index hle
    refine ⟨?_⟩
    intro h0
    rw [h0] at hprod
    have h1 : Γ₀''.relIndex S.Γ₀ ≠ 0 := by
      rw [Subgroup.relIndex]
      exact Subgroup.index_ne_zero_of_finite
    have h2 : S.Γ₀.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    exact mul_ne_zero h1 h2 hprod
  have : Finite (Γ ⧸ Γ₀'') := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨q₀, hq₀⟩ := Finite.exists_infinite_fiber (fun n : ℕ => (g n : Γ ⧸ Γ₀''))
  have hfreq : ∃ᶠ n in atTop, (g n : Γ ⧸ Γ₀'') = q₀ :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hq₀)
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
  -- Define `h_seq n := (g (φ 0))⁻¹ * g (φ n) ∈ Γ₀'`
  have hmem_Γ₀'' : ∀ n : ℕ, (g (φ 0))⁻¹ * g (φ n) ∈ Γ₀'' := by
    intro n
    have heq : (g (φ 0) : Γ ⧸ Γ₀'') = (g (φ n) : Γ ⧸ Γ₀'') := by rw [hφ_eq 0, hφ_eq n]
    exact QuotientGroup.eq.mp heq
  choose h_seq' hh_seq'_mem hh_seq'_eq using fun n : ℕ => hmem_Γ₀'' n
  let hseq : ℕ → Γ₀' := fun n => ⟨h_seq' n, hh_seq'_mem n⟩
  have hhseq_val : ∀ n : ℕ, (hseq n).1.1 = (g (φ 0))⁻¹ * g (φ n) := fun n => hh_seq'_eq n
  -- Centralizing property!
  have hcent : ∀ (n : ℕ) (h : H_j), hseq n * h.1 * (hseq n)⁻¹ = h.1 := by
    intro n h
    apply hincl_inj
    have hH_mem : (incl h.1) ∈ H_Γ := ⟨h, h.2, rfl⟩
    have hc1 := hg_conj (φ n) ⟨incl h.1, hH_mem⟩
    have hc0 := hg_conj (φ 0) ⟨incl h.1, hH_mem⟩
    have hval : incl (hseq n) = (g (φ 0))⁻¹ * g (φ n) := hhseq_val n
    rw [map_mul, map_mul, map_inv, hval]
    calc (g (φ 0))⁻¹ * g (φ n) * incl h.1 * ((g (φ 0))⁻¹ * g (φ n))⁻¹
        = (g (φ 0))⁻¹ * (g (φ n) * incl h.1 * (g (φ n))⁻¹) * g (φ 0) := by group
      _ = (g (φ 0))⁻¹ * (γ * incl h.1 * γ⁻¹) * g (φ 0) := by rw [hc1]
      _ = (g (φ 0))⁻¹ * (g (φ 0) * incl h.1 * (g (φ 0))⁻¹) * g (φ 0) := by rw [← hc0]
      _ = incl h.1 := by group
  -- Shifted limit line in `X` lies in `Set.range S.embed`
  let Sigma' : ℝ → X := fun s => (g (φ 0))⁻¹ • Sigma_line s
  have hS'_unif : ∀ (R ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (-R) R,
      0 ≤ t₀ (φ n) + s ∧
      ∀ (hnn : 0 ≤ t₀ (φ n) + s),
        dist ((hseq n).1.1 • R₀ ⟨t₀ (φ n) + s, hnn⟩) (Sigma' s) < ε := by
    intro R ε hε
    obtain ⟨N, hN⟩ := hS_unif R ε hε
    refine ⟨N, fun n hn s hs => ?_⟩
    have hφn : N ≤ φ n := le_trans hn (hφ_mono.id_le n)
    obtain ⟨hnn₀, hdist⟩ := hN (φ n) hφn s hs
    refine ⟨hnn₀, fun hnn => ?_⟩
    rw [hhseq_val n, mul_smul]
    dsimp [Sigma']
    rw [(hact.2.1 (g (φ 0))⁻¹).dist_eq]
    exact hdist hnn
  -- Extract the `X_i`-coordinate of `Sigma' s` (since `Set.range S.embed` is closed in `X`)
  have hS'_in_range : ∀ s : ℝ,
      Sigma' s ∈ Set.range (fun p : EuclideanSpace ℝ (Fin S.m) × (∀ l : Fin S.k, S.X_i l) =>
        S.embed p.1 p.2) := by
    intro s
    have htend : Tendsto
        (fun n : ℕ =>
          if hnn : 0 ≤ t₀ (φ n) + s then (hseq n).1.1 • R₀ ⟨t₀ (φ n) + s, hnn⟩ else o_X)
        atTop (nhds (Sigma' s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hS'_unif |s| ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hs_mem : s ∈ Set.Icc (-|s|) |s| := ⟨neg_abs_le s, le_abs_self s⟩
      obtain ⟨hnn, hd⟩ := hN n hn s hs_mem
      simp only [hnn, ↓reduceDIte]
      exact hd hnn
    refine S.embed_closedConvex.1.mem_of_tendsto htend (Eventually.of_forall fun n => ?_)
    split_ifs with hnn
    · change (hseq n).1.1 • S.embed 0 (Function.update S.o_i i (r₀ ⟨t₀ (φ n) + s, hnn⟩)) ∈ _
      rw [S.embed_equivar (hseq n).1]
      exact ⟨(S.act_E.smul (hseq n).1 0,
        fun l => (S.act_i l).smul (hseq n).1 (Function.update S.o_i i (r₀ ⟨t₀ (φ n) + s, hnn⟩) l)),
        rfl⟩
    · exact ⟨(0, x₀), rfl⟩
  choose p_S hp_S using hS'_in_range
  let σ : ℝ → S.X_i i := fun s => (p_S s).2 i
  have hσ_unif : ∀ (R ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (-R) R,
      0 ≤ t₀ (φ n) + s ∧
      ∀ (hnn : 0 ≤ t₀ (φ n) + s),
        dist ((S.act_i i).smul (hseq n).1 (r₀ ⟨t₀ (φ n) + s, hnn⟩)) (σ s) < ε := by
    intro R ε hε
    obtain ⟨N, hN⟩ := hS'_unif R ε hε
    refine ⟨N, fun n hn s hs => ?_⟩
    obtain ⟨hnn₀, hdist⟩ := hN n hn s hs
    refine ⟨hnn₀, fun hnn => ?_⟩
    have hlt := hdist hnn
    have hle : dist ((S.act_i i).smul (hseq n).1 (r₀ ⟨t₀ (φ n) + s, hnn⟩)) (σ s) ≤
        dist ((hseq n).1.1 • R₀ ⟨t₀ (φ n) + s, hnn⟩) (Sigma' s) := by
      have hsq : dist ((S.act_i i).smul (hseq n).1 (r₀ ⟨t₀ (φ n) + s, hnn⟩)) (σ s) ^ 2 ≤
          dist ((hseq n).1.1 • R₀ ⟨t₀ (φ n) + s, hnn⟩) (Sigma' s) ^ 2 := by
        rw [← hp_S s]
        change dist ((S.act_i i).smul (hseq n).1 (r₀ ⟨t₀ (φ n) + s, hnn⟩)) ((p_S s).2 i) ^ 2 ≤
          dist ((hseq n).1.1 • S.embed 0 (Function.update S.o_i i (r₀ ⟨t₀ (φ n) + s, hnn⟩)))
            (S.embed (p_S s).1 (p_S s).2) ^ 2
        rw [S.embed_equivar (hseq n).1, S.embed_dist_sq]
        have hterm : dist ((S.act_i i).smul (hseq n).1 (r₀ ⟨t₀ (φ n) + s, hnn⟩)) ((p_S s).2 i) ^ 2 ≤
            ∑ l : Fin S.k, (@dist (S.X_i l) (S.instMetric l).toDist
              ((S.act_i l).smul (hseq n).1 (Function.update S.o_i i (r₀ ⟨t₀ (φ n) + s, hnn⟩) l))
              ((p_S s).2 l)) ^ 2 := by
          have := Finset.single_le_sum (f := fun l : Fin S.k =>
            (@dist (S.X_i l) (S.instMetric l).toDist
              ((S.act_i l).smul (hseq n).1 (Function.update S.o_i i (r₀ ⟨t₀ (φ n) + s, hnn⟩) l))
              ((p_S s).2 l)) ^ 2)
            (fun l _ => sq_nonneg _) (Finset.mem_univ i)
          simpa [Function.update_self] using this
        linarith [sq_nonneg (dist (S.act_E.smul (hseq n).1 0) (p_S s).1)]
      nlinarith [dist_nonneg (x := (S.act_i i).smul (hseq n).1 (r₀ ⟨t₀ (φ n) + s, hnn⟩)) (y := σ s),
                 dist_nonneg (x := (hseq n).1.1 • R₀ ⟨t₀ (φ n) + s, hnn⟩) (y := Sigma' s)]
    exact lt_of_le_of_lt hle hlt
  have hσ_line : IsGeodesicLine σ := by
    intro s₁ s₂
    let R : ℝ := max |s₁| |s₂|
    have hs₁ : s₁ ∈ Set.Icc (-R) R :=
      ⟨neg_le.mp (le_trans (neg_le_abs s₁) (le_max_left _ _)),
       le_trans (le_abs_self s₁) (le_max_left _ _)⟩
    have hs₂ : s₂ ∈ Set.Icc (-R) R :=
      ⟨neg_le.mp (le_trans (neg_le_abs s₂) (le_max_right _ _)),
       le_trans (le_abs_self s₂) (le_max_right _ _)⟩
    have hdiff : ∀ ε > 0, abs (dist (σ s₁) (σ s₂) - |s₁ - s₂|) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hσ_unif R (ε / 2) (by linarith)
      obtain ⟨hnn1, hd1⟩ := hN N le_rfl s₁ hs₁
      obtain ⟨hnn2, hd2⟩ := hN N le_rfl s₂ hs₂
      have heq_n : dist ((S.act_i i).smul (hseq N).1 (r₀ ⟨t₀ (φ N) + s₁, hnn1⟩))
          ((S.act_i i).smul (hseq N).1 (r₀ ⟨t₀ (φ N) + s₂, hnn2⟩)) = |s₁ - s₂| := by
        rw [(S.act_i_isom i (hseq N).1).dist_eq]
        exact (r₀.dist_eq (⟨t₀ (φ N) + s₁, hnn1⟩ : NNReal) (⟨t₀ (φ N) + s₂, hnn2⟩ : NNReal)).trans
          (by change |(t₀ (φ N) + s₁) - (t₀ (φ N) + s₂)| = |s₁ - s₂|; ring_nf)
      have h1 := hd1 hnn1
      have h2 := hd2 hnn2
      have htri1 := dist_triangle (σ s₁)
        ((S.act_i i).smul (hseq N).1 (r₀ ⟨t₀ (φ N) + s₁, hnn1⟩)) (σ s₂)
      have htri2 := dist_triangle
        ((S.act_i i).smul (hseq N).1 (r₀ ⟨t₀ (φ N) + s₁, hnn1⟩))
        ((S.act_i i).smul (hseq N).1 (r₀ ⟨t₀ (φ N) + s₂, hnn2⟩)) (σ s₂)
      have htri3 := dist_triangle
        ((S.act_i i).smul (hseq N).1 (r₀ ⟨t₀ (φ N) + s₁, hnn1⟩)) (σ s₁)
        ((S.act_i i).smul (hseq N).1 (r₀ ⟨t₀ (φ N) + s₂, hnn2⟩))
      have htri4 := dist_triangle (σ s₁) (σ s₂)
        ((S.act_i i).smul (hseq N).1 (r₀ ⟨t₀ (φ N) + s₂, hnn2⟩))
      rw [dist_comm (σ s₁) ((S.act_i i).smul (hseq N).1 _)] at htri1
      rw [dist_comm (σ s₂) ((S.act_i i).smul (hseq N).1 _)] at htri4
      rw [abs_lt]
      constructor <;> linarith
    by_contra hne
    have hpos : 0 < abs (dist (σ s₁) (σ s₂) - |s₁ - s₂|) := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact lt_irrefl _ (hdiff _ hpos)
  refine ⟨hseq, fun n => t₀ (φ n), σ,
    fun n => ht₀_nn (φ n), ht₀_top.comp hφ_mono.tendsto_atTop, hcent, hσ_line, hσ_unif⟩

/-! ### Section 5: Arzelà–Ascoli Extraction of a Flat from Half-Flats -/

/-- Arzelà–Ascoli diagonal extraction for a sequence of `1`-Lipschitz maps
`Φ : ℕ → EuclideanSpace ℝ (Fin d) → X` into a proper metric space `X` whose values at `0` remain
bounded: extracts a strictly increasing subsequence converging locally uniformly on `ℝ^d`. -/
theorem extract_1lip_flat_limit {X : Type*} [MetricSpace X] [ProperSpace X] {d : ℕ}
    (o : X) (Φ : ℕ → EuclideanSpace ℝ (Fin d) → X)
    (h_lip : ∀ (n : ℕ) (u v : EuclideanSpace ℝ (Fin d)), dist (Φ n u) (Φ n v) ≤ dist u v)
    (D : ℝ) (h_bdd : ∀ n : ℕ, dist (Φ n 0) o ≤ D) :
    ∃ (ψ : ℕ → ℕ) (F : EuclideanSpace ℝ (Fin d) → X),
      StrictMono ψ ∧
      (∀ u : EuclideanSpace ℝ (Fin d), Tendsto (fun n : ℕ => Φ (ψ n) u) atTop (nhds (F u))) ∧
      (∀ (R ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ u : EuclideanSpace ℝ (Fin d),
        ‖u‖ ≤ R → dist (Φ (ψ n) u) (F u) < ε) := by
  classical
  let qEmbed : (Fin d → ℚ) → EuclideanSpace ℝ (Fin d) :=
    fun q => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (q i : ℝ))
  let B_pi : Set ((Fin d → ℚ) → X) :=
    Set.univ.pi (fun q => Metric.closedBall o (dist (qEmbed q) 0 + D))
  have hB_comp : IsCompact B_pi :=
    isCompact_univ_pi (fun q => isCompact_closedBall o _)
  let x_seq : ℕ → (Fin d → ℚ) → X := fun n q => Φ n (qEmbed q)
  have hx_mem : ∀ n : ℕ, x_seq n ∈ B_pi := by
    intro n q _
    rw [Metric.mem_closedBall]
    calc dist (Φ n (qEmbed q)) o
        ≤ dist (Φ n (qEmbed q)) (Φ n 0) + dist (Φ n 0) o := dist_triangle _ _ _
      _ ≤ dist (qEmbed q) 0 + D := add_le_add (h_lip n (qEmbed q) 0) (h_bdd n)
  obtain ⟨F_Q, _, ψ, hψ_mono, hψ_tendsto⟩ := hB_comp.tendsto_subseq hx_mem
  have hQ_lim : ∀ q : Fin d → ℚ,
      Tendsto (fun n : ℕ => Φ (ψ n) (qEmbed q)) atTop (nhds (F_Q q)) :=
    tendsto_pi_nhds.mp hψ_tendsto
  have hQ_dense : ∀ (u : EuclideanSpace ℝ (Fin d)) (δ : ℝ), 0 < δ →
      ∃ q : Fin d → ℚ, dist u (qEmbed q) < δ := by
    intro u δ hδ
    have hδ' : 0 < δ / ((d : ℝ) + 1) := div_pos hδ (by positivity)
    have hex : ∀ i : Fin d, ∃ q : ℚ, |u i - (q : ℝ)| < δ / ((d : ℝ) + 1) := fun i => by
      obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn
        (by linarith : u i - δ / ((d : ℝ) + 1) < u i + δ / ((d : ℝ) + 1))
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hex
    refine ⟨q, ?_⟩
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin d, dist (u i) (qEmbed q i) ^ 2 < δ ^ 2 := by
      have h1 : ∑ i : Fin d, dist (u i) (qEmbed q i) ^ 2 ≤
          ∑ _i : Fin d, (δ / ((d : ℝ) + 1)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hlt : dist (u i) (qEmbed q i) < δ / ((d : ℝ) + 1) := by
          rw [Real.dist_eq]
          exact hq i
        nlinarith [dist_nonneg (x := u i) (y := qEmbed q i)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have h2 : (d : ℝ) * (δ / ((d : ℝ) + 1)) ^ 2 < δ ^ 2 := by
        rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hd1)]
        have : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hδ]
      exact lt_of_le_of_lt h1 h2
    calc Real.sqrt (∑ i : Fin d, dist (u i) (qEmbed q i) ^ 2)
        < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum
      _ = δ := Real.sqrt_sq hδ.le
  have hF_cauchy : ∀ u : EuclideanSpace ℝ (Fin d), CauchySeq (fun n : ℕ => Φ (ψ n) u) := by
    intro u
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hqu⟩ := hQ_dense u (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hQ_lim q).cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := h_lip (ψ m) u (qEmbed q)
    have h2 := hN m hm n hn
    have h3 := h_lip (ψ n) (qEmbed q) u
    rw [dist_comm (qEmbed q) u] at h3
    have ht1 := dist_triangle (Φ (ψ m) u) (Φ (ψ m) (qEmbed q)) (Φ (ψ n) u)
    have ht2 := dist_triangle (Φ (ψ m) (qEmbed q)) (Φ (ψ n) (qEmbed q)) (Φ (ψ n) u)
    linarith
  have hF_lim_ex : ∀ u : EuclideanSpace ℝ (Fin d),
      ∃ y : X, Tendsto (fun n : ℕ => Φ (ψ n) u) atTop (nhds y) :=
    fun u => cauchySeq_tendsto_of_complete (hF_cauchy u)
  let F : EuclideanSpace ℝ (Fin d) → X := fun u => Classical.choose (hF_lim_ex u)
  have hF_lim : ∀ u, Tendsto (fun n : ℕ => Φ (ψ n) u) atTop (nhds (F u)) :=
    fun u => Classical.choose_spec (hF_lim_ex u)
  have hF_lip : ∀ u v : EuclideanSpace ℝ (Fin d), dist (F u) (F v) ≤ dist u v := by
    intro u v
    exact isClosed_Iic.mem_of_tendsto ((hF_lim u).dist (hF_lim v))
      (Eventually.of_forall fun n => h_lip (ψ n) u v)
  refine ⟨ψ, F, hψ_mono, hF_lim, fun R ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by linarith
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨pts, hpts_cov⟩ := hcomp.elim_finite_subcover
    (fun x : EuclideanSpace ℝ (Fin d) => Metric.ball x (ε / 3)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε3⟩)
  choose N_fn hN_fn using fun x : EuclideanSpace ℝ (Fin d) =>
    Metric.tendsto_atTop.mp (hF_lim x) (ε / 3) hε3
  refine ⟨pts.sup N_fn, fun n hn u hu => ?_⟩
  have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  rcases Set.mem_iUnion₂.mp (hpts_cov hu_mem) with ⟨x, hx_mem, hux⟩
  rw [Metric.mem_ball] at hux
  have hnx : N_fn x ≤ n := le_trans (Finset.le_sup (f := N_fn) hx_mem) hn
  have h1 := h_lip (ψ n) u x
  have h2 := hN_fn x n hnx
  have h3 := hF_lip x u
  rw [dist_comm x u] at h3
  have ht1 := dist_triangle (Φ (ψ n) u) (Φ (ψ n) x) (F u)
  have ht2 := dist_triangle (Φ (ψ n) x) (F x) (F u)
  linarith

/-- If a sequence of unit-speed rays `r_n : NNReal → Y` starting at points `r_n 0` converges
pointwise to a unit-speed ray `r : NNReal → Y` in a proper CAT(0) space `Y`, then their
asymptotic representatives starting at `o` converge in the cone topology on `GeodesicRay o`. -/
lemma tendsto_asymptotic_ray_of_pointwise {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) {o : Y}
    (r_seq : ℕ → NNReal → Y) (r : NNReal → Y)
    (ξ_seq : ℕ → GeodesicRay o) (ξ : GeodesicRay o)
    (hr_seq_isom : ∀ n s t, dist (r_seq n s) (r_seq n t) = |(s : ℝ) - (t : ℝ)|)
    (hr_isom : ∀ s t, dist (r s) (r t) = |(s : ℝ) - (t : ℝ)|)
    (hasym_seq : ∀ n, ∃ C : ℝ, ∀ t : NNReal, dist (r_seq n t) (ξ_seq n t) ≤ C)
    (hasym : ∃ C : ℝ, ∀ t : NNReal, dist (r t) (ξ t) ≤ C)
    (hpt : ∀ t : NNReal, Tendsto (fun n => r_seq n t) atTop (nhds (r t))) :
    Tendsto ξ_seq atTop (nhds ξ) := by
  have hmono_ray : ∀ (r' : NNReal → Y) (η : GeodesicRay o),
      (∀ s t, dist (r' s) (r' t) = |(s : ℝ) - (t : ℝ)|) →
      (∃ C : ℝ, ∀ t : NNReal, dist (r' t) (η t) ≤ C) →
      ∀ t : NNReal, dist (r' t) (η t) ≤ dist (r' 0) o := by
    intro r' η hr' ⟨C, hC⟩ t
    rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with h0 | ht_pos
    · have ht0 : t = 0 := NNReal.coe_eq_zero.mp h0.symm
      subst ht0; rw [η.map_zero']
    · by_contra hgt
      push Not at hgt
      set δ := dist (r' t) (η t) - dist (r' 0) o with hδ_def
      have hδ_pos : 0 < δ := sub_pos.mpr hgt
      let T_real : ℝ := max ((t : ℝ) + 1) ((t : ℝ) * (max 0 C + 1) / (δ / 2))
      have hT_pos : 0 < T_real := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ht_lt_T : (t : ℝ) < T_real := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      let T : NNReal := ⟨T_real, hT_pos.le⟩
      let γ₁ : ℝ → Y := fun s => r' (Real.toNNReal (s * T_real))
      let γ₂ : ℝ → Y := fun s => η (Real.toNNReal (s * T_real))
      have hγ₁ : IsGeodesicSegment (r' 0) (r' T) γ₁ := by
        refine ⟨?_, ?_, ?_⟩
        · simp [γ₁]
        · simp only [γ₁, one_mul, Real.toNNReal_of_nonneg hT_pos.le]; rfl
        · intro s hs u hu
          dsimp [γ₁]
          rw [hr', hr' 0 T]
          have hs' : 0 ≤ s * T_real := mul_nonneg hs.1 hT_pos.le
          have hu' : 0 ≤ u * T_real := mul_nonneg hu.1 hT_pos.le
          rw [Real.coe_toNNReal _ hs', Real.coe_toNNReal _ hu', NNReal.coe_zero]
          change |s * T_real - u * T_real| = |s - u| * |(0 : ℝ) - T_real|
          rw [zero_sub, abs_neg, abs_of_pos hT_pos, ← sub_mul, abs_mul, abs_of_pos hT_pos]
      have hγ₂ : IsGeodesicSegment o (η T) γ₂ := seg_of_ray η T
      let u : ℝ := (t : ℝ) / T_real
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht_pos.le hT_pos.le, (div_le_one hT_pos).mpr ht_lt_T.le⟩
      have hconv := cat0_dist_convex hcat hγ₁ hγ₂ hu_mem
      have huT : Real.toNNReal (u * T_real) = t := by
        rw [div_mul_cancel₀ _ hT_pos.ne', Real.toNNReal_coe]
      have hγ₁u : γ₁ u = r' t := by dsimp [γ₁]; rw [huT]
      have hγ₂u : γ₂ u = η t := by dsimp [γ₂]; rw [huT]
      rw [hγ₁u, hγ₂u] at hconv
      have h1 : (1 - u) * dist (r' 0) o ≤ dist (r' 0) o := by
        nlinarith [hu_mem.1, dist_nonneg (x := r' 0) (y := o)]
      have h2 : u * dist (r' T) (η T) ≤ δ / 2 := by
        have hCT : dist (r' T) (η T) ≤ max 0 C + 1 := le_trans (hC T) (by linarith [le_max_right (0 : ℝ) C])
        have hT_ge : (t : ℝ) * (max 0 C + 1) / (δ / 2) ≤ T_real := le_max_right _ _
        have hmul : (t : ℝ) * (max 0 C + 1) ≤ (δ / 2) * T_real := by
          have := (div_le_iff₀ (by linarith : 0 < δ / 2)).mp hT_ge
          linarith
        calc u * dist (r' T) (η T)
            ≤ u * (max 0 C + 1) := mul_le_mul_of_nonneg_left hCT hu_mem.1
          _ = ((t : ℝ) * (max 0 C + 1)) / T_real := by dsimp [u]; ring
          _ ≤ ((δ / 2) * T_real) / T_real := div_le_div_of_nonneg_right hmul hT_pos.le
          _ = δ / 2 := mul_div_cancel_right₀ _ hT_pos.ne'
      linarith
  rw [ray_tendsto_iff_pointwise]
  intro t
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with h0 | ht_pos
  · have ht0 : t = 0 := NNReal.coe_eq_zero.mp h0.symm
    subst ht0
    refine ⟨0, fun n _ => ?_⟩
    rw [(ξ_seq n).map_zero', ξ.map_zero', dist_self]
    exact hε
  · let D : ℝ := dist (r 0) o + 1
    have hD_pos : 0 < D := by linarith [dist_nonneg (x := r 0) (y := o)]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hpt 0) 1 zero_lt_one
    let T_real : ℝ := max ((t : ℝ) + 1) (2 * (t : ℝ) * (2 * D + 1) / ε)
    have hT_pos : 0 < T_real := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht_le_T : (t : ℝ) ≤ T_real := le_of_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    let T : NNReal := ⟨T_real, hT_pos.le⟩
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hpt T) 1 zero_lt_one
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : dist (r_seq n 0) (r 0) < 1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hnT : dist (r_seq n T) (r T) < 1 := hN₂ n (le_trans (le_max_right _ _) hn)
    have hd_seq : dist (r_seq n T) (ξ_seq n T) ≤ D := by
      calc dist (r_seq n T) (ξ_seq n T)
          ≤ dist (r_seq n 0) o := hmono_ray (r_seq n) (ξ_seq n) (hr_seq_isom n) (hasym_seq n) T
        _ ≤ dist (r_seq n 0) (r 0) + dist (r 0) o := dist_triangle _ _ _
        _ ≤ D := by dsimp [D]; linarith
    have hd_lim : dist (r T) (ξ T) ≤ D := by
      calc dist (r T) (ξ T)
          ≤ dist (r 0) o := hmono_ray r ξ hr_isom hasym T
        _ ≤ D := by dsimp [D]; linarith
    have hdist_T : dist (ξ_seq n T) (ξ T) ≤ 2 * D + 1 := by
      have h1 := dist_triangle (ξ_seq n T) (r_seq n T) (ξ T)
      have h2 := dist_triangle (r_seq n T) (r T) (ξ T)
      rw [dist_comm (ξ_seq n T) (r_seq n T)] at h1
      linarith
    have hmul := ray_dist_le_mul hcat (ξ_seq n) ξ (show t ≤ T from ht_le_T) hT_pos
    have hT_ge : 2 * (t : ℝ) * (2 * D + 1) / ε ≤ T_real := le_max_right _ _
    have hbound : (t : ℝ) * (2 * D + 1) ≤ (ε / 2) * T_real := by
      have := (div_le_iff₀ hε).mp hT_ge
      linarith
    calc dist (ξ_seq n t) (ξ t)
        ≤ (t : ℝ) / (T : ℝ) * dist (ξ_seq n T) (ξ T) := hmul
      _ ≤ (t : ℝ) / T_real * (2 * D + 1) :=
          mul_le_mul_of_nonneg_left hdist_T (div_nonneg ht_pos.le hT_pos.le)
      _ = ((t : ℝ) * (2 * D + 1)) / T_real := by ring
      _ ≤ ((ε / 2) * T_real) / T_real := div_le_div_of_nonneg_right hbound hT_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ _ hT_pos.ne'
      _ < ε := by linarith

/-! ### Section 6: Closedness and `π`-Convexity of `⋂_{p ∈ M} B(p, π/2)` -/

/-- In a thick spherical building `(GeodesicRay o, titsAngle)` of a proper CAT(0) space `Y`,
given a nonempty set `M ⊆ GeodesicRay o` of Tits diameter `≤ π/2`, the intersection of closed
`π/2`-balls `C = {q | ∀ p ∈ M, titsAngle p q ≤ π/2}` is nonempty, `titsAngle`-closed,
`π`-convex, and has radius `≤ π/2` (satisfying every hypothesis of `balser_lytchak_center`). -/
theorem closed_ball_inter_pi_convex
    {Y : Type} [MetricSpace Y] [ProperSpace Y] (o : Y) (hcat : IsCAT0 Y)
    (heq : SphericalBuildingEquatorInputs)
    {d : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
    {A : Set (SphereVec d → GeodesicRay o)}
    (hA : IsKleinerLeebThickAtlas titsAngle W A)
    (M : Set (GeodesicRay o)) (hM_ne : M.Nonempty)
    (hM_diam : ∀ p ∈ M, ∀ q ∈ M, titsAngle p q ≤ Real.pi / 2) :
    let C : Set (GeodesicRay o) := {q | ∀ p ∈ M, titsAngle p q ≤ Real.pi / 2}
    C.Nonempty ∧
    (∀ (x : ℕ → GeodesicRay o) (y : GeodesicRay o),
      (∀ n, x n ∈ C) → Tendsto (fun n => titsAngle (x n) y) atTop (nhds 0) → y ∈ C) ∧
    (∀ x ∈ C, ∀ y ∈ C, titsAngle x y < Real.pi →
      ∀ z : GeodesicRay o, titsAngle x z + titsAngle z y = titsAngle x y → z ∈ C) ∧
    (∃ p₀ ∈ C, ∀ q ∈ C, titsAngle p₀ q ≤ Real.pi / 2) := by
  intro C
  obtain ⟨p₀, hp₀⟩ := hM_ne
  have hp₀_C : p₀ ∈ C := fun p hp => hM_diam p hp p₀ hp₀
  have htri : ∀ x y z : GeodesicRay o, titsAngle x z ≤ titsAngle x y + titsAngle y z :=
    hA.2.2.2.2.2.2.2.2
  refine ⟨⟨p₀, hp₀_C⟩, ?_, ?_, ⟨p₀, hp₀_C, fun q hq => hq p₀ hp₀⟩⟩
  · -- `titsAngle`-closed
    intro x y hx hlim p hp
    have hle : ∀ n, titsAngle p y ≤ Real.pi / 2 + titsAngle (x n) y := fun n => by
      linarith [htri p (x n) y, hx n p hp]
    have hlim' : Tendsto (fun n => Real.pi / 2 + titsAngle (x n) y) atTop (nhds (Real.pi / 2)) := by
      have h := (tendsto_const_nhds (x := Real.pi / 2)).add hlim
      rwa [add_zero] at h
    exact ge_of_tendsto hlim' (Eventually.of_forall hle)
  · -- `π`-convex via `cat1_unique_geodesic` + apartment antipode formula
    obtain ⟨v₀, _, t, op, M_cox, cs, n, u, θ, δ,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hant, _⟩ :=
      heq.weyl_theory_full (GeodesicRay o) titsAngle d W A hA
    intro x hx y hy hlt z hz p hp
    -- Common apartment containing `x` and `y`
    obtain ⟨ι, hι, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := hA.2.2.2.2.2.2.1 x y
    have hι_dist : ∀ a b : SphereVec d, titsAngle (ι a) (ι b) = sphereDist a b := hA.2.2.2.1 ι hι
    have hα_eq : sphereDist u₁ u₂ = titsAngle x y := by rw [← hι_dist, hu₁, hu₂]
    set α := titsAngle x y with hα_def
    set r := titsAngle x z with hr_def
    have hr_nn : 0 ≤ r := titsAngle_nonneg x z
    have hzy_nn : 0 ≤ titsAngle z y := titsAngle_nonneg z y
    have hr_le : r ≤ α := by linarith
    have hzy_eq : titsAngle z y = α - r := by linarith
    -- Handle degenerate case `α = 0` (`x = y = z`)
    rcases eq_or_lt_of_le (titsAngle_nonneg x y) with hα0 | hα_pos
    · have hr0 : r = 0 := by linarith
      have hzx : z = x := by
        have := heq.cat1_unique_geodesic o hcat x y z x 0 hlt le_rfl (by linarith) hr0
          (by linarith) (titsAngle_self x) (by linarith)
        exact this
      rw [hzx]; exact hx p hp
    · -- Nondegenerate `0 < α < π`: construct the spherical geodesic point `w` between `u₁` and `u₂`
      have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hlt
      let a₁ : ℝ := Real.sin (α - r) / Real.sin α
      let a₂ : ℝ := Real.sin r / Real.sin α
      have ha₁_nn : 0 ≤ a₁ :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_pos.le
      have ha₂_nn : 0 ≤ a₂ :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr_nn (by linarith)) hsin_pos.le
      let w_vec : EuclideanSpace ℝ (Fin d) := a₁ • u₁.1 + a₂ • u₂.1
      have hcos_α : inner ℝ u₁.1 u₂.1 = Real.cos α := by
        rw [← hα_eq]; dsimp only [sphereDist]
        rw [Real.cos_arccos]
        · exact (neg_le_iff_add_nonneg.mpr (by
            have h := abs_real_inner_le_norm u₁.1 u₂.1
            rw [u₁.2, u₂.2, mul_one, abs_le] at h; linarith))
        · have h := abs_real_inner_le_norm u₁.1 u₂.1
          rw [u₁.2, u₂.2, mul_one, abs_le] at h; exact h.2
      have hw_norm_sq : ‖w_vec‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha₁_nn,
            Real.norm_of_nonneg ha₂_nn, u₁.2, u₂.2, mul_one, mul_one,
            real_inner_smul_left, real_inner_smul_right, hcos_α]
        dsimp [a₁, a₂]
        have htrig : Real.sin (α - r) ^ 2 + 2 * (Real.sin (α - r) * (Real.sin r * Real.cos α)) +
            Real.sin r ^ 2 = Real.sin α ^ 2 := by
          rw [Real.sin_sub]
          have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
          have hscr : Real.sin r ^ 2 + Real.cos r ^ 2 = 1 := Real.sin_sq_add_cos_sq r
          nlinarith
        field_simp [hsin_pos.ne']
        linarith
      have hw_norm : ‖w_vec‖ = 1 := by nlinarith [norm_nonneg w_vec]
      let w : SphereVec d := ⟨w_vec, hw_norm⟩
      have h_in1 : inner ℝ u₁.1 w.1 = Real.cos r := by
        change inner ℝ u₁.1 (a₁ • u₁.1 + a₂ • u₂.1) = Real.cos r
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, u₁.2, one_pow, mul_one, hcos_α]
        dsimp [a₁, a₂]
        rw [Real.sin_sub]
        field_simp [hsin_pos.ne']
        ring
      have h_in2 : inner ℝ w.1 u₂.1 = Real.cos (α - r) := by
        change inner ℝ (a₁ • u₁.1 + a₂ • u₂.1) u₂.1 = Real.cos (α - r)
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, u₂.2, one_pow, mul_one, hcos_α]
        dsimp [a₁, a₂]
        rw [Real.sin_sub, Real.cos_sub]
        have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
        field_simp [hsin_pos.ne']
        have h1 : Real.sin r * (Real.sin α ^ 2 + Real.cos α ^ 2) = Real.sin r := by rw [hsc, mul_one]
        linarith
      have hd1 : titsAngle x (ι w) = r := by
        rw [← hu₁, hι_dist]; dsimp only [sphereDist]
        rw [h_in1, Real.arccos_cos hr_nn (by linarith)]
      have hd2 : titsAngle (ι w) y = α - r := by
        rw [← hu₂, hι_dist]; dsimp only [sphereDist]
        rw [h_in2, Real.arccos_cos (by linarith) (by linarith)]
      have hz_eq : z = ι w :=
        heq.cat1_unique_geodesic o hcat x y z (ι w) r hlt hr_nn hr_le rfl hzy_eq hd1 hd2
      -- Apply the apartment antipode formula to `p` and `ι`
      obtain ⟨hant_ne, hant_eq⟩ := hant p ι hι
      have : Nonempty {a : SphereVec d | titsAngle p (ι a) = Real.pi} := hant_ne.to_subtype
      have h_nonpos : ∀ a : {a : SphereVec d | titsAngle p (ι a) = Real.pi},
          inner ℝ u₁.1 a.1 ≤ 0 ∧ inner ℝ u₂.1 a.1 ≤ 0 := by
        intro a
        have hbdd : ∀ v : SphereVec d,
            BddBelow (Set.range fun b : {b : SphereVec d | titsAngle p (ι b) = Real.pi} =>
              sphereDist v b.1) := fun v =>
          ⟨0, by rintro _ ⟨b, rfl⟩; exact Real.arccos_nonneg _⟩
        have h1 : Real.pi / 2 ≤ sphereDist u₁ a.1 := by
          have hle := hx p hp
          rw [← hu₁, hant_eq u₁] at hle
          have hinf : Real.pi / 2 ≤ ⨅ b : {b : SphereVec d | titsAngle p (ι b) = Real.pi},
              sphereDist u₁ b.1 := by linarith
          exact le_trans hinf (ciInf_le (hbdd u₁) a)
        have h2 : Real.pi / 2 ≤ sphereDist u₂ a.1 := by
          have hle := hy p hp
          rw [← hu₂, hant_eq u₂] at hle
          have hinf : Real.pi / 2 ≤ ⨅ b : {b : SphereVec d | titsAngle p (ι b) = Real.pi},
              sphereDist u₂ b.1 := by linarith
          exact le_trans hinf (ciInf_le (hbdd u₂) a)
        have hcos_le : ∀ v : SphereVec d, Real.pi / 2 ≤ sphereDist v a.1 → inner ℝ v.1 a.1 ≤ 0 := by
          intro v hv
          have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) hv
          rw [Real.cos_pi_div_two, Real.cos_arccos] at hc
          · exact hc
          · have h := abs_real_inner_le_norm v.1 a.1
            rw [v.2, a.1.2, mul_one, abs_le] at h; exact h.1
          · have h := abs_real_inner_le_norm v.1 a.1
            rw [v.2, a.1.2, mul_one, abs_le] at h; exact h.2
        exact ⟨hcos_le u₁ h1, hcos_le u₂ h2⟩
      have hw_ge : ∀ a : {a : SphereVec d | titsAngle p (ι a) = Real.pi},
          Real.pi / 2 ≤ sphereDist w a.1 := by
        intro a
        have hin : inner ℝ w.1 a.1 ≤ 0 := by
          change inner ℝ (a₁ • u₁.1 + a₂ • u₂.1) a.1 ≤ 0
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha₁_nn (h_nonpos a).1)
            (mul_nonpos_of_nonneg_of_nonpos ha₂_nn (h_nonpos a).2)
        dsimp only [sphereDist]
        rw [← Real.arccos_zero]
        exact Real.arccos_le_arccos hin
      rw [hz_eq, hant_eq w]
      have hinf : Real.pi / 2 ≤ ⨅ a : {a : SphereVec d | titsAngle p (ι a) = Real.pi},
          sphereDist w a.1 := le_ciInf hw_ge
      linarith

/-! ### Section 7: Boundary Spheres of Flats and Half-Flat Limits -/

/-- Any unit-speed ray `r : NNReal → Y` in a proper CAT(0) space `Y` is asymptotic to a unique
geodesic ray starting at basepoint `o`, with `dist (η t) (r t) ≤ dist o (r 0)` for all `t`. -/
lemma exists_asymptotic_ray_of_unit {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) (o : Y) (r : NNReal → Y)
    (hr : ∀ s t : NNReal, dist (r s) (r t) = |(s : ℝ) - (t : ℝ)|) :
    ∃ η : GeodesicRay o, ∀ t : NNReal, dist (η t) (r t) ≤ dist o (r 0) := by
  have hinf : Tendsto (fun n : ℕ => dist o (r (n : NNReal))) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + dist o (r 0))
    refine ⟨N, fun n hn => ?_⟩
    have hrn : dist (r 0) (r (n : NNReal)) = (n : ℝ) := by
      rw [hr 0 (n : NNReal)]
      simp [NNReal.coe_zero, NNReal.coe_natCast]
    have htri := dist_triangle (r 0) o (r (n : NNReal))
    rw [dist_comm (r 0) o] at htri
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  obtain ⟨φ, η, hφ, hlim⟩ := exists_tendstoRay_subseq hcat hinf
  refine ⟨η, fun t => ?_⟩
  have hlim_t := ((tendstoRay_iff_rayProj hcat).mp hlim).2 t
  have hdist_lim : Tendsto (fun n => dist (rayProj hcat o (r (φ n : NNReal)) t) (r t))
      atTop (nhds (dist (η t) (r t))) := hlim_t.dist tendsto_const_nhds
  have hdn_top : Tendsto (fun n => dist o (r (φ n : NNReal))) atTop atTop :=
    hinf.comp hφ.tendsto_atTop
  have hrhs_lim : Tendsto
      (fun n : ℕ => dist o (r 0) + (t : ℝ) * dist o (r 0) / dist o (r (φ n : NNReal)))
      atTop (nhds (dist o (r 0))) := by
    have h0 : Tendsto (fun n : ℕ => (t : ℝ) * dist o (r 0) / dist o (r (φ n : NNReal)))
        atTop (nhds 0) := tendsto_const_nhds.div_atTop hdn_top
    have h1 := (tendsto_const_nhds (x := dist o (r 0))).add h0
    rwa [add_zero] at h1
  refine le_of_tendsto_of_tendsto hdist_lim hrhs_lim ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) + dist o (r 0) + 1)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hφn_ge : (N : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (le_trans hn (hφ.id_le n))
  have hrn : dist (r 0) (r (φ n : NNReal)) = (φ n : ℝ) := by
    rw [hr 0 (φ n : NNReal)]; simp
  have hdn_lo : (φ n : ℝ) - dist o (r 0) ≤ dist o (r (φ n : NNReal)) := by
    have htri := dist_triangle (r 0) o (r (φ n : NNReal))
    rw [dist_comm (r 0) o] at htri
    linarith
  have hdn_hi : dist o (r (φ n : NNReal)) ≤ (φ n : ℝ) + dist o (r 0) := by
    have htri := dist_triangle o (r 0) (r (φ n : NNReal))
    linarith
  have hdn_ge_t : (t : ℝ) ≤ dist o (r (φ n : NNReal)) := by linarith
  have hdn_pos : 0 < dist o (r (φ n : NNReal)) := by linarith [NNReal.coe_nonneg t]
  have hφn_pos : (0 : ℝ) < (φ n : ℝ) := by linarith [NNReal.coe_nonneg t, dist_nonneg (x := o) (y := r 0)]
  let u : ℝ := (t : ℝ) / dist o (r (φ n : NNReal))
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (NNReal.coe_nonneg t) hdn_pos.le, (div_le_one hdn_pos).mpr hdn_ge_t⟩
  have hproj_eq : rayProj hcat o (r (φ n : NNReal)) t =
      geoSeg hcat o (r (φ n : NNReal)) u := by
    dsimp [rayProj, u]
    rw [min_eq_right hu_mem.2]
  let γ₂ : ℝ → Y := fun s => r (Real.toNNReal (s * (φ n : ℝ)))
  have hγ₂ : IsGeodesicSegment (r 0) (r (φ n : NNReal)) γ₂ := by
    refine ⟨?_, ?_, ?_⟩
    · simp [γ₂]
    · simp only [γ₂, one_mul, Real.toNNReal_of_nonneg hφn_pos.le]; rfl
    · intro s hs v hv
      dsimp [γ₂]
      rw [hr, hrn]
      have hs' : 0 ≤ s * (φ n : ℝ) := mul_nonneg hs.1 hφn_pos.le
      have hv' : 0 ≤ v * (φ n : ℝ) := mul_nonneg hv.1 hφn_pos.le
      rw [Real.coe_toNNReal _ hs', Real.coe_toNNReal _ hv', ← sub_mul, abs_mul, abs_of_pos hφn_pos]
  have hconv := cat0_dist_convex hcat (geoSeg_spec hcat o (r (φ n : NNReal))) hγ₂ hu_mem
  rw [dist_self, mul_zero, add_zero] at hconv
  have h1 : dist (rayProj hcat o (r (φ n : NNReal)) t) (γ₂ u) ≤ dist o (r 0) := by
    rw [hproj_eq]
    exact le_trans hconv (by nlinarith [hu_mem.1, dist_nonneg (x := o) (y := r 0)])
  have h2 : dist (γ₂ u) (r t) ≤ (t : ℝ) * dist o (r 0) / dist o (r (φ n : NNReal)) := by
    dsimp [γ₂]
    rw [hr, Real.coe_toNNReal _ (mul_nonneg hu_mem.1 hφn_pos.le)]
    have hdiff : u * (φ n : ℝ) - (t : ℝ) =
        (t : ℝ) * ((φ n : ℝ) - dist o (r (φ n : NNReal))) / dist o (r (φ n : NNReal)) := by
      dsimp [u]; field_simp [hdn_pos.ne']
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg (NNReal.coe_nonneg t), abs_of_pos hdn_pos]
    have habs : |(φ n : ℝ) - dist o (r (φ n : NNReal))| ≤ dist o (r 0) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs (NNReal.coe_nonneg t)) hdn_pos.le
  linarith [dist_triangle (rayProj hcat o (r (φ n : NNReal)) t) (γ₂ u) (r t)]

/-- The boundary point `rayOfFlat hcat o F hF u : GeodesicRay o` represented by the ray
`s ↦ F (s • u)` in an isometrically embedded `r`-flat `F : ℝ^r → Y`. -/
noncomputable def rayOfFlat {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) (o : Y) {r : ℕ}
    (F : EuclideanSpace ℝ (Fin r) → Y) (hF : IsFlat r F) (u : SphereVec r) :
    GeodesicRay o :=
  Classical.choose (exists_asymptotic_ray_of_unit hcat o (fun s : NNReal => F ((s : ℝ) • u.1))
    (fun s t => by
      rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, u.2, mul_one, Real.norm_eq_abs]))

lemma dist_rayOfFlat_le {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) (o : Y) {r : ℕ}
    (F : EuclideanSpace ℝ (Fin r) → Y) (hF : IsFlat r F) (u : SphereVec r) (t : NNReal) :
    dist (rayOfFlat hcat o F hF u t) (F ((t : ℝ) • u.1)) ≤ dist o (F 0) := by
  have hspec : dist (rayOfFlat hcat o F hF u t) (F ((t : ℝ) • u.1)) ≤ dist o (F (((0 : NNReal) : ℝ) • u.1)) :=
    Classical.choose_spec
      (exists_asymptotic_ray_of_unit hcat o (fun s : NNReal => F ((s : ℝ) • u.1))
        (fun s t => by
          rw [hF.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, u.2, mul_one, Real.norm_eq_abs])) t
  have h0 : ((0 : NNReal) : ℝ) • u.1 = 0 := by simp
  rwa [h0] at hspec

/-- The boundary map `rayOfFlat` embeds the unit sphere `S^{r-1}` isometrically into
`(GeodesicRay o, titsAngle)`. -/
theorem titsAngle_rayOfFlat {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) (o : Y) {r : ℕ}
    (F : EuclideanSpace ℝ (Fin r) → Y) (hF : IsFlat r F) (u v : SphereVec r) :
    titsAngle (rayOfFlat hcat o F hF u) (rayOfFlat hcat o F hF v) = sphereDist u v := by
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
      have hsc := Real.sin_sq_add_cos_sq (sphereDist u v / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith
    have hsin_nn : 0 ≤ Real.sin (sphereDist u v / 2) := by
      dsimp only [sphereDist]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg (inner ℝ u.1 v.1)])
        (by linarith [Real.arccos_le_pi (inner ℝ u.1 v.1), Real.pi_pos])
    have hsq2 : (‖u.1 - v.1‖ / 2) ^ 2 = Real.sin (sphereDist u v / 2) ^ 2 := by linarith
    nlinarith [norm_nonneg (u.1 - v.1)]
  have hsup_eq : (⨆ t : Set.Ioi (0 : ℝ),
      dist (rayOfFlat hcat o F hF u ⟨t.1, t.2.le⟩) (rayOfFlat hcat o F hF v ⟨t.1, t.2.le⟩) /
        (2 * t.1)) = ‖u.1 - v.1‖ / 2 := by
    set S := ⨆ t : Set.Ioi (0 : ℝ),
      dist (rayOfFlat hcat o F hF u ⟨t.1, t.2.le⟩) (rayOfFlat hcat o F hF v ⟨t.1, t.2.le⟩) /
        (2 * t.1)
    have hratio_lim : Tendsto
        (fun n : ℕ =>
          dist (rayOfFlat hcat o F hF u (n + 1 : NNReal))
            (rayOfFlat hcat o F hF v (n + 1 : NNReal)) / (2 * ((n + 1 : ℕ) : ℝ)))
        atTop (nhds (‖u.1 - v.1‖ / 2)) := by
      have hdist_F : ∀ n : ℕ,
          dist (F (((n + 1 : ℕ) : ℝ) • u.1)) (F (((n + 1 : ℕ) : ℝ) • v.1)) =
            ((n + 1 : ℕ) : ℝ) * ‖u.1 - v.1‖ := fun n => by
        rw [hF.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hlo : ∀ n : ℕ,
          ‖u.1 - v.1‖ / 2 - dist o (F 0) / ((n + 1 : ℕ) : ℝ) ≤
            dist (rayOfFlat hcat o F hF u (n + 1 : NNReal))
              (rayOfFlat hcat o F hF v (n + 1 : NNReal)) / (2 * ((n + 1 : ℕ) : ℝ)) := by
        intro n
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have h1 := dist_rayOfFlat_le hcat o F hF u (n + 1 : NNReal)
        have h2 := dist_rayOfFlat_le hcat o F hF v (n + 1 : NNReal)
        have ht1 := dist_triangle (F (((n + 1 : ℕ) : ℝ) • u.1))
          (rayOfFlat hcat o F hF u (n + 1 : NNReal)) (F (((n + 1 : ℕ) : ℝ) • v.1))
        have ht2 := dist_triangle (rayOfFlat hcat o F hF u (n + 1 : NNReal))
          (rayOfFlat hcat o F hF v (n + 1 : NNReal)) (F (((n + 1 : ℕ) : ℝ) • v.1))
        rw [dist_comm (F _) (rayOfFlat _ _ _ _ u _)] at ht1
        have hF_eq : dist (F (((n + 1 : ℕ) : ℝ) • u.1)) (F (((n + 1 : ℕ) : ℝ) • v.1)) =
            ((n + 1 : ℕ) : ℝ) * ‖u.1 - v.1‖ := hdist_F n
        have hcast : ((n + 1 : NNReal) : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
        rw [hcast] at h1 h2
        have hineq : ((n + 1 : ℕ) : ℝ) * ‖u.1 - v.1‖ - 2 * dist o (F 0) ≤
            dist (rayOfFlat hcat o F hF u (n + 1 : NNReal))
              (rayOfFlat hcat o F hF v (n + 1 : NNReal)) := by linarith
        have := div_le_div_of_nonneg_right hineq (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ))
        have hrw : (((n + 1 : ℕ) : ℝ) * ‖u.1 - v.1‖ - 2 * dist o (F 0)) / (2 * ((n + 1 : ℕ) : ℝ)) =
            ‖u.1 - v.1‖ / 2 - dist o (F 0) / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hpos.ne']
        linarith
      have hhi : ∀ n : ℕ,
          dist (rayOfFlat hcat o F hF u (n + 1 : NNReal))
            (rayOfFlat hcat o F hF v (n + 1 : NNReal)) / (2 * ((n + 1 : ℕ) : ℝ)) ≤
            ‖u.1 - v.1‖ / 2 + dist o (F 0) / ((n + 1 : ℕ) : ℝ) := by
        intro n
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have h1 := dist_rayOfFlat_le hcat o F hF u (n + 1 : NNReal)
        have h2 := dist_rayOfFlat_le hcat o F hF v (n + 1 : NNReal)
        have ht1 := dist_triangle (rayOfFlat hcat o F hF u (n + 1 : NNReal))
          (F (((n + 1 : ℕ) : ℝ) • u.1)) (rayOfFlat hcat o F hF v (n + 1 : NNReal))
        have ht2 := dist_triangle (F (((n + 1 : ℕ) : ℝ) • u.1))
          (F (((n + 1 : ℕ) : ℝ) • v.1)) (rayOfFlat hcat o F hF v (n + 1 : NNReal))
        rw [dist_comm (F (((n + 1 : ℕ) : ℝ) • v.1)) (rayOfFlat _ _ _ _ v _)] at ht2
        have hF_eq : dist (F (((n + 1 : ℕ) : ℝ) • u.1)) (F (((n + 1 : ℕ) : ℝ) • v.1)) =
            ((n + 1 : ℕ) : ℝ) * ‖u.1 - v.1‖ := hdist_F n
        have hcast : ((n + 1 : NNReal) : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
        rw [hcast] at h1 h2
        have hineq : dist (rayOfFlat hcat o F hF u (n + 1 : NNReal))
            (rayOfFlat hcat o F hF v (n + 1 : NNReal)) ≤
            ((n + 1 : ℕ) : ℝ) * ‖u.1 - v.1‖ + 2 * dist o (F 0) := by linarith
        have := div_le_div_of_nonneg_right hineq (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ))
        have hrw : (((n + 1 : ℕ) : ℝ) * ‖u.1 - v.1‖ + 2 * dist o (F 0)) / (2 * ((n + 1 : ℕ) : ℝ)) =
            ‖u.1 - v.1‖ / 2 + dist o (F 0) / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hpos.ne']
        linarith
      have hdiv0 : Tendsto (fun n : ℕ => dist o (F 0) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      have hlo_lim : Tendsto (fun n : ℕ => ‖u.1 - v.1‖ / 2 - dist o (F 0) / ((n + 1 : ℕ) : ℝ))
          atTop (nhds (‖u.1 - v.1‖ / 2)) := by
        simpa using (tendsto_const_nhds (x := ‖u.1 - v.1‖ / 2)).sub hdiv0
      have hhi_lim : Tendsto (fun n : ℕ => ‖u.1 - v.1‖ / 2 + dist o (F 0) / ((n + 1 : ℕ) : ℝ))
          atTop (nhds (‖u.1 - v.1‖ / 2)) := by
        simpa using (tendsto_const_nhds (x := ‖u.1 - v.1‖ / 2)).add hdiv0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim hlo hhi
    apply le_antisymm
    · refine ciSup_le fun t => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt t.1
      refine ge_of_tendsto hratio_lim ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have ht_le : t.1 ≤ ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast; linarith
      have hmono := titsAngle_ratio_mono hcat (rayOfFlat hcat o F hF u) (rayOfFlat hcat o F hF v)
        (s := t) (t := ⟨((n + 1 : ℕ) : ℝ), Nat.cast_pos.mpr (Nat.succ_pos n)⟩) ht_le
      have hnn_eq : (⟨((n + 1 : ℕ) : ℝ), (Nat.cast_pos.mpr (Nat.succ_pos n)).le⟩ : NNReal) =
          (n + 1 : NNReal) := by ext; simp
      rwa [hnn_eq] at hmono
    · refine le_of_tendsto' hratio_lim fun n => ?_
      have hnn_eq : (⟨((n + 1 : ℕ) : ℝ), (Nat.cast_pos.mpr (Nat.succ_pos n)).le⟩ : NNReal) =
          (n + 1 : NNReal) := by ext; simp
      rw [← hnn_eq]
      exact le_ciSup (titsAngle_ratio_bddAbove (rayOfFlat hcat o F hF u) (rayOfFlat hcat o F hF v))
        ⟨((n + 1 : ℕ) : ℝ), Nat.cast_pos.mpr (Nat.succ_pos n)⟩
  dsimp only [titsAngle]
  rw [hsup_eq, hnorm_uv, Real.arcsin_sin]
  · ring
  · dsimp only [sphereDist]; linarith [Real.arccos_nonneg (inner ℝ u.1 v.1), Real.pi_pos]
  · dsimp only [sphereDist]; linarith [Real.arccos_le_pi (inner ℝ u.1 v.1), Real.pi_pos]

/-- Each coordinate line `s ↦ F (s • e_a)` of an `r`-flat `F` has ideal endpoints
`rayOfFlat F e_a` and `rayOfFlat F (-e_a)`. -/
lemma lineHasEndpoints_flat_coord {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) (o : Y) {r : ℕ}
    (F : EuclideanSpace ℝ (Fin r) → Y) (hF : IsFlat r F) (a : Fin r) :
    let e_a : SphereVec r := ⟨EuclideanSpace.single a 1, by simp⟩
    let neg_e_a : SphereVec r := ⟨-EuclideanSpace.single a 1, by simp⟩
    LineHasEndpoints (fun s : ℝ => F (s • EuclideanSpace.single a 1))
      (rayOfFlat hcat o F hF e_a) (rayOfFlat hcat o F hF neg_e_a) := by
  intro e_a neg_e_a
  refine ⟨⟨dist o (F 0), fun t => ?_⟩, ⟨dist o (F 0), fun t => ?_⟩⟩
  · rw [dist_comm]
    exact dist_rayOfFlat_le hcat o F hF e_a t
  · rw [dist_comm]
    have h := dist_rayOfFlat_le hcat o F hF neg_e_a t
    simpa [neg_e_a, smul_neg, neg_smul] using h

/-- **Half-`(j + 1)`-flat limit package** (Case 2 of `Theorem_3_1_Part1_Stmt`):
Given an isometric splitting `P_emb : ℝ^j × W → Y`, a ray `r₀` in `W` fixed by `H₀ ≤ G₀`, and
a centralizing stabilizing sequence `hseq : ℕ → G₀`, `t_n → ∞` pushing `r₀(t_n + ·)` locally
uniformly to a geodesic line `σ`, extracts a subsequence `ψ` and an isometrically embedded
`(j + 1)`-flat `F_new : ℝ^{j+1} → Y` such that:
1. For every unit vector `u : SphereVec (j + 1)` in the positive orthant (`∀ a, 0 ≤ u.1 a`),
   `boundaryAct (hseq (ψ n)) ξ_u → rayOfFlat F_new u` in the cone topology on `GeodesicRay o`
   (where `ξ_u` is asymptotic to `s ↦ P_emb (s • Fin.init u) (r₀ (s * u_last))`);
2. `H₀` fixes all `2(j + 1)` coordinate endpoints of `F_new`. -/
theorem half_flat_limit_package {G₀ Y : Type*} [Group G₀] [MetricSpace Y] [ProperSpace Y]
    (hcat : IsCAT0 Y) [MulAction G₀ Y] (hiso : ∀ g : G₀, Isometry (fun y : Y => g • y))
    (o : Y) (H₀ : Subgroup G₀) {j : ℕ}
    (W : Set Y) (w₀ : W) (P_emb : EuclideanSpace ℝ (Fin j) → W → Y)
    (hP_zero : ∀ w : W, P_emb 0 w = w.1)
    (hP_dist : ∀ u v : EuclideanSpace ℝ (Fin j), ∀ x y : W,
      dist (P_emb u x) (P_emb v y) ^ 2 = dist u v ^ 2 + dist x.1 y.1 ^ 2)
    (η η' : Fin j → GeodesicRay o)
    (hη_end : ∀ a : Fin j, LineHasEndpoints
      (fun s : ℝ => P_emb (s • EuclideanSpace.single a 1) w₀) (η a) (η' a))
    (hη_fix : ∀ (a : Fin j) (h : H₀), BoundaryFixes h.1 (η a) ∧ BoundaryFixes h.1 (η' a))
    (r₀ : GeodesicRay w₀)
    (hr₀_fix : ∀ h : H₀, ∃ C : ℝ, ∀ s : NNReal, dist (r₀ s).1 (h.1 • (r₀ s).1) ≤ C)
    (hseq : ℕ → G₀) (t : ℕ → ℝ) (σ : ℝ → Y)
    (ht_nn : ∀ n : ℕ, 0 ≤ t n) (ht_top : Tendsto t atTop atTop)
    (hcent : ∀ (n : ℕ) (h : H₀), hseq n * h.1 * (hseq n)⁻¹ = h.1)
    (hσ_unif : ∀ (R ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Set.Icc (-R) R,
      0 ≤ t n + s ∧ ∀ (hnn : 0 ≤ t n + s), dist (hseq n • (r₀ ⟨t n + s, hnn⟩).1) (σ s) < ε) :
    ∃ (ψ : ℕ → ℕ) (F_new : EuclideanSpace ℝ (Fin (j + 1)) → Y) (hF_new : IsFlat (j + 1) F_new),
      StrictMono ψ ∧
      (∀ (u : SphereVec (j + 1)), (∀ a : Fin (j + 1), 0 ≤ u.1 a) →
        let u_init : EuclideanSpace ℝ (Fin j) :=
          (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => u.1 a.castSucc)
        let u_last : ℝ := u.1 (Fin.last j)
        ∀ ξ_u : GeodesicRay o,
          (∃ C : ℝ, ∀ s : NNReal,
            dist (P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last)))) (ξ_u s) ≤ C) →
          Tendsto (fun n => boundaryAct hcat hiso o (hseq (ψ n)) ξ_u) atTop
            (nhds (rayOfFlat hcat o F_new hF_new u))) ∧
      (∀ (a : Fin (j + 1)) (h : H₀),
        BoundaryFixes h.1 (rayOfFlat hcat o F_new hF_new ⟨EuclideanSpace.single a 1, by simp⟩) ∧
        BoundaryFixes h.1 (rayOfFlat hcat o F_new hF_new ⟨-EuclideanSpace.single a 1, by simp⟩)) := by
  classical
  let initVec : EuclideanSpace ℝ (Fin (j + 1)) → EuclideanSpace ℝ (Fin j) :=
    fun x => (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => x a.castSucc)
  have hdist_split : ∀ x y : EuclideanSpace ℝ (Fin (j + 1)),
      dist x y ^ 2 = dist (initVec x) (initVec y) ^ 2 + (x (Fin.last j) - y (Fin.last j)) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_castSucc]
    simp [initVec, Real.dist_eq]
  -- Define `1`-Lipschitz half-`(j+1)`-flats `Φ_n : ℝ^{j+1} → Y`
  let Φ : ℕ → EuclideanSpace ℝ (Fin (j + 1)) → Y := fun n x =>
    hseq n • P_emb (initVec x) (r₀ (Real.toNNReal (t n + x (Fin.last j))))
  have hΦ_lip : ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin (j + 1))), dist (Φ n x) (Φ n y) ≤ dist x y := by
    intro n x y
    have hsq : dist (Φ n x) (Φ n y) ^ 2 ≤ dist x y ^ 2 := by
      dsimp [Φ]
      rw [(hiso (hseq n)).dist_eq, hP_dist, hdist_split x y]
      have hr_dist : dist (r₀ (Real.toNNReal (t n + x (Fin.last j)))).1
          (r₀ (Real.toNNReal (t n + y (Fin.last j)))).1 ≤
          |x (Fin.last j) - y (Fin.last j)| := by
        change dist (r₀ (Real.toNNReal (t n + x (Fin.last j))))
          (r₀ (Real.toNNReal (t n + y (Fin.last j)))) ≤ _
        rw [r₀.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal']
        have h1 : |max (t n + x (Fin.last j)) 0 - max (t n + y (Fin.last j)) 0| ≤
            |(t n + x (Fin.last j)) - (t n + y (Fin.last j))| := by
          rw [abs_le]
          rcases le_total 0 (t n + x (Fin.last j)) with hx | hx <;>
            rcases le_total 0 (t n + y (Fin.last j)) with hy | hy
          · rw [max_eq_left hx, max_eq_left hy]; exact ⟨neg_abs_le _, le_abs_self _⟩
          · rw [max_eq_left hx, max_eq_right hy]
            have : 0 ≤ (t n + x (Fin.last j)) - (t n + y (Fin.last j)) := by linarith
            rw [abs_of_nonneg this]; constructor <;> linarith
          · rw [max_eq_right hx, max_eq_left hy]
            have : (t n + x (Fin.last j)) - (t n + y (Fin.last j)) ≤ 0 := by linarith
            rw [abs_of_nonpos this]; constructor <;> linarith
          · rw [max_eq_right hx, max_eq_right hy, sub_self]
            exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
        have hsub : (t n + x (Fin.last j)) - (t n + y (Fin.last j)) = x (Fin.last j) - y (Fin.last j) := by ring
        rwa [hsub] at h1
      have hsq_r : dist (r₀ (Real.toNNReal (t n + x (Fin.last j)))).1
          (r₀ (Real.toNNReal (t n + y (Fin.last j)))).1 ^ 2 ≤
          (x (Fin.last j) - y (Fin.last j)) ^ 2 := by
        have hnn : 0 ≤ dist (r₀ (Real.toNNReal (t n + x (Fin.last j)))).1
            (r₀ (Real.toNNReal (t n + y (Fin.last j)))).1 := dist_nonneg
        have hsq1 : dist (r₀ (Real.toNNReal (t n + x (Fin.last j)))).1
            (r₀ (Real.toNNReal (t n + y (Fin.last j)))).1 ^ 2 ≤
            |x (Fin.last j) - y (Fin.last j)| ^ 2 := by nlinarith
        rwa [sq_abs] at hsq1
      linarith
    nlinarith [dist_nonneg (x := Φ n x) (y := Φ n y), dist_nonneg (x := x) (y := y)]
  -- Boundedness of `Φ n 0` around `σ 0`
  have hΦ_bdd : ∃ D : ℝ, ∀ n : ℕ, dist (Φ n 0) (σ 0) ≤ D := by
    obtain ⟨N, hN⟩ := hσ_unif 1 1 zero_lt_one
    let M_fin : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n => dist (Φ n 0) (σ 0))
    refine ⟨max 1 M_fin, fun n => ?_⟩
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_sup' (fun k => dist (Φ k 0) (σ 0)) (Finset.mem_range.mpr hn))
        (le_max_right 1 M_fin)
    · have hnN : N ≤ n := by omega
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨hnn, hd⟩ := hN n hnN 0 h0_mem
      have hΦ0 : Φ n 0 = hseq n • (r₀ ⟨t n + 0, hnn⟩).1 := by
        dsimp [Φ]
        have hinit0 : initVec 0 = 0 := by ext a; simp [initVec]
        rw [hinit0, hP_zero]
        have hnn_eq : Real.toNNReal (t n + (0 : EuclideanSpace ℝ (Fin (j + 1))) (Fin.last j)) =
            (⟨t n + 0, hnn⟩ : NNReal) := by
          ext
          change Real.toNNReal (t n + 0) = t n + 0
          rw [add_zero, Real.coe_toNNReal _ (ht_nn n)]
        exact congr_arg (fun a : NNReal => hseq n • (r₀ a).1) hnn_eq
      rw [hΦ0]
      exact le_trans (hd hnn).le (le_max_left 1 M_fin)
  obtain ⟨D, hD⟩ := hΦ_bdd
  obtain ⟨ψ, F_new, hψ_mono, hF_lim, _hF_unif⟩ :=
    extract_1lip_flat_limit (σ 0) Φ hΦ_lip D hD
  -- `F_new` is an isometry (`IsFlat (j + 1) F_new`)
  have hF_new : IsFlat (j + 1) F_new := by
    refine Isometry.of_dist_eq fun x y => ?_
    have hdist_lim : Tendsto (fun n => dist (Φ (ψ n) x) (Φ (ψ n) y)) atTop (nhds (dist (F_new x) (F_new y))) :=
      (hF_lim x).dist (hF_lim y)
    have ht_ψ : Tendsto (fun n => t (ψ n)) atTop atTop := ht_top.comp hψ_mono.tendsto_atTop
    have hev : (fun n => dist (Φ (ψ n) x) (Φ (ψ n) y)) =ᶠ[atTop] fun _ => dist x y := by
      filter_upwards [ht_ψ.eventually_ge_atTop (max (-x (Fin.last j)) (-y (Fin.last j)))] with n hn
      have hx_nn : 0 ≤ t (ψ n) + x (Fin.last j) := by linarith [le_max_left (-x (Fin.last j)) (-y (Fin.last j))]
      have hy_nn : 0 ≤ t (ψ n) + y (Fin.last j) := by linarith [le_max_right (-x (Fin.last j)) (-y (Fin.last j))]
      have hsq : dist (Φ (ψ n) x) (Φ (ψ n) y) ^ 2 = dist x y ^ 2 := by
        dsimp [Φ]
        rw [(hiso (hseq (ψ n))).dist_eq, hP_dist, hdist_split x y]
        have hr_eq : dist (r₀ (Real.toNNReal (t (ψ n) + x (Fin.last j)))).1
            (r₀ (Real.toNNReal (t (ψ n) + y (Fin.last j)))).1 =
            |x (Fin.last j) - y (Fin.last j)| := by
          change dist (r₀ (Real.toNNReal (t (ψ n) + x (Fin.last j))))
            (r₀ (Real.toNNReal (t (ψ n) + y (Fin.last j)))) = _
          rw [r₀.dist_eq, Real.coe_toNNReal _ hx_nn, Real.coe_toNNReal _ hy_nn]
          ring_nf
        rw [hr_eq, sq_abs]
      nlinarith [dist_nonneg (x := Φ (ψ n) x) (y := Φ (ψ n) y), dist_nonneg (x := x) (y := y)]
    exact tendsto_nhds_unique (hdist_lim.congr' hev) tendsto_const_nhds
  -- Helper: positive-orthant ray convergence
  have hpos_conv : ∀ (u : SphereVec (j + 1)), (∀ a : Fin (j + 1), 0 ≤ u.1 a) →
      let u_init : EuclideanSpace ℝ (Fin j) :=
        (WithLp.equiv 2 (Fin j → ℝ)).symm (fun a => u.1 a.castSucc)
      let u_last : ℝ := u.1 (Fin.last j)
      ∀ ξ_u : GeodesicRay o,
        (∃ C : ℝ, ∀ s : NNReal,
          dist (P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last)))) (ξ_u s) ≤ C) →
        Tendsto (fun n => boundaryAct hcat hiso o (hseq (ψ n)) ξ_u) atTop
          (nhds (rayOfFlat hcat o F_new hF_new u)) := by
    intro u hu_nn u_init u_last ξ_u ⟨C_u, hCu⟩
    have hu_last_nn : 0 ≤ u_last := hu_nn (Fin.last j)
    let r_seq : ℕ → NNReal → Y := fun n s => Φ (ψ n) ((s : ℝ) • u.1)
    let r_lim : NNReal → Y := fun s => F_new ((s : ℝ) • u.1)
    have hr_seq_isom : ∀ n s₁ s₂, dist (r_seq n s₁) (r_seq n s₂) = |(s₁ : ℝ) - (s₂ : ℝ)| := by
      intro n s₁ s₂
      have hs1 : 0 ≤ t (ψ n) + (s₁ : ℝ) * u_last :=
        add_nonneg (ht_nn (ψ n)) (mul_nonneg (NNReal.coe_nonneg s₁) hu_last_nn)
      have hs2 : 0 ≤ t (ψ n) + (s₂ : ℝ) * u_last :=
        add_nonneg (ht_nn (ψ n)) (mul_nonneg (NNReal.coe_nonneg s₂) hu_last_nn)
      have hsq : dist (r_seq n s₁) (r_seq n s₂) ^ 2 = dist ((s₁ : ℝ) • u.1) ((s₂ : ℝ) • u.1) ^ 2 := by
        dsimp [r_seq, Φ]
        rw [(hiso (hseq (ψ n))).dist_eq, hP_dist, hdist_split]
        have hr_eq : dist (r₀ (Real.toNNReal (t (ψ n) + (s₁ : ℝ) * u_last))).1
            (r₀ (Real.toNNReal (t (ψ n) + (s₂ : ℝ) * u_last))).1 =
            |(s₁ : ℝ) * u_last - (s₂ : ℝ) * u_last| := by
          change dist (r₀ (Real.toNNReal (t (ψ n) + (s₁ : ℝ) * u_last)))
            (r₀ (Real.toNNReal (t (ψ n) + (s₂ : ℝ) * u_last))) = _
          rw [r₀.dist_eq, Real.coe_toNNReal _ hs1, Real.coe_toNNReal _ hs2]
          ring_nf
        change dist (initVec ((s₁ : ℝ) • u.1)) (initVec ((s₂ : ℝ) • u.1)) ^ 2 +
            dist (r₀ (Real.toNNReal (t (ψ n) + (s₁ : ℝ) * u_last))).1
              (r₀ (Real.toNNReal (t (ψ n) + (s₂ : ℝ) * u_last))).1 ^ 2 =
            dist (initVec ((s₁ : ℝ) • u.1)) (initVec ((s₂ : ℝ) • u.1)) ^ 2 +
              ((s₁ : ℝ) * u_last - (s₂ : ℝ) * u_last) ^ 2
        rw [hr_eq, sq_abs]
      have hdist_u : dist ((s₁ : ℝ) • u.1) ((s₂ : ℝ) • u.1) = |(s₁ : ℝ) - (s₂ : ℝ)| := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, u.2, mul_one, Real.norm_eq_abs]
      rw [hdist_u] at hsq
      nlinarith [dist_nonneg (x := r_seq n s₁) (y := r_seq n s₂), abs_nonneg ((s₁ : ℝ) - (s₂ : ℝ))]
    have hr_lim_isom : ∀ s₁ s₂, dist (r_lim s₁) (r_lim s₂) = |(s₁ : ℝ) - (s₂ : ℝ)| := fun s₁ s₂ => by
      dsimp [r_lim]
      rw [hF_new.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, u.2, mul_one, Real.norm_eq_abs]
    have hasym_seq : ∀ n, ∃ C : ℝ, ∀ s : NNReal,
        dist (r_seq n s) (boundaryAct hcat hiso o (hseq (ψ n)) ξ_u s) ≤ C := by
      intro n
      refine ⟨t (ψ n) + C_u + dist o (hseq (ψ n) • o), fun s => ?_⟩
      have hinit_eq : initVec ((s : ℝ) • u.1) = (s : ℝ) • u_init := by
        ext a; simp [initVec, u_init]
      have hd1 : dist (r_seq n s)
          (hseq (ψ n) • P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last)))) =
          t (ψ n) := by
        dsimp [r_seq, Φ]
        rw [hinit_eq]
        change dist (hseq (ψ n) • P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal (t (ψ n) + (s : ℝ) * u_last))))
          (hseq (ψ n) • P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last)))) = t (ψ n)
        rw [(hiso (hseq (ψ n))).dist_eq]
        have hsq : dist (P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal (t (ψ n) + (s : ℝ) * u_last))))
            (P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last)))) ^ 2 = t (ψ n) ^ 2 := by
          rw [hP_dist, dist_self, zero_pow two_ne_zero, zero_add]
          have hr_d : dist (r₀ (Real.toNNReal (t (ψ n) + (s : ℝ) * u_last))).1
              (r₀ (Real.toNNReal ((s : ℝ) * u_last))).1 = t (ψ n) := by
            change dist (r₀ (Real.toNNReal (t (ψ n) + (s : ℝ) * u_last)))
              (r₀ (Real.toNNReal ((s : ℝ) * u_last))) = _
            have hsu : 0 ≤ (s : ℝ) * u_last := mul_nonneg (NNReal.coe_nonneg s) hu_last_nn
            rw [r₀.dist_eq, Real.coe_toNNReal _ (add_nonneg (ht_nn (ψ n)) hsu),
                Real.coe_toNNReal _ hsu]
            simp [abs_of_nonneg (ht_nn (ψ n))]
          rw [hr_d]
        nlinarith [dist_nonneg (x := P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal (t (ψ n) + (s : ℝ) * u_last))))
                     (y := P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last)))),
                   ht_nn (ψ n)]
      have hd2 : dist (hseq (ψ n) • P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last))))
          (hseq (ψ n) • ξ_u s) ≤ C_u := by
        rw [(hiso (hseq (ψ n))).dist_eq]
        exact hCu s
      have hd3 : dist (hseq (ψ n) • ξ_u s) (boundaryAct hcat hiso o (hseq (ψ n)) ξ_u s) ≤
          dist o (hseq (ψ n) • o) := by
        rw [dist_comm]
        exact dist_boundaryAct_le hcat hiso o (hseq (ψ n)) ξ_u s
      have ht1 := dist_triangle (r_seq n s)
        (hseq (ψ n) • P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last))))
        (boundaryAct hcat hiso o (hseq (ψ n)) ξ_u s)
      have ht2 := dist_triangle
        (hseq (ψ n) • P_emb ((s : ℝ) • u_init) (r₀ (Real.toNNReal ((s : ℝ) * u_last))))
        (hseq (ψ n) • ξ_u s)
        (boundaryAct hcat hiso o (hseq (ψ n)) ξ_u s)
      linarith
    have hasym_lim : ∃ C : ℝ, ∀ s : NNReal,
        dist (r_lim s) (rayOfFlat hcat o F_new hF_new u s) ≤ C :=
      ⟨dist o (F_new 0), fun s => by rw [dist_comm]; exact dist_rayOfFlat_le hcat o F_new hF_new u s⟩
    exact tendsto_asymptotic_ray_of_pointwise hcat r_seq r_lim
      (fun n => boundaryAct hcat hiso o (hseq (ψ n)) ξ_u) (rayOfFlat hcat o F_new hF_new u)
      hr_seq_isom hr_lim_isom hasym_seq hasym_lim (fun s => hF_lim ((s : ℝ) • u.1))
  -- Prove `H₀` fixes all `2(j+1)` coordinate endpoints of `F_new`
  have hfix_coords : ∀ (a : Fin (j + 1)) (h : H₀),
      BoundaryFixes h.1 (rayOfFlat hcat o F_new hF_new ⟨EuclideanSpace.single a 1, by simp⟩) ∧
      BoundaryFixes h.1 (rayOfFlat hcat o F_new hF_new ⟨-EuclideanSpace.single a 1, by simp⟩) := by
    intro a h
    -- Helper: if `boundaryAct (hseq (ψ n)) ξ → ξ'` and `H₀` fixes `ξ`, then `H₀` fixes `ξ'`!
    have hfix_of_tendsto : ∀ (ξ ξ' : GeodesicRay o),
        BoundaryFixes h.1 ξ →
        Tendsto (fun n => boundaryAct hcat hiso o (hseq (ψ n)) ξ) atTop (nhds ξ') →
        BoundaryFixes h.1 ξ' := by
      intro ξ ξ' hfix_ξ htend
      have hact_ξ : boundaryAct hcat hiso o h.1 ξ = ξ := by
        apply ray_eq_of_bdd_dist hcat
        obtain ⟨C, hC⟩ := hfix_ξ
        refine ⟨C + dist o (h.1 • o), fun s => ?_⟩
        have h1 := dist_boundaryAct_le hcat hiso o h.1 ξ s
        have h2 := hC s
        rw [dist_comm (ξ s) (h.1 • ξ s)] at h2
        linarith [dist_triangle (boundaryAct hcat hiso o h.1 ξ s) (h.1 • ξ s) (ξ s)]
      have hfix_n : ∀ n : ℕ,
          boundaryAct hcat hiso o h.1 (boundaryAct hcat hiso o (hseq (ψ n)) ξ) =
            boundaryAct hcat hiso o (hseq (ψ n)) ξ := by
        intro n
        rw [← boundaryAct_mul hcat hiso o]
        have hcomm : h.1 * hseq (ψ n) = hseq (ψ n) * h.1 := by
          have hc := hcent (ψ n) h
          calc h.1 * hseq (ψ n) = (hseq (ψ n) * h.1 * (hseq (ψ n))⁻¹) * hseq (ψ n) := by rw [hc]
            _ = hseq (ψ n) * h.1 := by group
        rw [hcomm, boundaryAct_mul hcat hiso o, hact_ξ]
      have htend2 : Tendsto
          (fun n => boundaryAct hcat hiso o h.1 (boundaryAct hcat hiso o (hseq (ψ n)) ξ))
          atTop (nhds (boundaryAct hcat hiso o h.1 ξ')) :=
        ((continuous_boundaryAct hcat hiso o h.1).tendsto ξ').comp htend
      have heq_ξ' : boundaryAct hcat hiso o h.1 ξ' = ξ' := by
        have := ray_t2Space o
        exact tendsto_nhds_unique htend2 (by simpa [hfix_n] using htend)
      refine ⟨dist o (h.1 • o), fun s => ?_⟩
      have hle := dist_boundaryAct_le hcat hiso o h.1 ξ' s
      rwa [heq_ξ'] at hle
    refine Fin.lastCases ?_ ?_ a
    · -- Last coordinate `a = Fin.last j`: `F_new (s • e_last) = σ s`
      have hF_last : ∀ s : ℝ, F_new (s • EuclideanSpace.single (Fin.last j) 1) = σ s := by
        intro s
        have ht1 := hF_lim (s • EuclideanSpace.single (Fin.last j) 1)
        have ht2 : Tendsto (fun n => Φ (ψ n) (s • EuclideanSpace.single (Fin.last j) 1))
            atTop (nhds (σ s)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := hσ_unif |s| ε hε
          refine ⟨N, fun n hn => ?_⟩
          have hψn : N ≤ ψ n := le_trans hn (hψ_mono.id_le n)
          obtain ⟨hnn, hd⟩ := hN (ψ n) hψn s ⟨neg_abs_le s, le_abs_self s⟩
          have hΦ_eq : Φ (ψ n) (s • EuclideanSpace.single (Fin.last j) 1) =
              hseq (ψ n) • (r₀ ⟨t (ψ n) + s, hnn⟩).1 := by
            dsimp [Φ]
            have hinit0 : initVec (s • EuclideanSpace.single (Fin.last j) 1) = 0 := by
              ext b
              simp [initVec, EuclideanSpace.single, Fin.castSucc_ne_last]
            have hlast_s : (s • EuclideanSpace.single (Fin.last j) (1 : ℝ)) (Fin.last j) = s := by
              simp [EuclideanSpace.single]
            rw [hinit0, hP_zero]
            have hnn_eq : Real.toNNReal (t (ψ n) + (s • EuclideanSpace.single (Fin.last j) (1 : ℝ)) (Fin.last j)) =
                (⟨t (ψ n) + s, hnn⟩ : NNReal) := by
              rw [hlast_s]; ext; exact Real.coe_toNNReal _ hnn
            exact congr_arg (fun a : NNReal => hseq (ψ n) • (r₀ a).1) hnn_eq
          rw [hΦ_eq]
          exact hd hnn
        exact tendsto_nhds_unique ht1 ht2
      obtain ⟨C_h, hCh⟩ := hr₀_fix h
      have hσ_fix : ∀ s : ℝ, dist (σ s) (h.1 • σ s) ≤ C_h := by
        intro s
        have h1 : Tendsto (fun n => dist (Φ (ψ n) (s • EuclideanSpace.single (Fin.last j) 1))
            (h.1 • Φ (ψ n) (s • EuclideanSpace.single (Fin.last j) 1)))
            atTop (nhds (dist (σ s) (h.1 • σ s))) := by
          rw [← hF_last s]
          exact (hF_lim _).dist (((hiso h.1).continuous.tendsto _).comp (hF_lim _))
        have ht_ψ : Tendsto (fun n => t (ψ n)) atTop atTop := ht_top.comp hψ_mono.tendsto_atTop
        refine le_of_tendsto h1 ?_
        filter_upwards [ht_ψ.eventually_ge_atTop (-s)] with n hn
        have hnn : 0 ≤ t (ψ n) + s := by linarith
        have hΦ_eq : Φ (ψ n) (s • EuclideanSpace.single (Fin.last j) 1) =
            hseq (ψ n) • (r₀ ⟨t (ψ n) + s, hnn⟩).1 := by
          dsimp [Φ]
          have hinit0 : initVec (s • EuclideanSpace.single (Fin.last j) 1) = 0 := by
            ext b
            simp [initVec, EuclideanSpace.single, Fin.castSucc_ne_last]
          have hlast_s : (s • EuclideanSpace.single (Fin.last j) (1 : ℝ)) (Fin.last j) = s := by
            simp [EuclideanSpace.single]
          rw [hinit0, hP_zero]
          have hnn_eq : Real.toNNReal (t (ψ n) + (s • EuclideanSpace.single (Fin.last j) (1 : ℝ)) (Fin.last j)) =
              (⟨t (ψ n) + s, hnn⟩ : NNReal) := by
            rw [hlast_s]; ext; exact Real.coe_toNNReal _ hnn
          exact congr_arg (fun a : NNReal => hseq (ψ n) • (r₀ a).1) hnn_eq
        rw [hΦ_eq, ← mul_smul]
        have hcomm : h.1 * hseq (ψ n) = hseq (ψ n) * h.1 := by
          have hc := hcent (ψ n) h
          calc h.1 * hseq (ψ n) = (hseq (ψ n) * h.1 * (hseq (ψ n))⁻¹) * hseq (ψ n) := by rw [hc]
            _ = hseq (ψ n) * h.1 := by group
        rw [hcomm, mul_smul, (hiso (hseq (ψ n))).dist_eq]
        exact hCh ⟨t (ψ n) + s, hnn⟩
      constructor
      · refine ⟨2 * dist o (F_new 0) + C_h, fun s => ?_⟩
        set eL : SphereVec (j + 1) := ⟨EuclideanSpace.single (Fin.last j) 1, by simp⟩
        have h1 := dist_rayOfFlat_le hcat o F_new hF_new eL s
        have h2 : dist (h.1 • F_new ((s : ℝ) • eL.1)) (h.1 • rayOfFlat hcat o F_new hF_new eL s) ≤
            dist o (F_new 0) := by
          rw [(hiso h.1).dist_eq, dist_comm]; exact h1
        have h3 : dist (F_new ((s : ℝ) • eL.1)) (h.1 • F_new ((s : ℝ) • eL.1)) ≤ C_h := by
          dsimp [eL]; rw [hF_last (s : ℝ)]; exact hσ_fix (s : ℝ)
        have ht1 := dist_triangle (rayOfFlat hcat o F_new hF_new eL s)
          (F_new ((s : ℝ) • eL.1)) (h.1 • rayOfFlat hcat o F_new hF_new eL s)
        have ht2 := dist_triangle (F_new ((s : ℝ) • eL.1))
          (h.1 • F_new ((s : ℝ) • eL.1)) (h.1 • rayOfFlat hcat o F_new hF_new eL s)
        linarith
      · refine ⟨2 * dist o (F_new 0) + C_h, fun s => ?_⟩
        set neL : SphereVec (j + 1) := ⟨-EuclideanSpace.single (Fin.last j) 1, by simp⟩
        have h1 := dist_rayOfFlat_le hcat o F_new hF_new neL s
        have h2 : dist (h.1 • F_new ((s : ℝ) • neL.1)) (h.1 • rayOfFlat hcat o F_new hF_new neL s) ≤
            dist o (F_new 0) := by
          rw [(hiso h.1).dist_eq, dist_comm]; exact h1
        have h3 : dist (F_new ((s : ℝ) • neL.1)) (h.1 • F_new ((s : ℝ) • neL.1)) ≤ C_h := by
          have heq_neg : (s : ℝ) • neL.1 = (-(s : ℝ)) • EuclideanSpace.single (Fin.last j) 1 := by
            dsimp [neL]; rw [smul_neg, neg_smul]
          rw [heq_neg, hF_last (-(s : ℝ))]
          exact hσ_fix (-(s : ℝ))
        have ht1 := dist_triangle (rayOfFlat hcat o F_new hF_new neL s)
          (F_new ((s : ℝ) • neL.1)) (h.1 • rayOfFlat hcat o F_new hF_new neL s)
        have ht2 := dist_triangle (F_new ((s : ℝ) • neL.1))
          (h.1 • F_new ((s : ℝ) • neL.1)) (h.1 • rayOfFlat hcat o F_new hF_new neL s)
        linarith
    · -- First `j` coordinates `a = b.castSucc` (`b : Fin j`)
      intro b
      constructor
      · -- Positive direction `+e_b`
        let u : SphereVec (j + 1) := ⟨EuclideanSpace.single b.castSucc 1, by simp⟩
        have hu_nn : ∀ c : Fin (j + 1), 0 ≤ u.1 c := fun c => by
          change 0 ≤ (EuclideanSpace.single b.castSucc (1 : ℝ)) c
          simp [EuclideanSpace.single]; split_ifs <;> norm_num
        have hconv := hpos_conv u hu_nn (η b) (by
          obtain ⟨C, hC⟩ := (hη_end b).1
          refine ⟨C, fun s => ?_⟩
          have hinit_eq : (WithLp.equiv 2 (Fin j → ℝ)).symm (fun c => u.1 c.castSucc) =
              EuclideanSpace.single b 1 := by
            ext c
            simp [u, EuclideanSpace.single]
          have hlast_eq : u.1 (Fin.last j) = 0 := by
            simp [u, EuclideanSpace.single, Fin.castSucc_ne_last]
          rw [hinit_eq, hlast_eq, mul_zero, Real.toNNReal_zero, r₀.map_zero']
          exact hC s)
        exact hfix_of_tendsto (η b) _ (hη_fix b h).1 hconv
      · -- Negative direction `-e_b`
        let u : SphereVec (j + 1) := ⟨-EuclideanSpace.single b.castSucc 1, by simp⟩
        let r_seq : ℕ → NNReal → Y := fun n s => Φ (ψ n) ((s : ℝ) • u.1)
        let r_lim : NNReal → Y := fun s => F_new ((s : ℝ) • u.1)
        have hu_last0 : u.1 (Fin.last j) = 0 := by
          change -(EuclideanSpace.single b.castSucc (1 : ℝ) (Fin.last j)) = 0
          simp [EuclideanSpace.single, Fin.castSucc_ne_last]
        have hinit_neg : ∀ s : NNReal, initVec ((s : ℝ) • u.1) = (-(s : ℝ)) • EuclideanSpace.single b 1 := fun s => by
          ext c
          change (s : ℝ) * (-(EuclideanSpace.single b.castSucc (1 : ℝ) c.castSucc)) =
            (-(s : ℝ)) * EuclideanSpace.single b (1 : ℝ) c
          simp [EuclideanSpace.single]
          split_ifs <;> simp
        have hr_seq_isom : ∀ n s₁ s₂, dist (r_seq n s₁) (r_seq n s₂) = |(s₁ : ℝ) - (s₂ : ℝ)| := by
          intro n s₁ s₂
          dsimp [r_seq, Φ]
          rw [(hiso (hseq (ψ n))).dist_eq, hinit_neg s₁, hinit_neg s₂]
          change dist (P_emb ((-(s₁ : ℝ)) • EuclideanSpace.single b 1)
                (r₀ (Real.toNNReal (t (ψ n) + (s₁ : ℝ) * u.1 (Fin.last j)))))
              (P_emb ((-(s₂ : ℝ)) • EuclideanSpace.single b 1)
                (r₀ (Real.toNNReal (t (ψ n) + (s₂ : ℝ) * u.1 (Fin.last j))))) =
            |(s₁ : ℝ) - (s₂ : ℝ)|
          rw [hu_last0, mul_zero, mul_zero]
          have hsq : dist (P_emb ((-(s₁ : ℝ)) • EuclideanSpace.single b 1) (r₀ (Real.toNNReal (t (ψ n) + 0))))
              (P_emb ((-(s₂ : ℝ)) • EuclideanSpace.single b 1) (r₀ (Real.toNNReal (t (ψ n) + 0)))) ^ 2 =
              |(s₁ : ℝ) - (s₂ : ℝ)| ^ 2 := by
            have hns : ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := by simp
            rw [hP_dist, dist_self, zero_pow two_ne_zero, add_zero, dist_eq_norm, ← sub_smul,
                norm_smul, hns, mul_one, Real.norm_eq_abs]
            have : (-(s₁ : ℝ)) - (-(s₂ : ℝ)) = -((s₁ : ℝ) - (s₂ : ℝ)) := by ring
            rw [this, abs_neg]
          nlinarith [dist_nonneg (x := P_emb ((-(s₁ : ℝ)) • EuclideanSpace.single b 1) (r₀ (Real.toNNReal (t (ψ n) + 0))))
                       (y := P_emb ((-(s₂ : ℝ)) • EuclideanSpace.single b 1) (r₀ (Real.toNNReal (t (ψ n) + 0)))),
                     abs_nonneg ((s₁ : ℝ) - (s₂ : ℝ))]
        have hr_lim_isom : ∀ s₁ s₂, dist (r_lim s₁) (r_lim s₂) = |(s₁ : ℝ) - (s₂ : ℝ)| := fun s₁ s₂ => by
          dsimp [r_lim]
          rw [hF_new.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, u.2, mul_one, Real.norm_eq_abs]
        have hasym_seq : ∀ n, ∃ C : ℝ, ∀ s : NNReal,
            dist (r_seq n s) (boundaryAct hcat hiso o (hseq (ψ n)) (η' b) s) ≤ C := by
          intro n
          obtain ⟨C', hC'⟩ := (hη_end b).2
          refine ⟨t (ψ n) + C' + dist o (hseq (ψ n) • o), fun s => ?_⟩
          have hd1 : dist (r_seq n s)
              (hseq (ψ n) • P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) w₀) = t (ψ n) := by
            dsimp [r_seq, Φ]
            rw [hinit_neg s]
            change dist (hseq (ψ n) • P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1)
                (r₀ (Real.toNNReal (t (ψ n) + (s : ℝ) * u.1 (Fin.last j)))))
              (hseq (ψ n) • P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) w₀) = t (ψ n)
            rw [hu_last0, mul_zero, add_zero, (hiso (hseq (ψ n))).dist_eq]
            have hsq : dist (P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) (r₀ (Real.toNNReal (t (ψ n)))))
                (P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) w₀) ^ 2 = t (ψ n) ^ 2 := by
              rw [hP_dist, dist_self, zero_pow two_ne_zero, zero_add]
              have hr_d : dist (r₀ (Real.toNNReal (t (ψ n)))).1 w₀.1 = t (ψ n) := by
                change dist (r₀ (Real.toNNReal (t (ψ n)))) w₀ = t (ψ n)
                rw [dist_comm, ray_dist_zero, Real.coe_toNNReal _ (ht_nn (ψ n))]
              rw [hr_d]
            nlinarith [dist_nonneg (x := P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) (r₀ (Real.toNNReal (t (ψ n)))))
                         (y := P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) w₀),
                       ht_nn (ψ n)]
          have hd2 : dist (hseq (ψ n) • P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) w₀)
              (hseq (ψ n) • η' b s) ≤ C' := by
            rw [(hiso (hseq (ψ n))).dist_eq]; exact hC' s
          have hd3 : dist (hseq (ψ n) • η' b s) (boundaryAct hcat hiso o (hseq (ψ n)) (η' b) s) ≤
              dist o (hseq (ψ n) • o) := by
            rw [dist_comm]; exact dist_boundaryAct_le hcat hiso o (hseq (ψ n)) (η' b) s
          have ht1 := dist_triangle (r_seq n s)
            (hseq (ψ n) • P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) w₀)
            (boundaryAct hcat hiso o (hseq (ψ n)) (η' b) s)
          have ht2 := dist_triangle
            (hseq (ψ n) • P_emb ((-(s : ℝ)) • EuclideanSpace.single b 1) w₀)
            (hseq (ψ n) • η' b s)
            (boundaryAct hcat hiso o (hseq (ψ n)) (η' b) s)
          linarith
        have hconv := tendsto_asymptotic_ray_of_pointwise hcat r_seq r_lim
          (fun n => boundaryAct hcat hiso o (hseq (ψ n)) (η' b)) (rayOfFlat hcat o F_new hF_new u)
          hr_seq_isom hr_lim_isom hasym_seq
          ⟨dist o (F_new 0), fun s => by rw [dist_comm]; exact dist_rayOfFlat_le hcat o F_new hF_new u s⟩
          (fun s => hF_lim ((s : ℝ) • u.1))
        exact hfix_of_tendsto (η' b) _ (hη_fix b h).2 hconv
  exact ⟨ψ, F_new, hF_new, hψ_mono, hpos_conv, hfix_coords⟩

end SubgroupsCAT0Tits
