-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace
@[expose] public section
namespace SubgroupsCAT0Tits
open scoped BoundedContinuousFunction
open MeasureTheory
def IsGeodesicSegment {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y
def IsUnitGeodesic {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧ ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y), dist (γ s) (γ t) = |s - t|
def IsGeodesicLine {X : Type*} [MetricSpace X] (σ : ℝ → X) : Prop :=
  ∀ s t : ℝ, dist (σ s) (σ t) = |s - t|
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSegment x y γ) ∧
  ∀ (x y z : X) (γ η : ℝ → X), IsGeodesicSegment x y γ → IsGeodesicSegment x z η → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, dist (γ t) (η u) ^ 2 ≤
        (t ^ 2 - t * u) * dist x y ^ 2 +
        (u ^ 2 - t * u) * dist x z ^ 2 + t * u * dist y z ^ 2
def IsGeodesicallyConvex {X : Type*} [MetricSpace X] (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ γ : ℝ → X, IsGeodesicSegment x y γ → ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C
def IsClosedConvex {X : Type*} [MetricSpace X] (W : Set X) : Prop :=
  IsClosed W ∧ IsGeodesicallyConvex W
def IsFlat {X : Type*} [MetricSpace X] (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → X) : Prop :=
  Isometry f
def HasFlatRankLE (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ d : ℕ, ∀ f : EuclideanSpace ℝ (Fin d) → X, IsFlat d f → d ≤ n
def IsCocompactAction (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  (∀ g : G, Isometry (fun x : X => g • x)) ∧
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x
def IsMinimalAction (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  ∀ C : Set X, C.Nonempty → IsClosed C → IsGeodesicallyConvex C → (∀ g : G, ∀ x ∈ C, g • x ∈ C) → C = Set.univ
def IsGeometricAction (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] : Prop :=
  IsCAT0 X ∧
  (∀ g : Γ, Isometry (fun x : X => g • x)) ∧
  (∀ K : Set X, IsCompact K → {g : Γ | ((fun x : X => g • x) '' K ∩ K).Nonempty}.Finite) ∧
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : Γ, ∃ k ∈ K, g • k = x
def IsMetricProduct {X Y₁ Y₂ : Type*} [MetricSpace X] [MetricSpace Y₁] [MetricSpace Y₂]
    (Φ : Y₁ × Y₂ ≃ X) : Prop :=
  ∀ p q : Y₁ × Y₂, dist (Φ p) (Φ q) = Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)
def IsIrreducibleMetric.{u} (X : Type u) [MetricSpace X] : Prop :=
  ¬ ∃ (Y₁ Y₂ : Type u) (_ : MetricSpace Y₁) (_ : MetricSpace Y₂), Nontrivial Y₁ ∧ Nontrivial Y₂ ∧ ∃ Φ : Y₁ × Y₂ ≃ X, IsMetricProduct Φ
def BoundsFlatHalfPlane {X : Type*} [MetricSpace X] (c : ℝ → X) : Prop :=
  ∃ f : ℝ × NNReal → X, (∀ p q : ℝ × NNReal, dist (f p) (f q) = Real.sqrt ((p.1 - q.1) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2)) ∧ ∀ t : ℝ, f (t, 0) = c t
def IsRankOneLine {X : Type*} [MetricSpace X] (c : ℝ → X) : Prop :=
  IsGeodesicLine c ∧ ¬ BoundsFlatHalfPlane c
def IsRankOneIsometry {G : Type*} (X : Type*) [Group G] [MetricSpace X] [MulAction G X]
    (g : G) : Prop :=
  ∃ c : ℝ → X, IsRankOneLine c ∧ ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, g • c t = c (t + s)
def IsEllipticIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  Isometry g ∧ ∃ x : X, g x = x
def IsHyperbolicIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  Isometry g ∧ ∃ (σ : ℝ → X) (τ : ℝ), IsGeodesicLine σ ∧ 0 < τ ∧ ∀ t : ℝ, g (σ t) = σ (t + τ)
def IsSemisimpleIsometry {X : Type*} [MetricSpace X] (g : X → X) : Prop :=
  IsEllipticIsometry g ∨ IsHyperbolicIsometry g
def IsVirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, (∀ x y : A, x * y = y * x) ∧ A.FiniteIndex
noncomputable def leftTranslateDisc {G : Type*} [Group G] (g : G)
    (f : @BoundedContinuousFunction G ℂ ⊥ _) :
    @BoundedContinuousFunction G ℂ ⊥ _ :=
  letI : TopologicalSpace G := ⊥
  f.compContinuous ⟨fun x => g⁻¹ * x, continuous_bot⟩
def IsAmenableGroup (G : Type*) [Group G] : Prop :=
  letI : TopologicalSpace G := ⊥
  ∃ m : (G →ᵇ ℂ) →ₗ[ℂ] ℂ, m (BoundedContinuousFunction.const G 1) = 1 ∧ (∀ f : G →ᵇ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) → 0 ≤ (m f).re ∧ (m f).im = 0) ∧
    ∀ (g : G) (f : G →ᵇ ℂ), m (leftTranslateDisc g f) = m f
def ContainsFreeSubgroup2 (G : Type*) [Group G] : Prop :=
  ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f
def AdamsBallmannCaprace (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (_hact : IsGeometricAction Γ X) : Prop :=
  ∀ H : Subgroup Γ, IsAmenableGroup H → IsVirtuallyAbelian H
@[ext]
structure GeodesicRay {X : Type*} [MetricSpace X] (o : X) where
  toFun : NNReal → X
  map_zero' : toFun 0 = o
  dist_eq : ∀ s t : NNReal, dist (toFun s) (toFun t) = |(s : ℝ) - (t : ℝ)|
instance {X : Type*} [MetricSpace X] {o : X} : CoeFun (GeodesicRay o) (fun _ => NNReal → X) where
  coe := GeodesicRay.toFun
def GeodesicRay.toContinuousMap {X : Type*} [MetricSpace X] {o : X} (ξ : GeodesicRay o) :
    C(NNReal, X) :=
  ⟨ξ.toFun, (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [ξ.dist_eq, NNReal.coe_one, one_mul, NNReal.dist_eq]).continuous⟩
instance {X : Type*} [MetricSpace X] {o : X} : TopologicalSpace (GeodesicRay o) :=
  TopologicalSpace.induced GeodesicRay.toContinuousMap inferInstance
noncomputable def titsAngle {X : Type*} [MetricSpace X] {o : X}
    (ξ η : GeodesicRay o) : ℝ :=
  2 * Real.arcsin (⨆ t : Set.Ioi (0 : ℝ),
    dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1))
def TendstoRay {X : Type*} [MetricSpace X] (o : X) (x : ℕ → X) (ξ : GeodesicRay o) : Prop :=
  Filter.Tendsto (fun n => dist o (x n)) Filter.atTop Filter.atTop ∧
  ∀ (r : NNReal) (γ : ℕ → ℝ → X), (∀ n, IsGeodesicSegment o (x n) (γ n)) → Filter.Tendsto (fun n => γ n (min 1 ((r : ℝ) / dist o (x n)))) Filter.atTop (nhds (ξ r))
def IsBoundaryTranslate {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] {o : X}
    (g : G) (ξ η : GeodesicRay o) : Prop :=
  ∃ C : ℝ, ∀ t : NNReal, dist (g • ξ t) (η t) ≤ C
def BoundaryFixes {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] {o : X}
    (g : G) (ξ : GeodesicRay o) : Prop :=
  ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) (g • ξ t) ≤ C
def FixesBoundaryPoint (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) : Prop :=
  ∃ ξ : GeodesicRay o, ∀ g : G, BoundaryFixes g ξ
def HasFullLimitSet (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) : Prop :=
  ∀ ξ : GeodesicRay o, ∃ g : ℕ → G, TendstoRay o (fun n => g n • o) ξ
def LineHasEndpoints {X : Type*} [MetricSpace X] {o : X} (σ : ℝ → X)
    (η η' : GeodesicRay o) : Prop :=
  (∃ C : ℝ, ∀ t : NNReal, dist (σ (t : ℝ)) (η t) ≤ C) ∧
  (∃ C : ℝ, ∀ t : NNReal, dist (σ (-(t : ℝ))) (η' t) ≤ C)
def BuildingLink {Z : Type*} (dZ : Z → Z → ℝ) (η η' : Z) : Set Z :=
  {q : Z | dZ η q = Real.pi / 2 ∧ dZ η' q = Real.pi / 2}
abbrev SphereVec (d : ℕ) := {v : EuclideanSpace ℝ (Fin d) // ‖v‖ = 1}
noncomputable def sphereDist {d : ℕ} (u v : SphereVec d) : ℝ :=
  Real.arccos (inner ℝ u.1 v.1)
def applyOrth {d : ℕ} (w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : SphereVec d) : SphereVec d :=
  ⟨w u.1, by simpa using u.2⟩
def IsOrthoReflection {d : ℕ}
    (r : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ α : EuclideanSpace ℝ (Fin d), α ≠ 0 ∧ ∀ v, r v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α
def IsWallNormal {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d)) : Prop :=
  α ≠ 0 ∧ ∃ r ∈ W, ∀ v, r v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α
def IsFiniteReflectionGroup {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  Finite W ∧
  W = Subgroup.closure {r | r ∈ W ∧ IsOrthoReflection r} ∧
  ∀ v : EuclideanSpace ℝ (Fin d), (∀ w ∈ W, w v = v) → v = 0
def IsRegularVec {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v₀ : SphereVec d) : Prop :=
  ∀ α, IsWallNormal W α → inner ℝ v₀.1 α ≠ 0
def modelChamber {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v₀ : SphereVec d) : Set (SphereVec d) :=
  {u | ∀ α, IsWallNormal W α → 0 ≤ inner ℝ v₀.1 α → 0 ≤ inner ℝ u.1 α}
def IsSphericallyConvex {d : ℕ} (K : Set (SphereVec d)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u.1 + v.1 ≠ 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : SphereVec d, (∃ c : ℝ, 0 < c ∧ w.1 = c • ((1 - t) • u.1 + t • v.1)) → w ∈ K
def IsKleinerLeebThickAtlas {Z : Type*} (dZ : Z → Z → ℝ) {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)) : Prop :=
  1 ≤ d ∧
  IsFiniteReflectionGroup W ∧
  A.Nonempty ∧
  (∀ ι ∈ A, ∀ u v : SphereVec d, dZ (ι u) (ι v) = sphereDist u v) ∧
  (∀ ι ∈ A, ∀ w ∈ W, (fun u => ι (applyOrth w u)) ∈ A) ∧
  (∀ ι₁ ∈ A, ∀ ι₂ ∈ A, IsSphericallyConvex (ι₁ ⁻¹' Set.range ι₂) ∧ ∃ w ∈ W, ∀ u : SphereVec d, ι₁ u ∈ Set.range ι₂ → ι₂ (applyOrth w u) = ι₁ u) ∧
  (∀ x y : Z, ∃ ι ∈ A, x ∈ Set.range ι ∧ y ∈ Set.range ι) ∧
  (∀ ι ∈ A, ∀ v₀ : SphereVec d, IsRegularVec W v₀ → ∀ α, IsWallNormal W α →
      let Δ := modelChamber W v₀
      let P := Δ ∩ {u : SphereVec d | inner ℝ u.1 α = 0}
      ((∀ β, IsWallNormal W β → (∀ u ∈ P, inner ℝ u.1 β = 0) → ∃ c : ℝ, β = c • α) ∨ d = 1) → ∃ ι₁ ∈ A, ∃ ι₂ ∈ A, ∃ ι₃ ∈ A, ι '' P ⊆ ι₁ '' Δ ∧ ι '' P ⊆ ι₂ '' Δ ∧ ι '' P ⊆ ι₃ '' Δ ∧
        ι₁ '' Δ ≠ ι₂ '' Δ ∧ ι₁ '' Δ ≠ ι₃ '' Δ ∧ ι₂ '' Δ ≠ ι₃ '' Δ) ∧
  (∀ x y z : Z, dZ x z ≤ dZ x y + dZ y z)
def IsThickSphericalBuilding (Z : Type*) (dZ : Z → Z → ℝ) : Prop :=
  ∃ (d : ℕ)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)), IsKleinerLeebThickAtlas dZ W A
def BuildingChambers {Z : Type*} {d : ℕ} (A : Set (SphereVec d → Z)) (Δ : Set (SphereVec d)) :
    Set (Set Z) :=
  {C | ∃ ι ∈ A, C = ι '' Δ}
def SphericalBuildingWeylTheory (Z : Type*) (dZ : Z → Z → ℝ) : Prop :=
  ∀ (d : ℕ)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)), IsKleinerLeebThickAtlas dZ W A → ∃ (v₀ : SphereVec d), IsRegularVec W v₀ ∧
      let Δ := modelChamber W v₀
      let Ch := BuildingChambers A Δ
      ∃ (t : Δ) (op : Δ → Δ) (M : CoxeterMatrix (Fin d)) (cs : CoxeterSystem M W)
        (θ : Z → Δ) (δ : Ch → Ch → W), IsRegularVec W t.1 ∧ (∀ u v : Δ, 0 ≤ inner ℝ u.1.1 v.1.1) ∧ (∀ s : Δ, op (op s) = s) ∧
        (∀ u v : Δ, sphereDist (op u).1 (op v).1 = sphereDist u.1 v.1) ∧ (∀ (w : W) (s : Δ), inner ℝ t.1.1 (applyOrth w.1 s.1).1 ≤ inner ℝ t.1.1 s.1.1 ∧
          (inner ℝ t.1.1 (applyOrth w.1 s.1).1 = inner ℝ t.1.1 s.1.1 → applyOrth w.1 s.1 = s.1)) ∧ Finite {f : Δ ≃ Δ | ∀ u v : Δ, sphereDist (f u).1 (f v).1 = sphereDist u.1 v.1} ∧
        (∀ x y : Z, sphereDist (θ x).1 (θ y).1 ≤ dZ x y) ∧ (∀ ι ∈ A, ∀ u : SphereVec d, ∃ w ∈ W, (θ (ι u)).1 = applyOrth w u) ∧ (∀ ι ∈ A, ∀ u : Δ, θ (ι u.1) = u) ∧
        (∀ ι ∈ A, ∀ u : SphereVec d, θ (ι ⟨-u.1, by simp [u.2]⟩) = op (θ (ι u))) ∧
        (∀ C D : Ch, (∃ x ∈ C.1 ∩ D.1, θ x = t) → C = D) ∧ (∀ C D : Ch, δ C D = 1 ↔ C = D) ∧ (∀ C D E : Ch, ∀ i : Fin d,
          δ D E = cs.simple i → δ C E = δ C D * cs.simple i ∨ δ C E = δ C D) ∧ (∀ C D E : Ch, ∀ i : Fin d,
          ¬ cs.IsRightDescent (δ C D) i → δ D E = cs.simple i → δ C E = δ C D * cs.simple i) ∧ (∀ C D : Ch, ∀ i : Fin d,
          ∃ E : Ch, δ D E = cs.simple i ∧ δ C E = δ C D * cs.simple i) ∧ (∀ C : Ch, ∀ i : Fin d, ∃ D₁ D₂ : Ch, D₁ ≠ C ∧ D₂ ≠ C ∧ D₁ ≠ D₂ ∧
            δ C D₁ = cs.simple i ∧ δ C D₂ = cs.simple i) ∧ (∀ i : Fin d, (d = 1 ∧ ∀ C D : Ch, δ C D = 1 ∨ δ C D = cs.simple i) ∨ ∃ u : Δ, ∀ C D : Ch,
            (δ C D = 1 ∨ δ C D = cs.simple i) ↔ ∀ x ∈ C.1, θ x = u → x ∈ D.1) ∧ (∀ J : Set (Fin d), J ≠ Set.univ → ∃ p : Δ, ∀ C D : Ch, δ C D ∈ Subgroup.closure (cs.simple '' J) →
            ∀ x ∈ C.1, θ x = p → x ∈ D.1) ∧ (∀ w₀ : W, (∀ w : W, cs.length w ≤ cs.length w₀) → ∀ C D : Ch, δ C D = w₀ ↔
            ∀ x ∈ C.1, θ x = t → ∀ y ∈ D.1, θ y = op t → dZ x y = Real.pi) ∧ (∀ ξ : Z, ∀ ι ∈ A,
          let Antσ := {u : SphereVec d | dZ ξ (ι u) = Real.pi}
          Antσ.Nonempty ∧ ∀ u : SphereVec d, dZ ξ (ι u) = Real.pi - ⨅ a : Antσ, sphereDist u a.1) ∧ (∀ φ : Z ≃ Z, (∀ x y : Z, dZ (φ x) (φ y) = dZ x y) →
          (∀ C : Ch, (φ '' C.1) ∈ Ch) ∧ ∃ φ_Δ : Δ ≃ Δ, (∀ u v : Δ, sphereDist (φ_Δ u).1 (φ_Δ v).1 = sphereDist u.1 v.1) ∧ (∀ x : Z, θ (φ x) = φ_Δ (θ x)) ∧ (φ_Δ = Equiv.refl Δ →
              ∀ (C D : Ch) (hC : φ '' C.1 ∈ Ch) (hD : φ '' D.1 ∈ Ch),
                δ ⟨φ '' C.1, hC⟩ ⟨φ '' D.1, hD⟩ = δ C D))
def SphericalBuildingWeylTheoryFull (Z : Type*) (dZ : Z → Z → ℝ) : Prop :=
  ∀ (d : ℕ)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)), IsKleinerLeebThickAtlas dZ W A → ∃ (v₀ : SphereVec d), IsRegularVec W v₀ ∧
      let Δ := modelChamber W v₀
      let Ch := BuildingChambers A Δ
      ∃ (t : Δ) (op : Δ → Δ) (M : CoxeterMatrix (Fin d)) (cs : CoxeterSystem M W)
        (n u : Fin d → SphereVec d) (θ : Z → Δ) (δ : Ch → Ch → W), IsRegularVec W t.1 ∧ (∀ x y : Δ, 0 ≤ inner ℝ x.1.1 y.1.1) ∧ (∀ s : Δ, op (op s) = s) ∧
        (∀ x y : Δ, sphereDist (op x).1 (op y).1 = sphereDist x.1 y.1) ∧ (∀ (w : W) (s : Δ), inner ℝ t.1.1 (applyOrth w.1 s.1).1 ≤ inner ℝ t.1.1 s.1.1 ∧
          (inner ℝ t.1.1 (applyOrth w.1 s.1).1 = inner ℝ t.1.1 s.1.1 → applyOrth w.1 s.1 = s.1)) ∧ Finite {f : Δ ≃ Δ | ∀ x y : Δ, sphereDist (f x).1 (f y).1 = sphereDist x.1 y.1} ∧
        (∀ x y : Z, sphereDist (θ x).1 (θ y).1 ≤ dZ x y) ∧ (∀ ι ∈ A, ∀ x : SphereVec d, ∃ w ∈ W, (θ (ι x)).1 = applyOrth w x) ∧ (∀ ι ∈ A, ∀ x : Δ, θ (ι x.1) = x) ∧
        (∀ ι ∈ A, ∀ x : SphereVec d, θ (ι ⟨-x.1, by simp [x.2]⟩) = op (θ (ι x))) ∧
        (∀ C D : Ch, (∃ x ∈ C.1 ∩ D.1, θ x = t) → C = D) ∧ (∀ C D : Ch, δ C D = 1 ↔ C = D) ∧ (∀ C D E : Ch, ∀ i : Fin d,
          δ D E = cs.simple i → δ C E = δ C D * cs.simple i ∨ δ C E = δ C D) ∧ (∀ C D E : Ch, ∀ i : Fin d,
          ¬ cs.IsRightDescent (δ C D) i → δ D E = cs.simple i → δ C E = δ C D * cs.simple i) ∧ (∀ C D : Ch, ∀ i : Fin d,
          ∃ E : Ch, δ D E = cs.simple i ∧ δ C E = δ C D * cs.simple i) ∧ (∀ C : Ch, ∀ i : Fin d, ∃ D₁ D₂ : Ch, D₁ ≠ C ∧ D₂ ≠ C ∧ D₁ ≠ D₂ ∧
            δ C D₁ = cs.simple i ∧ δ C D₂ = cs.simple i) ∧ (∀ i : Fin d, (d = 1 ∧ ∀ C D : Ch, δ C D = 1 ∨ δ C D = cs.simple i) ∨ ∃ p : Δ, ∀ C D : Ch,
            (δ C D = 1 ∨ δ C D = cs.simple i) ↔ ∀ x ∈ C.1, θ x = p → x ∈ D.1) ∧ (∀ J : Set (Fin d), J ≠ Set.univ → ∃ p : Δ, ∀ C D : Ch, δ C D ∈ Subgroup.closure (cs.simple '' J) →
            ∀ x ∈ C.1, θ x = p → x ∈ D.1) ∧ (∀ w₀ : W, (∀ w : W, cs.length w ≤ cs.length w₀) → ∀ C D : Ch, δ C D = w₀ ↔
            ∀ x ∈ C.1, θ x = t → ∀ y ∈ D.1, θ y = op t → dZ x y = Real.pi) ∧ (∀ ξ : Z, ∀ ι ∈ A,
          let Antσ := {x : SphereVec d | dZ ξ (ι x) = Real.pi}
          Antσ.Nonempty ∧ ∀ x : SphereVec d, dZ ξ (ι x) = Real.pi - ⨅ a : Antσ, sphereDist x a.1) ∧ (∀ φ : Z ≃ Z, (∀ x y : Z, dZ (φ x) (φ y) = dZ x y) →
          (∀ C : Ch, (φ '' C.1) ∈ Ch) ∧ ∃ φ_Δ : Δ ≃ Δ, (∀ x y : Δ, sphereDist (φ_Δ x).1 (φ_Δ y).1 = sphereDist x.1 y.1) ∧ (∀ x : Z, θ (φ x) = φ_Δ (θ x)) ∧ (φ_Δ = Equiv.refl Δ →
              ∀ (C D : Ch) (hC : φ '' C.1 ∈ Ch) (hD : φ '' D.1 ∈ Ch),
                δ ⟨φ '' C.1, hC⟩ ⟨φ '' D.1, hD⟩ = δ C D)) ∧
        LinearIndependent ℝ (fun a => (n a).1) ∧ (∀ a : Fin d, IsWallNormal W (n a).1) ∧ (∀ a : Fin d, ∀ v, (cs.simple a).1 v =
          v - (2 * inner ℝ v (n a).1 / ‖(n a).1‖ ^ 2) • (n a).1) ∧ (∀ x : SphereVec d, x ∈ Δ ↔ ∀ b : Fin d, 0 ≤ inner ℝ x.1 (n b).1) ∧
        (∀ a b : Fin d, a ≠ b → inner ℝ (u a).1 (n b).1 = 0) ∧ (∀ a : Fin d, 0 < inner ℝ (u a).1 (n a).1) ∧ (∀ a : Fin d,
          {w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) |
            w ∈ W ∧ w (u a).1 = (u a).1} =
          (Subgroup.closure (Subtype.val '' (cs.simple '' {b : Fin d | b ≠ a})) : Set _)) ∧ (∀ (a : Fin d) (η η' : Z), 2 ≤ d → dZ η η' = Real.pi →
          (∃ ι₀ ∈ A, ι₀ (u a) = η ∧ ι₀ ⟨-(u a).1, by simp [(u a).2]⟩ = η') →
          let J : Set (Fin d) := {b | b ≠ a}
          let WJ : Subgroup W := Subgroup.closure (cs.simple '' J)
          (∀ C D : Ch, η ∈ C.1 → (η ∈ D.1 ↔ δ C D ∈ WJ)) ∧ (∀ (w₀ wJ : W), (∀ w : W, cs.length w ≤ cs.length w₀) → wJ ∈ WJ → (∀ w ∈ WJ, cs.length w ≤ cs.length wJ) →
            ∀ D₁ : Ch, η ∈ D₁.1 → ∃ D₁' : Ch, η' ∈ D₁'.1 ∧ cs.length (δ D₁' D₁) + cs.length wJ = cs.length w₀ ∧ ∀ D₂ : Ch, η ∈ D₂.1 →
                  cs.length (δ D₁' D₂) = cs.length (δ D₁' D₁) + cs.length (δ D₁ D₂))) ∧ (∀ (w₀ : W), (∀ w : W, cs.length w ≤ cs.length w₀) → ∀ D₁' D₂ : Ch, δ D₁' D₂ = w₀ →
            ∃ ι ∈ A, D₁'.1 ⊆ Set.range ι ∧ D₂.1 ⊆ Set.range ι ∧ ∀ C : Ch, cs.length (δ D₁' C) + cs.length (δ C D₂) = cs.length w₀ → C.1 ⊆ Set.range ι)
lemma SphericalBuildingWeylTheoryFull.toWeylTheory {Z : Type*} {dZ : Z → Z → ℝ}
    (h : SphericalBuildingWeylTheoryFull Z dZ) : SphericalBuildingWeylTheory Z dZ := by
  intro d W A hA
  obtain ⟨v₀, hv₀, t, op, M, cs, _n, _u, θ, δ,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, _⟩ := h d W A hA
  exact ⟨v₀, hv₀, t, op, M, cs, θ, δ,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
structure CountableProb (G : Type*) where
  weight : G → ℝ
  nonneg : ∀ g, 0 ≤ weight g
  summable : Summable weight
  tsum_eq_one : ∑' g, weight g = 1
def CountableProb.supp {G : Type*} (μ : CountableProb G) : Set G :=
  {g : G | 0 < μ.weight g}
def CountableProb.IsSymmetric {G : Type*} [Group G] (μ : CountableProb G) : Prop :=
  ∀ g : G, μ.weight g⁻¹ = μ.weight g
def CountableProb.IsGenerating {G : Type*} [Group G] (μ : CountableProb G) : Prop :=
  Subgroup.closure μ.supp = ⊤
def CountableProb.HasFiniteFirstMoment {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : CountableProb G) (o : X) : Prop :=
  Summable (fun g : G => μ.weight g * dist o (g • o))
noncomputable def CountableProb.toPMF {G : Type*} (μ : CountableProb G) : PMF G :=
  ⟨fun g => ENNReal.ofReal (μ.weight g), by
    have h : ∑' g, ENNReal.ofReal (μ.weight g) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg μ.nonneg μ.summable, μ.tsum_eq_one, ENNReal.ofReal_one]
    rw [← h]
    exact ENNReal.summable.hasSum⟩
noncomputable def CountableProb.toMeasure {G : Type*} (μ : CountableProb G) :
    @Measure G ⊤ :=
  letI : MeasurableSpace G := ⊤
  μ.toPMF.toMeasure
instance CountableProb.isProbabilityMeasure_toMeasure {G : Type*} (μ : CountableProb G) :
    @IsProbabilityMeasure G ⊤ μ.toMeasure := by
  let _ : MeasurableSpace G := ⊤
  exact PMF.toMeasure.isProbabilityMeasure μ.toPMF
noncomputable def walkSpaceMeasure {G : Type*} (μ : CountableProb G) :
    @Measure (ℤ → G) (@MeasurableSpace.pi ℤ (fun _ => G) (fun _ => ⊤)) :=
  letI : ∀ _ : ℤ, MeasurableSpace G := fun _ => ⊤
  Measure.infinitePi (fun _ : ℤ => μ.toMeasure)
def walkPos {G : Type*} [Group G] (ω : ℤ → G) : ℕ → G
  | 0 => 1
  | n + 1 => walkPos ω n * ω (n : ℤ)
def walkNeg {G : Type*} [Group G] (ω : ℤ → G) : ℕ → G
  | 0 => 1
  | n + 1 => walkNeg ω n * (ω (-(n + 1 : ℕ) : ℤ))⁻¹
def walkShift {G : Type*} (ω : ℤ → G) : ℤ → G :=
  fun k => ω (k + 1)
def walkRev {G : Type*} [Group G] (ω : ℤ → G) : ℤ → G :=
  fun k => (ω (-1 - k))⁻¹
noncomputable def walkExpectedDist {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : CountableProb G) (o : X) (n : ℕ) : ℝ :=
  letI : ∀ _ : ℤ, MeasurableSpace G := fun _ => ⊤
  ∫ ω, dist o (walkPos ω n • o) ∂(walkSpaceMeasure μ)
def HasLinearDrift {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : CountableProb G) (o : X) (ℓ : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ)) Filter.atTop (nhds ℓ)
def HasPositiveLinearDrift {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : CountableProb G) (o : X) : Prop :=
  ∃ ℓ : ℝ, 0 < ℓ ∧ HasLinearDrift μ o ℓ
structure MinimalSplittingData (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] where
  m : ℕ
  k : ℕ
  X_i : Fin k → Type
  instMetric : ∀ i : Fin k, MetricSpace (X_i i)
  instProper : ∀ i : Fin k, @ProperSpace (X_i i) (instMetric i).toPseudoMetricSpace
  o_i : ∀ i : Fin k, X_i i
  cat0_i : ∀ i : Fin k, @IsCAT0 (X_i i) (instMetric i)
  unbounded_i : ∀ i : Fin k, ¬ @Bornology.IsBounded (X_i i) (instMetric i).toPseudoMetricSpace.toBornology Set.univ
  irreducible_i : ∀ i : Fin k, @IsIrreducibleMetric (X_i i) (instMetric i)
  nonEuclidean_i : ∀ i : Fin k,
    letI := instMetric i
    ¬ ∃ n : ℕ, Nonempty (X_i i ≃ᵢ EuclideanSpace ℝ (Fin n))
  Γ₀ : Subgroup Γ
  Γ₀_finIdx : Γ₀.FiniteIndex
  act_E : MulAction Γ₀ (EuclideanSpace ℝ (Fin m))
  act_E_isom : ∀ g : Γ₀, Isometry (fun v : EuclideanSpace ℝ (Fin m) => act_E.smul g v)
  act_i : ∀ i : Fin k, MulAction Γ₀ (X_i i)
  act_i_isom : ∀ (i : Fin k) (g : Γ₀), @Isometry (X_i i) (X_i i) (instMetric i).toPseudoMetricSpace.toPseudoEMetricSpace
      (instMetric i).toPseudoMetricSpace.toPseudoEMetricSpace
      (fun x => (act_i i).smul g x)
  cocompact_i : ∀ i : Fin k,
    letI := instMetric i
    letI := act_i i
    IsCocompactAction Γ₀ (X_i i)
  embed : EuclideanSpace ℝ (Fin m) → (∀ i : Fin k, X_i i) → X
  embed_closedConvex :
    IsClosedConvex (Set.range (fun p : EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, X_i i) =>
      embed p.1 p.2))
  embed_Γ_inv : ∀ (g : Γ) (p : EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, X_i i)), g • embed p.1 p.2 ∈ Set.range (fun q : EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, X_i i) =>
      embed q.1 q.2)
  embed_minimal : ∀ C : Set X, C.Nonempty → IsClosedConvex C → C ⊆ Set.range (fun p : EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, X_i i) => embed p.1 p.2) →
    (∀ g : Γ, ∀ x ∈ C, g • x ∈ C) → C = Set.range (fun p : EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, X_i i) => embed p.1 p.2)
  embed_dist_sq : ∀ u v x y, dist (embed u x) (embed v y) ^ 2 =
      dist u v ^ 2 + ∑ i : Fin k, (@dist (X_i i) (instMetric i).toDist (x i) (y i)) ^ 2
  embed_equivar : ∀ (g : Γ₀) u x, g.1 • embed u x = embed (act_E.smul g u) (fun i => (act_i i).smul g (x i))
@[instance_reducible]
def MinimalSplittingData.factorAction {Γ X : Type} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (S : MinimalSplittingData Γ X)
    (H : Subgroup S.Γ₀) (i : Fin S.k) : MulAction H (S.X_i i) where
  smul h x := (S.act_i i).smul h.1 x
  one_smul x := (S.act_i i).one_smul x
  mul_smul a b x := (S.act_i i).mul_smul a.1 b.1 x
def KleinerRankOneInput : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [ProperSpace Y] (o : Y), IsCAT0 Y → (∃ (G : Type) (_ : Group G) (_ : MulAction G Y), IsCocompactAction G Y) → HasFlatRankLE Y 1 →
    ∀ p q : GeodesicRay o, p ≠ q → titsAngle p q = Real.pi
structure RandomWalkPublishedInputs : Prop where
  kingman_km_kai :
    ∀ (Y H : Type) [MetricSpace Y] [ProperSpace Y] [Group H] [Countable H] [MulAction H Y]
      (o : Y) (μ : CountableProb H) (ℓ : ℝ), IsCAT0 Y → (∀ h : H, Isometry (fun y : Y => h • y)) → μ.IsSymmetric → μ.IsGenerating → μ.HasFiniteFirstMoment o →
      ∀ (hℓ : 0 < ℓ), HasLinearDrift μ o ℓ →
      letI : ∀ _ : ℤ, MeasurableSpace H := fun _ => ⊤
      letI : MeasurableSpace (GeodesicRay o) := borel (GeodesicRay o)
      let P := walkSpaceMeasure μ
      ∃ (ξ_pos : (ℤ → H) → GeodesicRay o)
        (B : Type) (mB : MeasurableSpace B) (ν_B : @Measure B mB)
        (actB : MulAction H B) (π_B : B → GeodesicRay o), Measurable ξ_pos ∧ (∀ ω₁ ω₂ : ℤ → H, (∀ n : ℕ, ω₁ (n : ℤ) = ω₂ (n : ℤ)) → ξ_pos ω₁ = ξ_pos ω₂) ∧
        (∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ => dist o (walkPos ω n • o) / (n : ℝ))
          Filter.atTop (nhds ℓ)) ∧ (∀ᵐ ω ∂P, Filter.Tendsto
          (fun n : ℕ => dist (walkPos ω n • o)
            (ξ_pos ω ⟨(n : ℝ) * ℓ, mul_nonneg (Nat.cast_nonneg n) hℓ.le⟩) / (n : ℝ))
          Filter.atTop (nhds 0)) ∧ (∀ᵐ ω ∂P, IsBoundaryTranslate (ω 0) (ξ_pos (walkShift ω)) (ξ_pos ω)) ∧ (@IsProbabilityMeasure B mB ν_B) ∧
        (@Measurable B (GeodesicRay o) mB (borel (GeodesicRay o)) π_B) ∧ (∀ h : H, @Measurable B B mB mB (fun b => actB.smul h b)) ∧
        (∀ h : H, ∀ b : B, IsBoundaryTranslate h (π_B b) (π_B (actB.smul h b))) ∧ (@Measure.map B (GeodesicRay o) mB (borel (GeodesicRay o)) π_B ν_B = P.map ξ_pos) ∧
        (∀ E : Set (B × B), @MeasurableSet (B × B) (@Prod.instMeasurableSpace B B mB mB) E → (∀ h : H, ∀ b₁ b₂ : B, (b₁, b₂) ∈ E ↔ (actB.smul h b₁, actB.smul h b₂) ∈ E) →
          @Measure.prod B B mB mB ν_B ν_B E = 0 ∨ @Measure.prod B B mB mB ν_B ν_B Eᶜ = 0)
def HalfSphere {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) : Set (SphereVec d) :=
  {x : SphereVec d | 0 ≤ inner ℝ x.1 α}
structure SphericalBuildingEquatorInputs : Prop where
  weyl_theory_full : ∀ (Z : Type) (dZ : Z → Z → ℝ), SphericalBuildingWeylTheoryFull Z dZ
  lunule_lemma :
    ∀ {Z : Type} {dZ : Z → Z → ℝ} {d : ℕ}
      {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
      {A : Set (SphereVec d → Z)} (_hA : IsKleinerLeebThickAtlas dZ W A)
      (v₀ : SphereVec d) (_hv₀ : IsRegularVec W v₀)
      (η η' : Z), 2 ≤ d → dZ η η' = Real.pi → ∀ q : Z, q ∈ BuildingLink dZ η η' → ∃ C : BuildingChambers A (modelChamber W v₀), η ∈ C.1 ∧
          ∀ ι ∈ A, C.1 ⊆ Set.range ι → η' ∈ Set.range ι → q ∈ Set.range ι
  half_apartment_thickness_join :
    ∀ {Z : Type} {dZ : Z → Z → ℝ} {d : ℕ}
      {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
      {A : Set (SphereVec d → Z)} (_hA : IsKleinerLeebThickAtlas dZ W A)
      (ι : SphereVec d → Z) (_hι : ι ∈ A)
      (α : EuclideanSpace ℝ (Fin d)) (_hα : IsWallNormal W α), 2 ≤ d → ∃ ι₁ ∈ A, ∃ ι₂ ∈ A, ∃ ι₃ ∈ A, (∀ x : SphereVec d, inner ℝ x.1 α = 0 → ι₁ x = ι x ∧ ι₂ x = ι x ∧ ι₃ x = ι x) ∧
        ι₁ '' HalfSphere α ≠ ι₂ '' HalfSphere α ∧ ι₁ '' HalfSphere α ≠ ι₃ '' HalfSphere α ∧ ι₂ '' HalfSphere α ≠ ι₃ '' HalfSphere α ∧
        (∀ φ ψ : SphereVec d → Z, φ ∈ ({ι₁, ι₂, ι₃} : Set _) → ψ ∈ ({ι₁, ι₂, ι₃} : Set _) → φ '' HalfSphere α ≠ ψ '' HalfSphere α →
          ∃ ι_ab ∈ A, Set.range ι_ab = φ '' HalfSphere α ∪ ψ '' HalfSphere α)
  cat1_unique_geodesic :
    ∀ {Y : Type} [MetricSpace Y] [ProperSpace Y] (o : Y), IsCAT0 Y → ∀ (a b q₁ q₂ : GeodesicRay o) (r : ℝ), titsAngle a b < Real.pi → 0 ≤ r → r ≤ titsAngle a b →
        titsAngle a q₁ = r → titsAngle q₁ b = titsAngle a b - r → titsAngle a q₂ = r → titsAngle q₂ b = titsAngle a b - r → q₁ = q₂
  balser_lytchak_center :
    ∀ {Z : Type} {dZ : Z → Z → ℝ} {d : ℕ}
      {W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))}
      {A : Set (SphereVec d → Z)}, IsKleinerLeebThickAtlas dZ W A → ∀ C : Set Z, C.Nonempty →
        (∀ (x : ℕ → Z) (y : Z), (∀ n, x n ∈ C) → Filter.Tendsto (fun n => dZ (x n) y) Filter.atTop (nhds 0) → y ∈ C) →
        (∀ x ∈ C, ∀ y ∈ C, dZ x y < Real.pi → ∀ z : Z, dZ x z + dZ z y = dZ x y → z ∈ C) → (∃ p₀ ∈ C, ∀ q ∈ C, dZ p₀ q ≤ Real.pi / 2) → ∃ c ∈ C,
        ∀ φ : Z ≃ Z, (∀ x y : Z, dZ (φ x) (φ y) = dZ x y) → (∀ p, p ∈ C ↔ φ p ∈ C) → φ c = c
structure ParallelSetPublishedInputs : Prop where
  bh99_cm15_line_split :
    ∀ (Y H : Type) [MetricSpace Y] [ProperSpace Y] [Group H] [MulAction H Y]
      (o : Y) (σ : ℝ → Y) (η η' : GeodesicRay o), IsCAT0 Y → (∀ h : H, Isometry (fun y : Y => h • y)) → IsGeodesicLine σ → LineHasEndpoints σ η η' →
      (∀ h : H, BoundaryFixes h η ∧ BoundaryFixes h η') → ∃ (W : Set Y) (w₀ : Y) (hw₀ : w₀ ∈ W) (P_emb : ℝ → W → Y)
        (β : H →* Multiplicative ℝ) (actW : MulAction H W), IsClosedConvex W ∧ (∀ w : W, P_emb 0 w = w.1) ∧
        (∀ t : ℝ, P_emb t ⟨w₀, hw₀⟩ = σ t) ∧
        (∀ s t : ℝ, ∀ x y : W, dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2) ∧ (∀ (h : H) (t : ℝ) (w : W),
          h • P_emb t w = P_emb (t + Multiplicative.toAdd (β h)) (actW.smul h w)) ∧
        (∀ ξ : GeodesicRay (⟨w₀, hw₀⟩ : W),
          ∃ ξ' : GeodesicRay o, (∃ C : ℝ, ∀ t : NNReal, dist (ξ t).1 (ξ' t) ≤ C) ∧ ξ' ∈ BuildingLink titsAngle η η') ∧ (∀ q : GeodesicRay o, q ∈ BuildingLink titsAngle η η' →
          ∃ ξ : GeodesicRay (⟨w₀, hw₀⟩ : W),
            ∃ C : ℝ, ∀ t : NNReal, dist (ξ t).1 (q t) ≤ C) ∧ (∀ τ : ℝ → Y, IsGeodesicLine τ → LineHasEndpoints τ η η' → ∃ w : W, ∃ t₀ : ℝ, ∀ s : ℝ, τ s = P_emb (s + t₀) w)
structure HigherRankPart1Inputs : Prop where
  kleiner_rank_one : KleinerRankOneInput
  rw_inputs : RandomWalkPublishedInputs
  building_inputs : SphericalBuildingEquatorInputs
  parallel_inputs : ParallelSetPublishedInputs
structure HigherRankPart2Inputs (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (S : MinimalSplittingData Γ X) : Prop where
  hAB : AdamsBallmannCaprace Γ X hact
  kesten_pos_drift :
    ∀ (H₀ : Subgroup S.Γ₀) (o' : X) (μ : CountableProb H₀), Group.FG H₀ → ¬ IsAmenableGroup H₀ → μ.IsSymmetric → μ.IsGenerating → μ.supp.Finite → (1 : H₀) ∈ μ.supp →
      (∃ c : ℝ, 0 < c ∧ ∀ g ∈ μ.supp, μ.weight g = c) → o' ∈ Set.range (fun p : EuclideanSpace ℝ (Fin S.m) × (∀ i : Fin S.k, S.X_i i) =>
        S.embed p.1 p.2) →
      letI : MulAction H₀ X :=
        { smul := fun h x => h.1.1 • x
          one_smul := fun x => one_smul Γ x
          mul_smul := fun a b x => mul_smul a.1.1 b.1.1 x }
      HasPositiveLinearDrift μ o'
  wta26_rank_rigidity :
    ∀ i : Fin S.k,
      letI := S.instMetric i
      letI := S.act_i i
      (¬ ∃ g : S.Γ₀, IsRankOneIsometry (S.X_i i) g) → IsThickSphericalBuilding (GeodesicRay (S.o_i i)) titsAngle
noncomputable def titsCurveLength {X : Type*} [MetricSpace X] {o : X}
    (γ : ℝ → GeodesicRay o) (a b : ℝ) : ENNReal :=
  ⨆ (n : ℕ) (P : Fin (n + 1) → ℝ) (_ : Monotone P) (_ : P 0 = a) (_ : P (Fin.last n) = b), ∑ i : Fin n, ENNReal.ofReal (titsAngle (γ (P i.castSucc)) (γ (P i.succ)))
noncomputable def titsDist {X : Type*} [MetricSpace X] {o : X}
    (p q : GeodesicRay o) : ENNReal :=
  ⨅ (γ : ℝ → GeodesicRay o) (_ : γ 0 = p) (_ : γ 1 = q)
    (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → titsAngle (γ s) (γ t) < ε), titsCurveLength γ 0 1
def IsTitsGeodesic {X : Type*} [MetricSpace X] {o : X}
    (p q : GeodesicRay o) (L : ℝ) (γ : ℝ → GeodesicRay o) : Prop :=
  0 ≤ L ∧ γ 0 = p ∧ γ L = q ∧
  ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, titsDist (γ s) (γ t) = ENNReal.ofReal |s - t|
def IsTitsLocalGeodesic {X : Type*} [MetricSpace X] {o : X}
    (L : ℝ) (γ : ℝ → GeodesicRay o) : Prop :=
  0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) L, ∃ δ : ℝ, 0 < δ ∧ ∀ s₁ ∈ Set.Icc (0 : ℝ) L, ∀ s₂ ∈ Set.Icc (0 : ℝ) L,
      |s₁ - t| < δ → |s₂ - t| < δ → titsDist (γ s₁) (γ s₂) = ENNReal.ofReal |s₁ - s₂|
def IsTitsOpen {X : Type*} [MetricSpace X] {o : X} (U : Set (GeodesicRay o)) : Prop :=
  ∀ p ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ q : GeodesicRay o, titsAngle p q < r → q ∈ U
@[instance_reducible]
def titsTopology {X : Type*} [MetricSpace X] (o : X) : TopologicalSpace (GeodesicRay o) :=
  TopologicalSpace.generateFrom {U | IsTitsOpen U}
abbrev HalfPlane : Type := {z : EuclideanSpace ℝ (Fin 2) // 0 ≤ z 1}
def IsFlatHalfPlane {X : Type*} [MetricSpace X] (H : HalfPlane → X) : Prop :=
  Isometry H
def HasCoveringDimLE (K : Type*) [TopologicalSpace K] (d : ℕ) : Prop :=
  letI := Classical.propDecidable
  ∀ (m : ℕ) (U : Fin m → Set K), (∀ i, IsOpen (U i)) → (∀ x : K, ∃ i, x ∈ U i) → ∃ (n : ℕ) (V : Fin n → Set K), (∀ j, IsOpen (V j)) ∧ (∀ x : K, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧ ∀ x : K, (Finset.univ.filter fun j : Fin n => x ∈ V j).card ≤ d + 1
def IsAsymptoticCone {X : Type*} [MetricSpace X] (W : Set X)
    (ω : Ultrafilter ℕ) (r : ℕ → ℝ) (star : ℕ → W)
    (Z : Type*) [MetricSpace Z] (cls : (ℕ → W) → Z) : Prop :=
  (∀ n : ℕ, 0 < r n) ∧
  Filter.Tendsto r Filter.atTop Filter.atTop ∧
  (∀ x y : ℕ → W, (∃ C : ℝ, ∀ n : ℕ, dist (x n).1 (star n).1 ≤ C * r n) → (∃ C : ℝ, ∀ n : ℕ, dist (y n).1 (star n).1 ≤ C * r n) →
    Filter.Tendsto (fun n : ℕ => (r n)⁻¹ * dist (x n).1 (y n).1) (ω : Filter ℕ)
      (nhds (dist (cls x) (cls y)))) ∧
  (∀ z : Z, ∃ x : ℕ → W, (∃ C : ℝ, ∀ n : ℕ, dist (x n).1 (star n).1 ≤ C * r n) ∧ cls x = z)
def HasAsymptoticConeCompactDimLE {X : Type*} [MetricSpace X] (W : Set X) (d : ℕ) : Prop :=
  ∀ (ω : Ultrafilter ℕ), (∀ s : Set ℕ, s.Finite → s ∉ (ω : Filter ℕ)) → ∀ (r : ℕ → ℝ) (star : ℕ → W) (Z : Type) [MetricSpace Z] (cls : (ℕ → W) → Z),
      IsAsymptoticCone W ω r star Z cls → ∀ K : Set Z, IsCompact K → HasCoveringDimLE K d
structure FlatDoubleData {X : Type} [MetricSpace X] [ProperSpace X]
    (F : EuclideanSpace ℝ (Fin 2) → X) where
  Xhat : Type
  instMetric : MetricSpace Xhat
  instProper : @ProperSpace Xhat instMetric.toPseudoMetricSpace
  cat0 : @IsCAT0 Xhat instMetric
  inclPos : X → Xhat
  inclNeg : X → Xhat
  inclPos_isom : @Isometry X Xhat _ instMetric.toPseudoMetricSpace.toPseudoEMetricSpace inclPos
  inclNeg_isom : @Isometry X Xhat _ instMetric.toPseudoMetricSpace.toPseudoEMetricSpace inclNeg
  cover : Set.range inclPos ∪ Set.range inclNeg = Set.univ
  seam : ∀ x y : X, inclPos x = inclNeg y ↔ x = y ∧ x ∈ Set.range F
  refl : Xhat → Xhat
  refl_isom : @Isometry Xhat Xhat instMetric.toPseudoMetricSpace.toPseudoEMetricSpace
    instMetric.toPseudoMetricSpace.toPseudoEMetricSpace refl
  refl_pos : ∀ x : X, refl (inclPos x) = inclNeg x
  refl_neg : ∀ x : X, refl (inclNeg x) = inclPos x
  dist_across : ∀ x y : X, @dist Xhat instMetric.toDist (inclPos x) (inclNeg y) =
      ⨅ u : EuclideanSpace ℝ (Fin 2), dist x (F u) + dist (F u) y
abbrev MetricFunctional (X : Type*) (k : ℕ) := (X → ℝ) → (Fin k → X → ℝ) → ℝ
def BoundedLip {X : Type*} [MetricSpace X] (b : X → ℝ) : Prop :=
  (∃ K : NNReal, LipschitzWith K b) ∧ ∃ M : ℝ, ∀ x, |b x| ≤ M
def AdmissibleTuple {X : Type*} [MetricSpace X] {k : ℕ}
    (b : X → ℝ) (π : Fin k → X → ℝ) : Prop :=
  BoundedLip b ∧ ∀ i, ∃ K : NNReal, LipschitzWith K (π i)
def CurrentControls {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {k : ℕ}
    (T : MetricFunctional X k) (μ : Measure X) : Prop :=
  ∀ (b : X → ℝ) (π : Fin k → X → ℝ), BoundedLip b → (∀ i, LipschitzWith 1 (π i)) →
    |T b π| ≤ ∫ x, |b x| ∂μ
noncomputable def currentMass {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (T : MetricFunctional X k) : ℝ :=
  sInf {r : ℝ | ∃ μ : Measure X, IsFiniteMeasure μ ∧ CurrentControls T μ ∧ r = μ.real Set.univ}
structure IsMetricCurrent {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (T : MetricFunctional X k) : Prop where
  offDomain : ∀ b π, ¬ AdmissibleTuple b π → T b π = 0
  linearFirst : ∀ b₁ b₂ π (a c : ℝ), BoundedLip b₁ → BoundedLip b₂ → (∀ i, ∃ K : NNReal, LipschitzWith K (π i)) → T (fun x => a * b₁ x + c * b₂ x) π = a * T b₁ π + c * T b₂ π
  linearCoord : ∀ b π i f (a c : ℝ), AdmissibleTuple b π → (∃ K : NNReal, LipschitzWith K f) → T b (Function.update π i (fun x => a * π i x + c * f x)) =
      a * T b π + c * T b (Function.update π i f)
  sequentialContinuity : ∀ b π (πs : ℕ → Fin k → X → ℝ), BoundedLip b → (∀ i, ∃ K : NNReal, ∀ j, LipschitzWith K (πs j i)) →
    (∀ i x, Filter.Tendsto (fun j => πs j i x) Filter.atTop (nhds (π i x))) → Filter.Tendsto (fun j => T b (πs j)) Filter.atTop (nhds (T b π))
  locality : ∀ b π, AdmissibleTuple b π → (∃ (i : Fin k) (U : Set X) (c : ℝ), IsOpen U ∧ Function.support b ⊆ U ∧ ∀ x ∈ U, π i x = c) → T b π = 0
  finiteMass : ∃ μ : Measure X, IsFiniteMeasure μ ∧ CurrentControls T μ
noncomputable def currentBoundarySucc {X : Type*} [MetricSpace X] {k : ℕ}
    (T : MetricFunctional X (k + 1)) : MetricFunctional X k :=
  letI := Classical.propDecidable
  fun b π => if AdmissibleTuple b π then T (fun _ => 1) (Matrix.vecCons b π) else 0
structure IntegerChart (X : Type*) [MetricSpace X] (k : ℕ) where
  domain : Set (EuclideanSpace ℝ (Fin k))
  borel : MeasurableSet domain
  bounded : Bornology.IsBounded domain
  param : domain → X
  bilipschitz : ∃ L U : NNReal, LipschitzWith L param ∧ AntilipschitzWith U param
  multiplicity : EuclideanSpace ℝ (Fin k) → ℤ
  integrable : Integrable (fun z => (multiplicity z : ℝ)) (volume.restrict domain)
noncomputable def IntegerChart.scalar {X : Type*} [MetricSpace X] {k : ℕ}
    (C : IntegerChart X k) (f : X → ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  letI := Classical.propDecidable
  if hz : z ∈ C.domain then f (C.param ⟨z, hz⟩) else 0
noncomputable def IntegerChart.jacobian {X : Type*} [MetricSpace X] {k : ℕ}
    (C : IntegerChart X k) (π : Fin k → X → ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Matrix.det (fun i j =>
    (fderivWithin ℝ (C.scalar (π i)) C.domain z) (EuclideanSpace.single j 1))
noncomputable def IntegerChart.action {X : Type*} [MetricSpace X] {k : ℕ}
    (C : IntegerChart X k) : MetricFunctional X k :=
  letI := Classical.propDecidable
  fun b π => if AdmissibleTuple b π then
    ∫ z in C.domain, (C.multiplicity z : ℝ) * C.scalar b z * C.jacobian π z
  else 0
def IntegerRectifiable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (T : MetricFunctional X k) : Prop :=
  ∃ C : ℕ → IntegerChart X k, Pairwise (fun i j => Disjoint (Set.range (C i).param) (Set.range (C j).param)) ∧ (∀ i, IsMetricCurrent (C i).action) ∧
    Summable (fun i => currentMass (C i).action) ∧ ∀ b π, T b π = ∑' i, (C i).action b π
def IsIntegralCurrent {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (k : ℕ) → MetricFunctional X k → Prop
  | 0, T => IsMetricCurrent T ∧ IntegerRectifiable T
  | _ + 1, T => IsMetricCurrent T ∧ IntegerRectifiable T ∧ IsMetricCurrent (currentBoundarySucc T) ∧ IntegerRectifiable (currentBoundarySucc T)
def CompactlySupportedCurrent {X : Type*} [MetricSpace X] {k : ℕ}
    (T : MetricFunctional X k) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ b π, AdmissibleTuple b π → (∀ x ∈ K, b x = 0) → T b π = 0
def currentPushforward {X Y : Type*} {k : ℕ} (f : X → Y) (T : MetricFunctional X k) :
    MetricFunctional Y k :=
  fun b π => T (b ∘ f) (fun i => π i ∘ f)
def currentSub {X : Type*} {k : ℕ} (T₁ T₂ : MetricFunctional X k) : MetricFunctional X k :=
  fun b π => T₁ b π - T₂ b π
def currentSupport {X : Type*} [MetricSpace X] {k : ℕ} (T : MetricFunctional X k) : Set X :=
  {x : X | ∀ r : ℝ, 0 < r → ∃ b π, AdmissibleTuple b π ∧ Function.support b ⊆ Metric.ball x r ∧ T b π ≠ 0}
noncomputable def fillingDensity {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : X) (r : ℝ) (T : MetricFunctional X 2) : ENNReal :=
  sInf {m : ENNReal | ∃ V : MetricFunctional X 3, IsIntegralCurrent 3 V ∧ CompactlySupportedCurrent V ∧ (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r →
      T b π = currentBoundarySucc V b π) ∧ m = ENNReal.ofReal (currentMass V / r ^ 3)}
def AsympFillingZero {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : X) (T : MetricFunctional X 2) : Prop :=
  Filter.Tendsto (fun r : ℝ => fillingDensity p r T) Filter.atTop (nhds 0)
noncomputable def halfPlaneCurrent {X : Type*} [MetricSpace X] (Ψ : HalfPlane → X) :
    MetricFunctional X 2 :=
  letI := Classical.propDecidable
  let Hset : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 1}
  fun b π => if AdmissibleTuple b π then
    ∫ z in Hset,
      (if hz : 0 ≤ z 1 then b (Ψ ⟨z, hz⟩) else 0) *
      Matrix.det (fun i j =>
        (fderivWithin ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
          if hw : 0 ≤ w 1 then π i (Ψ ⟨w, hw⟩) else 0) Hset z) (EuclideanSpace.single j 1))
  else 0
def IsCanonicalGeodCone {X : Type*} [MetricSpace X] {o : X} (p : X) (L : ℝ)
    (α : ℝ → GeodesicRay o) (Ψ : HalfPlane → X) : Prop :=
  (∀ z : HalfPlane, dist p (Ψ z) = ‖z.1‖) ∧
  LipschitzWith (Real.toNNReal (max 1 (L / Real.pi))) Ψ ∧
  (∀ (φ : ℝ) (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) (r₁ r₂ : NNReal), dist
      (Ψ ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r₁ * Real.cos φ, r₁ * Real.sin φ], by
        change 0 ≤ (r₁ : ℝ) * Real.sin φ
        exact mul_nonneg r₁.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)⟩)
      (Ψ ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r₂ * Real.cos φ, r₂ * Real.sin φ], by
        change 0 ≤ (r₂ : ℝ) * Real.sin φ
        exact mul_nonneg r₂.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)⟩) =
      |(r₁ : ℝ) - (r₂ : ℝ)|) ∧
  ∀ (φ : ℝ) (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi), ∃ C : ℝ, ∀ r : NNReal,
      dist (Ψ ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos φ, r * Real.sin φ], by
        change 0 ≤ (r : ℝ) * Real.sin φ
        exact mul_nonneg r.coe_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)⟩)
        (α (L / Real.pi * φ) r) ≤ C
def IsLocalIntegral2Cycle {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : MetricFunctional X 2) : Prop :=
  ∀ (p : X) (r : ℝ), 0 < r → ∃ T_r : MetricFunctional X 2, IsIntegralCurrent 2 T_r ∧ CompactlySupportedCurrent T_r ∧
      (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r → T b π = T_r b π) ∧ (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r →
        currentBoundarySucc T_r b π = 0)
def IsAreaMinimizingLocal2Cycle {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : MetricFunctional X 2) : Prop :=
  ∀ (p : X) (r : ℝ), 0 < r → ∃ T_r : MetricFunctional X 2, IsIntegralCurrent 2 T_r ∧ CompactlySupportedCurrent T_r ∧
      (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r → T b π = T_r b π) ∧ (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r →
        currentBoundarySucc T_r b π = 0) ∧ (∀ V : MetricFunctional X 3, IsIntegralCurrent 3 V → CompactlySupportedCurrent V → (∀ x ∈ currentSupport V, x ∈ Metric.ball p r) →
        currentMass T_r ≤ currentMass (currentSub T_r (currentBoundarySucc V)))
structure RankTwoPublishedInputs : Prop where
  hAB : ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X), AdamsBallmannCaprace Γ X hact
  kleiner_rank_one : KleinerRankOneInput
  rw_inputs : RandomWalkPublishedInputs
  parallel_inputs : ParallelSetPublishedInputs
  kesten_pos_drift :
    ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X], IsGeometricAction Γ X → ∀ (H : Subgroup Γ) (o : X) (μ : CountableProb H),
        Group.FG H → ¬ IsAmenableGroup H → μ.IsSymmetric → μ.IsGenerating → μ.supp.Finite → (1 : H) ∈ μ.supp → (∃ c : ℝ, 0 < c ∧ ∀ g ∈ μ.supp, μ.weight g = c) →
        HasPositiveLinearDrift μ o
  bh99_geometric_semisimple :
    ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X], IsGeometricAction Γ X → ∃ k₀ : ℕ, 1 ≤ k₀ ∧
        ∀ g : Γ, (∃ n : ℕ, 1 ≤ n ∧ n ≤ k₀ ∧ g ^ n = 1) ∨ ∃ (c : ℝ → X) (τ : ℝ) (Y_g : Set X) (o_Y : Y_g) (P_emb : ℝ → Y_g → X)
            (g_bar : Y_g → Y_g), IsGeodesicLine c ∧ 0 < τ ∧ (∀ t : ℝ, g • c t = c (t + τ)) ∧ IsClosedConvex Y_g ∧ (∀ y : Y_g, P_emb 0 y = y.1) ∧ (∀ t : ℝ, P_emb t o_Y = c t) ∧
            (∀ s t : ℝ, ∀ x y : Y_g, dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2) ∧ Isometry g_bar ∧ g_bar o_Y = o_Y ∧
            (∀ (t : ℝ) (y : Y_g), g • P_emb t y = P_emb (t + τ) (g_bar y)) ∧ (∀ o : X, ∀ η η' : GeodesicRay o, LineHasEndpoints c η η' →
              ∀ q : GeodesicRay o, titsAngle η q + titsAngle q η' = Real.pi → q = η ∨ q = η' ∨ ∃ (y : GeodesicRay o_Y) (θ : ℝ), 0 < θ ∧ θ < Real.pi ∧ ∃ C : ℝ, ∀ t : NNReal,
                    dist (P_emb ((t : ℝ) * Real.cos θ) (y (Real.toNNReal ((t : ℝ) * Real.sin θ))))
                      (q t) ≤ C)
  cm15_geodesic_in_parallel :
    ∀ {X : Type} [MetricSpace X] [ProperSpace X] (o : X) (hcat : IsCAT0 X)
      (σ : ℝ → X) (η η' : GeodesicRay o) (W : Set X) (P_emb : ℝ → W → X), IsGeodesicLine σ → LineHasEndpoints σ η η' → IsClosedConvex W →
      (∀ s t : ℝ, ∀ x y : W, dist (P_emb s x) (P_emb t y) ^ 2 = (s - t) ^ 2 + dist x.1 y.1 ^ 2) → (∀ τ : ℝ → X, IsGeodesicLine τ → LineHasEndpoints τ η η' →
        ∃ w : W, ∃ t₀ : ℝ, ∀ s : ℝ, τ s = P_emb (s + t₀) w) → ∀ q : GeodesicRay o, titsAngle η q + titsAngle q η' = Real.pi →
        ∀ (x : X), x ∈ Set.range (fun p : ℝ × W => P_emb p.1 p.2) → ∀ (ρ : GeodesicRay x), (∃ C : ℝ, ∀ t : NNReal, dist (ρ t) (q t) ≤ C) →
            ∀ t : NNReal, ρ t ∈ Set.range (fun p : ℝ × W => P_emb p.1 p.2)
  bh99_cat1_tits :
    ∀ {X : Type} [MetricSpace X] [ProperSpace X] (o : X), IsCAT0 X → (∀ p : GeodesicRay o, titsDist p p = 0) ∧ (∀ p q : GeodesicRay o, titsDist p q = titsDist q p) ∧
      (∀ p q r : GeodesicRay o, titsDist p r ≤ titsDist p q + titsDist q r) ∧ (∀ p q : GeodesicRay o, titsDist p q = 0 ↔ p = q) ∧ (∀ p q : GeodesicRay o,
        (titsDist p q < ENNReal.ofReal Real.pi → titsDist p q = ENNReal.ofReal (titsAngle p q)) ∧ (ENNReal.ofReal Real.pi ≤ titsDist p q → titsAngle p q = Real.pi)) ∧
      (∀ p q r : GeodesicRay o, titsAngle p r ≤ titsAngle p q + titsAngle q r) ∧ (∀ u : ℕ → GeodesicRay o,
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, titsDist (u m) (u n) < ENNReal.ofReal ε) →
        ∃ p : GeodesicRay o, Filter.Tendsto (fun n => (titsDist (u n) p).toReal) Filter.atTop (nhds 0)) ∧ (∀ p q : GeodesicRay o, titsAngle p q < Real.pi →
        ∃ γ : ℝ → GeodesicRay o, IsTitsGeodesic p q (titsAngle p q) γ ∧ ∀ γ' : ℝ → GeodesicRay o, IsTitsGeodesic p q (titsAngle p q) γ' →
            ∀ t ∈ Set.Icc (0 : ℝ) (titsAngle p q), γ' t = γ t) ∧ (∀ (p : GeodesicRay o) (q_n : ℕ → GeodesicRay o) (q : GeodesicRay o)
         (γ_n : ℕ → ℝ → GeodesicRay o) (γ : ℝ → GeodesicRay o), titsAngle p q < Real.pi →
        (∀ n, titsAngle p (q_n n) < Real.pi ∧ IsTitsGeodesic p (q_n n) (titsAngle p (q_n n)) (γ_n n)) → IsTitsGeodesic p q (titsAngle p q) γ →
        Filter.Tendsto (fun n => titsAngle (q_n n) q) Filter.atTop (nhds 0) → ∀ (s_n : ℕ → ℝ) (s : ℝ), (∀ n, s_n n ∈ Set.Icc (0 : ℝ) 1) → Filter.Tendsto s_n Filter.atTop (nhds s) →
          Filter.Tendsto (fun n => titsAngle (γ_n n (s_n n * titsAngle p (q_n n)))
            (γ (s * titsAngle p q))) Filter.atTop (nhds 0)) ∧ (∀ (L : ℝ) (γ : ℝ → GeodesicRay o), L < Real.pi → IsTitsLocalGeodesic L γ → IsTitsGeodesic (γ 0) (γ L) L γ)
  bh99_flat_strip_2 :
    ∀ {X : Type} [MetricSpace X] [ProperSpace X], IsCAT0 X → ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → X), IsFlat 2 f₁ → IsFlat 2 f₂ → (∃ C : ℝ, ∀ u, dist (f₁ u) (f₂ u) ≤ C) →
        ∃ e : EuclideanSpace ℝ (Fin 3) → X, ∀ v w : EuclideanSpace ℝ (Fin 3), v 2 ∈ Set.Icc (0 : ℝ) (Metric.infDist (f₁ 0) (Set.range f₂)) →
            w 2 ∈ Set.Icc (0 : ℝ) (Metric.infDist (f₁ 0) (Set.range f₂)) → dist (e v) (e w) = dist v w
  bh99_reshetnyak_double :
    ∀ {X : Type} [MetricSpace X] [ProperSpace X], IsCAT0 X → ∀ (F : EuclideanSpace ℝ (Fin 2) → X), IsFlat 2 F → Nonempty (FlatDoubleData F)
  kleiner_rank_two_dim :
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] (o : X), IsCAT0 X → (∃ (G : Type) (_ : Group G) (_ : MulAction G X), IsCocompactAction G X) → HasFlatRankLE X 2 →
      (letI := titsTopology o
       ∀ K : Set (GeodesicRay o), IsCompact K → HasCoveringDimLE K 1) ∧ HasAsymptoticConeCompactDimLE (Set.univ : Set X) 2
  topology_dim_theory :
    (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] [FirstCountableTopology K], HasCoveringDimLE K 1 → (∃ (H : Set.Icc (0 : ℝ) 1 × K → K) (k₀ : K),
        Continuous H ∧ (∀ x : K, H (⟨0, le_rfl, zero_le_one⟩, x) = x) ∧
        (∀ x : K, H (⟨1, zero_le_one, le_rfl⟩, x) = k₀)) →
      ¬ ∃ (f : SphereVec 2 → K), Continuous f ∧ Function.Injective f) ∧ (∀ (K : Type) [MetricSpace K] [CompactSpace K] (A B : Set K) (d : ℕ),
      IsClosed A → IsClosed B → A ∪ B = Set.univ → HasCoveringDimLE A d → HasCoveringDimLE B d → HasCoveringDimLE K d)
  kl20_currents :
    (∀ {X : Type} [MetricSpace X] [ProperSpace X] (_hcat : IsCAT0 X)
       (F : EuclideanSpace ℝ (Fin 2) → X) (_hF : IsFlat 2 F)
       (D : FlatDoubleData F),
      letI := D.instMetric
      letI := D.instProper
      letI : MeasurableSpace D.Xhat := borel D.Xhat
      haveI : BorelSpace D.Xhat := ⟨rfl⟩
      HasAsymptoticConeCompactDimLE (Set.univ : Set D.Xhat) 2 → ∀ (o : X) (L : ℝ) (α : ℝ → GeodesicRay o) (Ψ_of : X → HalfPlane → X),
        0 < L → L ≤ 2 * Real.pi → IsTitsLocalGeodesic L α → (∃ u₀ u₁ : SphereVec 2, (∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u₀.1)) (α 0 t) ≤ C) ∧
          (∃ C : ℝ, ∀ t : NNReal, dist (F ((t : ℝ) • u₁.1)) (α L t) ≤ C)) → (∀ p ∈ Set.range F, IsCanonicalGeodCone p L α (Ψ_of p)) →
        let Q_of : X → MetricFunctional D.Xhat 2 := fun p =>
          currentSub (currentPushforward D.inclPos (halfPlaneCurrent (Ψ_of p)))
            (currentPushforward D.refl (currentPushforward D.inclPos (halfPlaneCurrent (Ψ_of p))))
        ∃ S : MetricFunctional D.Xhat 2, IsAreaMinimizingLocal2Cycle S ∧ (∀ p ∈ Set.range F, AsympFillingZero (D.inclPos p) (currentSub S (Q_of p))) ∧
          (∀ (x : ℕ → D.Xhat) (w : GeodesicRay (D.inclPos o)), (∀ n, x n ∈ currentSupport S) → TendstoRay (D.inclPos o) x w → ∃ t ∈ Set.Icc (0 : ℝ) L,
              (∃ C : ℝ, ∀ s : NNReal, dist (D.inclPos (α t s)) (w s) ≤ C) ∨ (∃ C : ℝ, ∀ s : NNReal, dist (D.inclNeg (α t s)) (w s) ≤ C))) ∧
    ((∀ {X : Type} [MetricSpace X] [ProperSpace X] (p : X) (K : NNReal) (Ψ : HalfPlane → X),
      letI : MeasurableSpace X := borel X
      haveI : BorelSpace X := ⟨rfl⟩
      LipschitzWith K Ψ → (∀ z : HalfPlane, dist p (Ψ z) = ‖z.1‖) → ∀ r : ℝ, 0 < r → ∃ H_r : MetricFunctional X 2, IsIntegralCurrent 2 H_r ∧ CompactlySupportedCurrent H_r ∧
          (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r → halfPlaneCurrent Ψ b π = H_r b π) ∧ currentMass H_r ≤ (K : ℝ) ^ 2 * (Real.pi * r ^ 2 / 2)) ∧
     (∀ {Y : Type} [MetricSpace Y] [ProperSpace Y],
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ (p : Y) (K : NNReal) (f₁ f₂ : HalfPlane → Y), LipschitzWith K f₁ → LipschitzWith K f₂ → (∀ z : HalfPlane, dist p (f₁ z) = ‖z.1‖) →
        (∀ z : HalfPlane, dist p (f₂ z) = ‖z.1‖) →
        (∀ x : ℝ, f₁ ⟨EuclideanSpace.single 0 x, by simp [EuclideanSpace.single]⟩ =
          f₂ ⟨EuclideanSpace.single 0 x, by simp [EuclideanSpace.single]⟩) →
        IsLocalIntegral2Cycle (currentSub (halfPlaneCurrent f₁) (halfPlaneCurrent f₂)))) ∧ (∀ {Xhat : Type} [MetricSpace Xhat] [ProperSpace Xhat], IsCAT0 Xhat →
      letI : MeasurableSpace Xhat := borel Xhat
      haveI : BorelSpace Xhat := ⟨rfl⟩
      ∀ (o : Xhat) (r : ℝ) (S Q : MetricFunctional Xhat 2) (V : MetricFunctional Xhat 3), 0 < r → IsLocalIntegral2Cycle S → IsLocalIntegral2Cycle Q →
        IsIntegralCurrent 3 V → CompactlySupportedCurrent V → (∀ b' π', AdmissibleTuple b' π' → Function.support b' ⊆ Metric.ball o (2 * r) →
          currentSub S Q b' π' = currentBoundarySucc V b' π') → ∃ s ∈ Set.Ioo r (2 * r), ∃ S_s Q_s T_s : MetricFunctional Xhat 2, ∃ V_s : MetricFunctional Xhat 3,
            IsIntegralCurrent 2 S_s ∧ CompactlySupportedCurrent S_s ∧ IsIntegralCurrent 2 Q_s ∧ CompactlySupportedCurrent Q_s ∧
            IsIntegralCurrent 2 T_s ∧ CompactlySupportedCurrent T_s ∧ IsIntegralCurrent 3 V_s ∧ CompactlySupportedCurrent V_s ∧
            (∀ b' π', AdmissibleTuple b' π' → Function.support b' ⊆ Metric.ball o s → S b' π' = S_s b' π' ∧ Q b' π' = Q_s b' π') ∧
            currentSupport S_s ⊆ currentSupport S ∩ Metric.closedBall o s ∧ currentSupport Q_s ⊆ currentSupport Q ∩ Metric.closedBall o s ∧
            currentSupport (currentBoundarySucc S_s) ⊆ currentSupport S ∩ Metric.sphere o s ∧ currentSupport (currentBoundarySucc Q_s) ⊆ currentSupport Q ∩ Metric.sphere o s ∧
            (∀ b' π', currentSub S_s Q_s b' π' = T_s b' π' + currentBoundarySucc V_s b' π') ∧ currentMass T_s ≤ currentMass V / r) ∧
    (∃ planarMult : ℝ → MetricFunctional (EuclideanSpace ℝ (Fin 2)) 2 → ℤ, (∀ (ρ : ℝ) (U : MetricFunctional (EuclideanSpace ℝ (Fin 2)) 2),
        0 < ρ → IsIntegralCurrent 2 U → CompactlySupportedCurrent U → (∀ y ∈ currentSupport (currentBoundarySucc U), ρ ≤ ‖y‖) →
        (|(planarMult ρ U : ℝ)|) * (Real.pi * ρ ^ 2) ≤ currentMass U) ∧ (∀ (ρ : ℝ) (U : MetricFunctional (EuclideanSpace ℝ (Fin 2)) 2),
        0 < ρ → IsIntegralCurrent 2 U → CompactlySupportedCurrent U → (∀ y ∈ currentSupport (currentBoundarySucc U), ρ ≤ ‖y‖) → (0 : EuclideanSpace ℝ (Fin 2)) ∉ currentSupport U →
        planarMult ρ U = 0) ∧ (∀ (ρ : ℝ) (U₁ U₂ U₃ : MetricFunctional (EuclideanSpace ℝ (Fin 2)) 2)
         (V : MetricFunctional (EuclideanSpace ℝ (Fin 2)) 3), 0 < ρ → IsIntegralCurrent 2 U₁ → CompactlySupportedCurrent U₁ →
        IsIntegralCurrent 2 U₂ → CompactlySupportedCurrent U₂ → IsIntegralCurrent 2 U₃ → CompactlySupportedCurrent U₃ → IsIntegralCurrent 3 V → CompactlySupportedCurrent V →
        (∀ y ∈ currentSupport (currentBoundarySucc U₁), ρ ≤ ‖y‖) → (∀ y ∈ currentSupport (currentBoundarySucc U₂), ρ ≤ ‖y‖) →
        (∀ b π, currentSub U₁ U₂ b π = U₃ b π + currentBoundarySucc V b π) → planarMult ρ U₃ = planarMult ρ U₁ - planarMult ρ U₂) ∧ (∀ {Y : Type} [MetricSpace Y] [ProperSpace Y],
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ (Φ : Y → EuclideanSpace ℝ (Fin 2)) (KΦ : NNReal), LipschitzWith KΦ Φ → (∀ (k : ℕ) (U : MetricFunctional Y k), IsIntegralCurrent k U → CompactlySupportedCurrent U →
            IsIntegralCurrent k (currentPushforward Φ U) ∧ CompactlySupportedCurrent (currentPushforward Φ U) ∧ currentSupport (currentPushforward Φ U) ⊆ Φ '' currentSupport U) ∧
          (∀ (U : MetricFunctional Y 2), IsIntegralCurrent 2 U → CompactlySupportedCurrent U → currentSupport (currentBoundarySucc (currentPushforward Φ U)) ⊆
              Φ '' currentSupport (currentBoundarySucc U))) ∧ (∀ {Y : Type} [MetricSpace Y] [ProperSpace Y],
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ (o : Y) (refl : Y → Y) (Ψ : HalfPlane → Y) (KΨ : NNReal)
          (Φ : Y → EuclideanSpace ℝ (Fin 2)) (KΦ : NNReal) (ρ s : ℝ), Isometry refl → LipschitzWith KΨ Ψ → (∀ z : HalfPlane, dist o (Ψ z) = ‖z.1‖) → LipschitzWith KΦ Φ →
          0 < ρ → ∀ (hs : 0 < s), (∀ x : Y, (Φ (refl x)) 0 = (Φ x) 0 ∧ (Φ (refl x)) 1 = -(Φ x) 1) → ∀ (Q_s : MetricFunctional Y 2),
            IsIntegralCurrent 2 Q_s → CompactlySupportedCurrent Q_s → currentSupport Q_s ⊆
              currentSupport (currentSub (halfPlaneCurrent Ψ) (currentPushforward refl (halfPlaneCurrent Ψ))) ∩
                Metric.closedBall o s → (∀ x ∈ currentSupport (currentBoundarySucc Q_s), ρ ≤ ‖Φ x‖) → (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball o s →
              currentSub (halfPlaneCurrent Ψ) (currentPushforward refl (halfPlaneCurrent Ψ)) b π =
                Q_s b π) → (∀ t : ℝ, 0 < t →
              (Φ (Ψ ⟨EuclideanSpace.single 0 t, by simp [EuclideanSpace.single]⟩)) 1 = 0 ∧
              0 < (Φ (Ψ ⟨EuclideanSpace.single 0 t, by simp [EuclideanSpace.single]⟩)) 0) →
            (∀ t : ℝ, 0 < t →
              (Φ (Ψ ⟨EuclideanSpace.single 0 (-t), by simp [EuclideanSpace.single]⟩)) 1 = 0 ∧
              (Φ (Ψ ⟨EuclideanSpace.single 0 (-t), by simp [EuclideanSpace.single]⟩)) 0 < 0) →
            (∀ (φ : ℝ) (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi),
              let z : HalfPlane :=
                ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s * Real.cos φ, s * Real.sin φ], by
                  change 0 ≤ s * Real.sin φ
                  exact mul_nonneg hs.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)⟩
              0 ≤ (Φ (Ψ z)) 1 ∧ ρ ≤ ‖Φ (Ψ z)‖) →
            |planarMult ρ (currentPushforward Φ Q_s)| = 1)) ∧ (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Xhat : Type} [MetricSpace Xhat] [ProperSpace Xhat], IsCAT0 Xhat →
        letI : MeasurableSpace Xhat := borel Xhat
        haveI : BorelSpace Xhat := ⟨rfl⟩
        ∀ (S : MetricFunctional Xhat 2), IsAreaMinimizingLocal2Cycle S → ∀ p ∈ currentSupport S, ∀ r : ℝ, 0 < r → ENNReal.ofReal c₀ ≤ fillingDensity p r S) ∧
    (∀ {Xhat : Type} [MetricSpace Xhat] [ProperSpace Xhat], IsCAT0 Xhat →
      letI : MeasurableSpace Xhat := borel Xhat
      haveI : BorelSpace Xhat := ⟨rfl⟩
      HasAsymptoticConeCompactDimLE (Set.univ : Set Xhat) 2 → ∀ (C ε : ℝ), 0 < C → 0 < ε → ∃ a' : ℝ, 0 < a' ∧ ∀ (p : Xhat) (S Q : MetricFunctional Xhat 2),
            IsAreaMinimizingLocal2Cycle S → AsympFillingZero p (currentSub S Q) → (∀ r : ℝ, 0 < r →
              ∃ Q_r : MetricFunctional Xhat 2, IsIntegralCurrent 2 Q_r ∧ CompactlySupportedCurrent Q_r ∧
                (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p r → Q b π = Q_r b π) ∧ currentMass Q_r ≤ C * r ^ 2) →
            ∀ r : ℝ, a' < r → fillingDensity p r (currentSub Q S) < ENNReal.ofReal ε) ∧ (∀ {X : Type} [MetricSpace X] [ProperSpace X], IsCAT0 X →
      letI : MeasurableSpace X := borel X
      haveI : BorelSpace X := ⟨rfl⟩
      ∀ (p : X) (R L η : ℝ) (f g : HalfPlane → X) (H : ℝ → HalfPlane → X), 0 < R → 0 < L → 0 ≤ η → (∀ z : HalfPlane, H 0 z = f z) → (∀ z : HalfPlane, H 1 z = g z) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z₁ z₂ : HalfPlane, ‖z₁.1‖ ≤ 2 * R → ‖z₂.1‖ ≤ 2 * R → dist (H t z₁) (H t z₂) ≤ L * dist z₁ z₂) → (∀ z : HalfPlane, ‖z.1‖ ≤ 2 * R →
          ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (H s z) (H t z) ≤ η * |s - t|) → (∀ z : HalfPlane, 2 * R < ‖z.1‖ → R ≤ dist p (f z) ∧ R ≤ dist p (g z)) →
        ∃ (W : MetricFunctional X 3) (E : MetricFunctional X 2), IsIntegralCurrent 3 W ∧ CompactlySupportedCurrent W ∧
          (∀ b π, AdmissibleTuple b π → Function.support b ⊆ Metric.ball p R → currentSub (halfPlaneCurrent g) (halfPlaneCurrent f) b π =
              currentBoundarySucc W b π + E b π) ∧ (∀ b π, AdmissibleTuple b π → (∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ z : HalfPlane,
              ((z.1 1 = 0 ∧ ‖z.1‖ ≤ 2 * R) ∨ ‖z.1‖ = 2 * R) → (∃ s ∈ Set.Icc (0 : ℝ) 1, H s z ≠ H 0 z) → b (H t z) = 0) → E b π = 0) ∧
          currentMass W ≤ 3 * L ^ 2 * η * (2 * Real.pi * R ^ 2))
end SubgroupsCAT0Tits
namespace SubgroupsCAT0Tits.Paper
def Theorem_3_1_Part1_Stmt : Prop :=
  HigherRankPart1Inputs →
  ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (_hact : IsGeometricAction Γ X) (S : MinimalSplittingData Γ X)
    (H : Subgroup S.Γ₀) (_hfg : Group.FG H) (i : Fin S.k),
    letI := S.instMetric i
    letI := S.instProper i
    letI := S.factorAction H i
    ∀ (μ : CountableProb H), μ.IsSymmetric → μ.IsGenerating → μ.HasFiniteFirstMoment (S.o_i i) → HasPositiveLinearDrift μ (S.o_i i) → (HasFlatRankLE (S.X_i i) 1 ∨
        IsThickSphericalBuilding (GeodesicRay (S.o_i i)) titsAngle) → ContainsFreeSubgroup2 H
def Theorem_3_1_Part2_Stmt : Prop :=
  HigherRankPart1Inputs →
  ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X]
    (hact : IsGeometricAction Γ X) (S : MinimalSplittingData Γ X), HigherRankPart2Inputs Γ X hact S → (∀ i : Fin S.k,
      letI := S.instMetric i
      letI := S.act_i i
      HasFlatRankLE (S.X_i i) 1 ∨ ¬ ∃ g : S.Γ₀, IsRankOneIsometry (S.X_i i) g) → ∀ H : Subgroup Γ, IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H
def Theorem_2_1_Stmt : Prop :=
  RankTwoPublishedInputs →
  ∀ (Γ X : Type) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction Γ X], IsGeometricAction Γ X → HasFlatRankLE X 2 →
    ∀ H : Subgroup Γ, IsVirtuallyAbelian H ∨ ContainsFreeSubgroup2 H
end SubgroupsCAT0Tits.Paper
namespace SubgroupsCAT0Tits
theorem theorem_2_1 : Paper.Theorem_2_1_Stmt := by sorry
theorem theorem_3_1_part1 : Paper.Theorem_3_1_Part1_Stmt := by sorry
theorem theorem_3_1_part2 : Paper.Theorem_3_1_Part2_Stmt := by sorry
end SubgroupsCAT0Tits
