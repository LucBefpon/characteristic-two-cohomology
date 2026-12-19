import CharTwo.VertexStageColimit
import CharTwo.VertexStageDimension
import CharTwo.VertexStageSpecialize

/-!
# Scheme-level diagram of ordinary Ext, graded subspaces and colimit
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ}
    {X : G.AlgebraAction R} {h : Graded U X} (L : Internal U) (hd : G.separating)
    (Y : Tower h)

structure Diagram (L : Internal U) (hd : G.separating) (Y : Tower h) : Prop where
  finite : ∀ m n, Module.Finite K (All U m n)
  finite_degree : ∀ m n j, Module.Finite K (Degree U m n j)
  semilinear : ∀ m n,
    (X.rep.tensor (Y.ordinary m n) hd).TestMap (Y.ordinary m n) (Tower.scalar U m n)
  scalar_test : ∀ m n (S : Type) [CommRing S] [Algebra K S] (g : G.Point S)
      (r : S ⊗[K] R) (v : S ⊗[K] All U m n),
    (Y.ordinary m n).onTest S g (extendedScalar K R S (All U m n) r v) =
      extendedScalar K R S (All U m n) (X.rep.onTest S g r) ((Y.ordinary m n).onTest S g v)
  pullback : ∀ {m k} (e : m ≤ k) n,
    (Y.ordinary m n).TestMap (Y.ordinary k n) (allTransition U e n)
  restriction : ∀ m n j,
    (Y.degree m n j).TestMap (Y.ordinary m n) (forget U m n j).range.subtype
  comparison : ∀ m n j,
    (Y.piece m n j).TestMap (Y.degree m n j) (ordinaryEquiv L m n j).toLinearMap
  transition : ∀ {m k} (e : m ≤ k) n j,
    (Y.degree m n j).TestMap (Y.degree k n j) (degreeMap U e n j)
  evaluation : ∀ m n j,
    (Y.degree m n j).TestMap (Y.cohomology n j) (degreeInclusion L m n j)
  universal : ∀ n j {W : Type} [AddCommGroup W] [Module K W] (V : G.Representation W)
      (f : ∀ m, Degree U m n j →ₗ[K] W),
    (∀ m, (Y.degree m n j).TestMap V (f m)) →
    (∀ {m k} (e : m ≤ k) x, f k (degreeMap U e n j x) = f m x) →
    ∃! a : LocalCohomology U n j →ₗ[K] W,
      (Y.cohomology n j).TestMap V a ∧ ∀ m, a.comp (degreeInclusion L m n j) = f m

theorem diagram [CharP K 2] [IsNoetherianRing R] [Module.Finite K (U.space 0)] :
    Diagram L hd Y where
  finite := ordinary_finite L
  finite_degree := degree_finite L
  semilinear := Y.semilinear hd
  scalar_test := Y.scalar_test hd
  pullback := Y.ordinary_transition hd
  restriction := Y.degree_subtype hd
  comparison := Y.piece_degree hd L
  transition := Y.degree_transition hd
  evaluation := Y.degree_inclusion hd L
  universal _ _ _ _ _ V := Y.universal L hd V

end
end CharTwo.Canonical.Stage
