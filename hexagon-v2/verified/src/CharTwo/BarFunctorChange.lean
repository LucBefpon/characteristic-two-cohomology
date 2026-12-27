import CharTwo.BarFunctorDegree

/-!
# Tensor extension of all three comparisons in arbitrary coordinates

Take any identification with the extended affine group. The comparison
maps in these coordinates intertwine with the original ones after
tensoring. This includes every allowed choice of comparison maps.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Symbol

variable {K A D : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} (L : Type) [Field L] [Algebra K L]
    [CommRing D] [Algebra L D] {X : AffineGroup L D}
    (i : X.Isomorphism (G.extendField L))

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [Algebra.FiniteType L D]
    (h : G.Reductive) (k : X.Reductive)

def cone : L ⊗[K] (G.coneAction h.smooth).firstInvariants ≃ₐ[L]
    (X.coneAction k.smooth).firstInvariants :=
  (h.coneFirst_extends L).equiv.trans (i.cone k.smooth (h.extendField L).smooth)

def involution : L ⊗[K] (G.involutionAction h.smooth).firstInvariants ≃ₐ[L]
    (X.involutionAction k.smooth).firstInvariants :=
  (h.involutionFirst_extends L).equiv.trans (i.involution k.smooth (h.extendField L).smooth)

structure TensorChange (e : G.DerivedMaps h.smooth) (d : X.DerivedMaps k.smooth) : Prop where
  cup : ∀ x, d.cup (ext L i x) =
    cone L i h k (Algebra.TensorProduct.map (AlgHom.id L L) e.cup.toAlgHom x)
  tate : ∀ x, d.tate (tate L i x) =
    involution L i h k (Algebra.TensorProduct.map (AlgHom.id L L) e.tate.toAlgHom x)
  symbol : ∀ x, d.symbol (graded L i x) =
    ext L i (Algebra.TensorProduct.map (AlgHom.id L L) e.symbol.toAlgHom x)
  filtration : ∀ q, (G.orderAt q).map (i.tate.toAlgHom.toRingHom.comp (G.scalarT L)) = X.orderAt q
  associated : ∀ q, ((grade K G.F q).baseChange L).map (graded L i).toLinearMap = grade L X.F q
  degree : ∀ q, ((G.FirstExtq q).baseChange L).map (ext L i).toLinearMap = X.FirstExtq q

theorem tensorChange (e : G.DerivedMaps h.smooth) (d : X.DerivedMaps k.smooth) :
    TensorChange L i h k e d := by
  have t := tensorComparisons L h e (h.extendField L).maps
  have c := i.change k (h.extendField L) d (h.extendField L).maps
  refine ⟨?_,?_,?_,filtered L i,associated L i,degree L i⟩
  · intro x
    exact (c.cup ((G.extendExt L) x)).trans
      (congrArg (i.cone k.smooth (h.extendField L).smooth) (DFunLike.congr_fun t.cup x))
  · intro x
    exact (c.tate ((G.extendT L) x)).trans
      (congrArg (i.involution k.smooth (h.extendField L).smooth) (DFunLike.congr_fun t.tate x))
  · intro x
    exact (c.symbol ((G.extendGrT L) x)).trans
      (congrArg i.cohomology (DFunLike.congr_fun t.symbol x))

end
end CharTwo.BarFunctor
