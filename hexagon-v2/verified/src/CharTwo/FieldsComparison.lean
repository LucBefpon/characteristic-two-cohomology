import CharTwo.DerivedScalarAction

/-!
# Scalar compatibility of Theorem A

All three squares concern arbitrary extensions of characteristic-two
fields. The conjugation identities are tensor equalities. No smoothness
is needed for these identities or for scalar extension on normalized
cycles and graded self-Ext.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped TensorProduct
open AffineGroup Bar.Resolution
attribute [local instance] AffineGroup.finite_first AffineGroup.finite_dist

namespace AffineGroup

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

structure ScalarComparison : Prop where
  cycle : ∀ (c : L) (z : Bar.cycles K G.Aug),
    G.extendExt L (c ⊗ₜ[K] homotopyClass G.aug (liftCycles G.aug z)) =
      c • homotopyClass (G.extendField L).aug
        (liftCycles (G.extendField L).aug (G.scalarBarCycles L z))
  graded : ∀ q, ((G.FirstExtq q).baseChange L).map (G.extendExt L).toLinearMap =
    (G.extendField L).FirstExtq q
  filtered : ∀ q, (G.orderAt q).map (G.scalarT L) = (G.extendField L).orderAt q
  ext_action : ∀ x, (G.extendField L).extAction.ρ (G.scalarExt L x) =
    (G.scalarExt_extends L).coactionMap A (G.extAction.ρ x)
  tate_action : ∀ x, (G.extendField L).tateAction.ρ (G.scalarT L x) =
    (G.scalarT_extends L).coactionMap A (G.tateAction.ρ x)
  diagrams : ∀ (h : G.Reductive) (e : G.DerivedMaps h.smooth)
    (d : (G.extendField L).DerivedMaps (h.extendField L).smooth), TensorComparisons L h e d

theorem scalarComparison : G.ScalarComparison L :=
  ⟨G.extendExt_cycle L,G.extendExt_degree L,fun q => G.scalarT_F L q.toNat,
    G.scalarExt_coaction L,G.scalarT_coaction L,fun h => tensorComparisons L h⟩

end AffineGroup

structure ScalarCompatibility : Prop where
  reduced : ∀ (K : Type) [Field K] [CharP K 2] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A), G.Reductive →
    ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R],
    IsReduced (R ⊗[K] G.Cone) ∧ IsReduced (R ⊗[K] G.Involutions)
  base_change : ∀ (K : Type) [Field K] [CharP K 2] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    [CharP L 2], G.ScalarComparison L
  natural : ∀ (K : Type) [Field K] [CharP K 2] {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {J : AffineGroup K B} (f : G.Hom J)
    (L : Type) [Field L] [Algebra K L] [CharP L 2],
    (f.scalarExtension L).pullExt.comp (J.extendExt L).toAlgHom =
      (G.extendExt L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullExt)

theorem scalarCompatibility : ScalarCompatibility where
  reduced := by
    intro K _ _ A _ _ _ G h R _ _ _
    exact Geometric.reductions h
  base_change := by
    intro K _ _ A _ _ _ G L _ _ _
    exact G.scalarComparison L
  natural := by
    intro K _ _ A B _ _ _ _ _ _ G J f L _ _ _
    exact f.extendExt_natural L

end
end CharTwo

#print axioms CharTwo.scalarCompatibility

