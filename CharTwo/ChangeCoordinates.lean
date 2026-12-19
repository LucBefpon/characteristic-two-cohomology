import CharTwo.GroupFunctorReductive
import CharTwo.ComparisonActions

/-!
# Changing the representing algebra

All vertical maps in the three naturality squares become algebra
equivalences for a change of coordinates. The filtration and gradings
are preserved in both directions, including all integer orders.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Symbol

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

namespace AffineGroup

structure Isomorphism (G : AffineGroup K A) (J : AffineGroup K B) where
  hom : G.Hom J
  inv : J.Hom G
  left : inv.comp hom = Hom.id G
  right : hom.comp inv = Hom.id J

namespace Isomorphism
variable {G : AffineGroup K A} {J : AffineGroup K B} (i : G.Isomorphism J)

def coordinates : B ≃ₐ[K] A :=
  AlgEquiv.ofAlgHom i.hom.pull i.inv.pull (congrArg Hom.pull i.left) (congrArg Hom.pull i.right)

def tate : J.T ≃ₐ[K] G.T :=
  AlgEquiv.ofAlgHom i.hom.pullT i.inv.pullT
    (by rw [← Hom.pullT_comp,i.left,Hom.pullT_id])
    (by rw [← Hom.pullT_comp,i.right,Hom.pullT_id])

def graded : J.GrT ≃ₐ[K] G.GrT :=
  AlgEquiv.ofAlgHom i.hom.pullGrT i.inv.pullGrT
    (by rw [← Hom.pullGrT_comp,i.left,Hom.pullGrT_id])
    (by rw [← Hom.pullGrT_comp,i.right,Hom.pullGrT_id])

theorem tate_filtered (q : ℤ) (x : J.T) : i.tate x ∈ G.orderAt q ↔ x ∈ J.orderAt q := by
  refine ⟨fun h => ?_,fun h => i.hom.pullT_mem h⟩
  rw [← i.tate.symm_apply_apply x]
  exact i.inv.pullT_mem h

theorem graded_degree (q : ℕ) (x : J.GrT) :
    i.graded x ∈ grade K G.F q ↔ x ∈ grade K J.F q := by
  refine ⟨fun h => ?_,fun h => i.hom.pullGrT_graded h⟩
  rw [← i.graded.symm_apply_apply x]
  exact i.inv.pullGrT_graded h

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

def cohomology : J.FirstExt ≃ₐ[K] G.FirstExt :=
  AlgEquiv.ofAlgHom i.hom.pullExt i.inv.pullExt
    (by rw [← Hom.pullExt_comp,i.left,Hom.pullExt_id])
    (by rw [← Hom.pullExt_comp,i.right,Hom.pullExt_id])

theorem cohomology_degree (q : ℕ) (x : J.FirstExt) :
    i.cohomology x ∈ G.FirstExtq q ↔ x ∈ J.FirstExtq q := by
  refine ⟨fun h => ?_,fun h => i.hom.pullExt_degree h⟩
  rw [← i.cohomology.symm_apply_apply x]
  exact i.inv.pullExt_degree h

variable (s : G.Smooth) (t : J.Smooth)

def cone : (J.coneAction t).firstInvariants ≃ₐ[K] (G.coneAction s).firstInvariants :=
  AlgEquiv.ofAlgHom (i.hom.pullNFirst s t) (i.inv.pullNFirst t s)
    (by rw [← Hom.pullNFirst_comp s t s,i.left,Hom.pullNFirst_id])
    (by rw [← Hom.pullNFirst_comp t s t,i.right,Hom.pullNFirst_id])

def involution : (J.involutionAction t).firstInvariants ≃ₐ[K] (G.involutionAction s).firstInvariants :=
  AlgEquiv.ofAlgHom (i.hom.pullIFirst s t) (i.inv.pullIFirst t s)
    (by rw [← Hom.pullIFirst_comp s t s,i.left,Hom.pullIFirst_id])
    (by rw [← Hom.pullIFirst_comp t s t,i.right,Hom.pullIFirst_id])

structure Change {s : G.Smooth} {t : J.Smooth} (e : G.DerivedMaps s) (d : J.DerivedMaps t) : Prop where
  cup : ∀ x, e.cup (i.cohomology x) = i.cone s t (d.cup x)
  tate : ∀ x, e.tate (i.tate x) = i.involution s t (d.tate x)
  symbol : ∀ x, e.symbol (i.graded x) = i.cohomology (d.symbol x)
  filtration : ∀ q x, i.tate x ∈ G.orderAt q ↔ x ∈ J.orderAt q
  associated : ∀ q x, i.graded x ∈ grade K G.F q ↔ x ∈ grade K J.F q
  degree : ∀ q x, i.cohomology x ∈ G.FirstExtq q ↔ x ∈ J.FirstExtq q

theorem change (h : G.Reductive) (k : J.Reductive) (e : G.DerivedMaps h.smooth)
    (d : J.DerivedMaps k.smooth) : i.Change e d :=
  let n := derivedNatural h k i.hom e d
  ⟨n.cup,n.tate,n.symbol,i.tate_filtered,i.graded_degree,i.cohomology_degree⟩

end Isomorphism
end AffineGroup

namespace GroupFunctor.Coordinates

variable {F : GroupFunctor K} (P : F.Coordinates A) (Q : F.Coordinates B)

theorem inverse_changes :
    (Q.induced P (Hom.id F)).comp (P.induced Q (Hom.id F)) = AffineGroup.Hom.id P.groupScheme := by
  rw [←P.induced_comp]
  exact P.induced_id

def change : P.groupScheme.Isomorphism Q.groupScheme where
  hom := P.induced Q (Hom.id F)
  inv := Q.induced P (Hom.id F)
  left := P.inverse_changes Q
  right := Q.inverse_changes P

theorem change_points {R : Type} [CommRing R] [Algebra K R] (p : P.groupScheme.Point R) :
    Q.points R ((P.change Q).hom.point p) = P.points R p := P.induced_point Q (Hom.id F) p

end GroupFunctor.Coordinates
end
end CharTwo

#print axioms CharTwo.AffineGroup.Isomorphism.change
#print axioms CharTwo.GroupFunctor.Coordinates.change

