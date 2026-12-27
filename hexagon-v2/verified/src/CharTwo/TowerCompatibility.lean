import CharTwo.TowerMaps
import CharTwo.TowerLoci
import CharTwo.TowerBar
import CharTwo.TowerTensor

/-!
# Theorem A is compatible with towers of fields

The two-step and direct extensions commute through the actual
reassociation of the tensor product. This applies to all five terms
of the three diagrams, to both reduced coordinate algebras and to
the polynomial cochains, even if the Lie bases used over the three
fields are unrelated.
-/
namespace CharTwo
noncomputable section
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Scalar
variable {K L M R S T U : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra K R] [Algebra L S] [Algebra M T] [Algebra M U]
    {p : R →+* S} {q : S →+* T} {r : R →+* U}

/-- Compatibility on all tensors, using the canonical associativity
map and the indicated pullback between the two target algebras. -/
def Compatible (hp : Extends K L p) (hq : Extends L M q) (hr : Extends K M r)
    (e : T ≃ₐ[M] U) : Prop :=
  e.toAlgHom.comp (hq.equiv.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id M M) hp.equiv.toAlgHom)) =
    hr.equiv.toAlgHom.comp (cancelBaseChange K L M M R).toAlgHom

end Scalar

namespace AffineGroup
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {J : AffineGroup K B}

namespace Isomorphism
variable (i : G.Isomorphism J)

def onInvolutions : J.Involutions ≃ₐ[K] G.Involutions :=
  AlgEquiv.ofAlgHom i.hom.pullI i.inv.pullI
    (by rw [← Hom.pullI_comp,i.left,Hom.pullI_id])
    (by rw [← Hom.pullI_comp,i.right,Hom.pullI_id])

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B] [CharP K 2]

def onCone : J.Cone ≃ₐ[K] G.Cone :=
  AlgEquiv.ofAlgHom i.hom.pullN i.inv.pullN
    (by rw [← Hom.pullN_comp,i.left,Hom.pullN_id])
    (by rw [← Hom.pullN_comp,i.right,Hom.pullN_id])

def onPolynomial : J.Q ≃ₐ[K] G.Q :=
  AlgEquiv.ofAlgHom i.hom.pullQ i.inv.pullQ
    (by rw [← Hom.pullQ_comp,i.left,Hom.pullQ_id])
    (by rw [← Hom.pullQ_comp,i.right,Hom.pullQ_id])

end Isomorphism

variable (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [CharP K 2] [CharP L 2] [CharP M 2]
    [Algebra.FiniteType K A]
open Scalar

structure TowerCompatibility (h : G.Reductive) : Prop where
  involutions : Compatible (h.involutions_extend L)
    ((h.extendField L).involutions_extend M) (h.involutions_extend M)
    ((G.towerIso L M).onInvolutions)
  cone : Compatible (h.cone_extends L)
    ((h.extendField L).cone_extends M) (h.cone_extends M)
    ((G.towerIso L M).onCone)
  cochains : Compatible (G.scalarQ_extends L h.smooth)
    ((G.extendField L).scalarQ_extends M (h.extendField L).smooth) (G.scalarQ_extends M h.smooth)
    ((G.towerIso L M).onPolynomial)
  tate : Compatible (G.scalarT_extends L)
    ((G.extendField L).scalarT_extends M) (G.scalarT_extends M)
    ((G.towerIso L M).tate)
  graded : Compatible (G.scalarGrT_extends L)
    ((G.extendField L).scalarGrT_extends M) (G.scalarGrT_extends M)
    ((G.towerIso L M).graded)
  cohomology : Compatible (G.scalarExt_extends L)
    ((G.extendField L).scalarExt_extends M) (G.scalarExt_extends M)
    ((G.towerIso L M).cohomology)
  infinitesimal : Compatible (h.coneFirst_extends L)
    ((h.extendField L).coneFirst_extends M) (h.coneFirst_extends M)
    ((G.towerIso L M).cone (h.extendField M).smooth ((h.extendField L).extendField M).smooth)
  fixed : Compatible (h.involutionFirst_extends L)
    ((h.extendField L).involutionFirst_extends M) (h.involutionFirst_extends M)
    ((G.towerIso L M).involution (h.extendField M).smooth ((h.extendField L).extendField M).smooth)

theorem Reductive.towerCompatibility (h : G.Reductive) : TowerCompatibility L M h where
  involutions := Extends.tower (h.involutions_extend L)
    ((h.extendField L).involutions_extend M) (h.involutions_extend M)
    ((G.towerIso L M).onInvolutions) (G.tower_involutions L M)
  cone := Extends.tower (h.cone_extends L)
    ((h.extendField L).cone_extends M) (h.cone_extends M)
    ((G.towerIso L M).onCone) (G.tower_cone L M h.smooth)
  cochains := Extends.tower (G.scalarQ_extends L h.smooth)
    ((G.extendField L).scalarQ_extends M (h.extendField L).smooth) (G.scalarQ_extends M h.smooth)
    ((G.towerIso L M).onPolynomial) (G.tower_polynomial L M h.smooth)
  tate := Extends.tower (G.scalarT_extends L)
    ((G.extendField L).scalarT_extends M) (G.scalarT_extends M)
    ((G.towerIso L M).tate) (G.tower_tate L M)
  graded := Extends.tower (G.scalarGrT_extends L)
    ((G.extendField L).scalarGrT_extends M) (G.scalarGrT_extends M)
    ((G.towerIso L M).graded) (G.tower_graded L M)
  cohomology := Extends.tower (G.scalarExt_extends L)
    ((G.extendField L).scalarExt_extends M) (G.scalarExt_extends M)
    ((G.towerIso L M).cohomology) (h.tower_ext L M)
  infinitesimal := Extends.tower (h.coneFirst_extends L)
    ((h.extendField L).coneFirst_extends M) (h.coneFirst_extends M)
    ((G.towerIso L M).cone (h.extendField M).smooth ((h.extendField L).extendField M).smooth) (h.tower_coneFirst L M)
  fixed := Extends.tower (h.involutionFirst_extends L)
    ((h.extendField L).involutionFirst_extends M) (h.involutionFirst_extends M)
    ((G.towerIso L M).involution (h.extendField M).smooth ((h.extendField L).extendField M).smooth) (h.tower_involutionFirst L M)

end AffineGroup
end
end CharTwo

#print axioms CharTwo.AffineGroup.Reductive.towerCompatibility
#print axioms CharTwo.AffineGroup.tower_natural
#print axioms CharTwo.AffineGroup.tower_ext_direct
#print axioms CharTwo.AffineGroup.tower_first
#print axioms CharTwo.AffineGroup.tower_bar

