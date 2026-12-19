import CharTwo.BarFunctorScalar
import CharTwo.FieldsComparison

/-!
# Pullback commutes with field extension on all comparison algebras

Every entry uses the canonical tensor-product identification. For the
two invariant rings the map is the restriction of the scalar extension
on the ambient reduced coordinate ring.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Symbol Frontier.Tate

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {J : AffineGroup K B} (f : G.Hom J)
    (L : Type) [Field L] [Algebra K L]

theorem pullT_tensor :
    (f.scalarExtension L).pullT.comp (J.extendT L).toAlgHom =
      (G.extendT L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullT) :=
  (J.scalarT_extends L).square (G.scalarT_extends L) _ _ (pullT_scalar f L)

theorem pullGrT_tensor :
    (f.scalarExtension L).pullGrT.comp (J.extendGrT L).toAlgHom =
      (G.extendGrT L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullGrT) :=
  (J.scalarGrT_extends L).square (G.scalarGrT_extends L) _ _ (pullGrT_scalar f L)

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (h : G.Reductive) (k : J.Reductive)

theorem pullQ_tensor (s : G.Smooth) (t : J.Smooth) :
    (f.scalarExtension L).pullQ.comp (J.scalarQ_extends L t).equiv.toAlgHom =
      (G.scalarQ_extends L s).equiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) f.pullQ) :=
  (J.scalarQ_extends L t).square (G.scalarQ_extends L s) _ _ (pullQ_scalar f L s t)

theorem pullNFirst_scalar (x : (J.coneAction k.smooth).firstInvariants) :
    (f.scalarExtension L).pullNFirst (h.extendField L).smooth (k.extendField L).smooth
      (k.scalarConeFirst L x) = h.scalarConeFirst L (f.pullNFirst h.smooth k.smooth x) :=
  Subtype.ext (pullN_scalar f L h.smooth k.smooth x.val)

theorem pullIFirst_scalar (x : (J.involutionAction k.smooth).firstInvariants) :
    (f.scalarExtension L).pullIFirst (h.extendField L).smooth (k.extendField L).smooth
      (k.scalarIFirst L x) = h.scalarIFirst L (f.pullIFirst h.smooth k.smooth x) :=
  Subtype.ext (pullI_scalar f L x.val)

/-- Commuting pullback squares for the five algebras of Theorem A
and the two ambient reduced coordinate rings. -/
structure ScalarNaturality : Prop where
  ext : (f.scalarExtension L).pullExt.comp (J.extendExt L).toAlgHom =
    (G.extendExt L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullExt)
  tate : (f.scalarExtension L).pullT.comp (J.extendT L).toAlgHom =
    (G.extendT L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullT)
  graded : (f.scalarExtension L).pullGrT.comp (J.extendGrT L).toAlgHom =
    (G.extendGrT L).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullGrT)
  cone : (f.scalarExtension L).pullN.comp (k.cone_extends L).equiv.toAlgHom =
    (h.cone_extends L).equiv.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullN)
  involutions : (f.scalarExtension L).pullI.comp (k.involutions_extend L).equiv.toAlgHom =
    (h.involutions_extend L).equiv.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) f.pullI)
  cone_first : ((f.scalarExtension L).pullNFirst (h.extendField L).smooth (k.extendField L).smooth).comp
    (k.coneFirst_extends L).equiv.toAlgHom = (h.coneFirst_extends L).equiv.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id L L) (f.pullNFirst h.smooth k.smooth))
  involution_first :
    ((f.scalarExtension L).pullIFirst (h.extendField L).smooth (k.extendField L).smooth).comp
      (k.involutionFirst_extends L).equiv.toAlgHom = (h.involutionFirst_extends L).equiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) (f.pullIFirst h.smooth k.smooth))

theorem scalarNaturality : ScalarNaturality f L h k where
  ext := f.extendExt_natural L
  tate := pullT_tensor f L
  graded := pullGrT_tensor f L
  cone := (k.cone_extends L).square (h.cone_extends L) _ _ (pullN_scalar f L h.smooth k.smooth)
  involutions := (k.involutions_extend L).square (h.involutions_extend L) _ _ (pullI_scalar f L)
  cone_first := (k.coneFirst_extends L).square (h.coneFirst_extends L) _ _ (pullNFirst_scalar f L h k)
  involution_first := (k.involutionFirst_extends L).square (h.involutionFirst_extends L) _ _
    (pullIFirst_scalar f L h k)

end
end CharTwo.BarFunctor
