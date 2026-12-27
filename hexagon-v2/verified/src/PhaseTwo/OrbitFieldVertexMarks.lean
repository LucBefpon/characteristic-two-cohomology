import PhaseTwo.OrbitFieldHomogeneous
import PhaseTwo.SpanAll
import PhaseTwo.KernelFieldLie
import PhaseTwo.OrbitFieldDerivation

/-! # The two vertex marks of a ground form -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open CharTwo.AffineGroup.OrbitRank

def lieRestrict (I : Ideal G.Cone) : G.Q →ₐ[K] G.Cone ⧸ I :=
  (Presentation.restriction K I).comp G.polyD.restrict

def groupRestrict (J : Ideal G.Involutions) : A →ₐ[K] G.Involutions ⧸ J :=
  (Presentation.restriction K J).comp (Inversion.restrict G.σ)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem group_onto (J : Ideal G.Involutions) : Function.Surjective (groupRestrict J) :=
  (Ideal.Quotient.mkₐ_surjective K J).comp (Inversion.restrict_surjective G.σ)

theorem lie_onto (I : Ideal G.Cone) : Function.Surjective (lieRestrict I) :=
  (Ideal.Quotient.mkₐ_surjective K I).comp G.polyD.restrict_surjective

theorem ConeForm.base_poly (p : G.Q) :
    c.presentation.base (lieRestrict I p) =
      Span.lieRestrict x (G.scalarQ L red.smooth p) := rfl

theorem GroupForm.base_coord (a : A) :
    g.presentation.base (groupRestrict J a) =
      Span.groupRestrict (red.extendField L) x (Scalar.incl K L A a) :=
  congrArg (groupRes (red.extendField L) x) (G.scalarI_restrict L a)

omit [IsAlgClosed L] in
theorem scalar_origin (red : G.Reductive) (L : Type) [Field L] [Algebra K L] [CharP L 2]
    (p : G.Q) : (G.extendField L).model.atVector 0 (G.scalarQ L red.smooth p) =
      algebraMap K L (G.model.atVector 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change (G.extendField L).model.atVector 0 (G.scalarQ L red.smooth (algebraMap K G.Q c)) =
      algebraMap K L (G.model.atVector 0 (algebraMap K G.Q c))
    rw [(G.scalarQ_extends L red.smooth).scalar,AlgHom.commutes,AlgHom.commutes]
    rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,G.scalarQ_X,(G.extendField L).linearJet_apply,
        (G.extendField L).model.atVector_linear,map_zero,mul_zero,map_mul,
        ← G.linearJet_coordLift,G.linearJet_apply,G.model.atVector_linear,map_zero,mul_zero,map_zero]

def ConeForm.origin : G.Cone ⧸ I →ₐ[K] K :=
  AlgHom.liftOfSurjective (lieRestrict I) (lie_onto I) (G.model.atVector 0) (by
    intro p hp
    change lieRestrict I p = 0 at hp
    change G.model.atVector 0 p = 0
    apply (algebraMap K L).injective
    rw [← scalar_origin red L,← Span.lieOrigin_apply (red.extendField L) x,
      ← c.base_poly,hp,map_zero,map_zero,map_zero])

def GroupForm.identity : G.Involutions ⧸ J →ₐ[K] K :=
  AlgHom.liftOfSurjective (groupRestrict J) (group_onto J) G.ε (by
    intro a ha
    change groupRestrict J a = 0 at ha
    change G.ε a = 0
    apply (algebraMap K L).injective
    rw [← G.extendField_ε,← Span.groupOne_apply (red.extendField L) x,
      ← Scalar.incl_apply,← g.base_coord,ha,map_zero,map_zero,map_zero])

theorem ConeForm.origin_apply (p : G.Q) : c.origin (lieRestrict I p) = G.model.atVector 0 p :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem GroupForm.identity_apply (a : A) : g.identity (groupRestrict J a) = G.ε a :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem ConeForm.origin_base (a : G.Cone ⧸ I) :
    Span.lieOrigin (red.extendField L) x (c.presentation.base a) = algebraMap K L (c.origin a) := by
  obtain ⟨p,rfl⟩ := lie_onto I a
  rw [c.base_poly,Span.lieOrigin_apply,scalar_origin red L,c.origin_apply]

theorem GroupForm.identity_base (a : G.Involutions ⧸ J) :
    Span.groupOne (red.extendField L) x (g.presentation.base a) =
      algebraMap K L (g.identity a) := by
  obtain ⟨b,rfl⟩ := group_onto J a
  rw [g.base_coord,Span.groupOne_apply,g.identity_apply]
  exact G.extendField_ε L b

end
end PhaseTwo.OrbitField
