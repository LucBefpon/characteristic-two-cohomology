import PhaseTwo.OrbitGroundFaceTransfer
import PhaseTwo.OrbitGroundFaceHeight

/-! # The canonical Tate grading and the relative height filtration on group forms -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 185000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
variable [CharP K 2] [Algebra.FiniteType K A]
open OrbitField
variable {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)


def groupHeight : Increasing K g.ring := half (height red g.representation)

theorem groupHeight_eq : groupHeight g = height (twist_red red) g.twist :=
  (twist_height red g.factor).symm

def groupActions : InducedActions (groupHeight g) g.representation g.twist :=
  heightActions red g.factor

def groupPolynomial (q : ℕ) : Submodule K g.ring :=
  (ABReview.tatePiece red q).map g.fromTate.toLinearMap

def groupDegree (q : ℕ) : Submodule K (groupHeight g).Gr :=
  symbols (groupHeight g) (groupPolynomial g q)

theorem groupPolynomial_lift (q : ℕ) (z : g.ring) :
    z ∈ groupPolynomial g q ↔ ∃ a ∈ G.FirstExtq q, g.fromExt a = z := by
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,⟨a,ha,rfl⟩,rfl⟩

theorem equiv_polynomial (q : ℕ) (z : f.cone.ring) :
    f.equiv z ∈ groupPolynomial f.group q ↔ z ∈ f.cone.polynomial q := by
  rw [groupPolynomial_lift,f.cone.polynomial_lift]
  exact exists_congr fun a => and_congr_right fun _ => by
    rw [← f.equiv_apply,f.equiv.injective.eq_iff]

theorem form_forward :
    (coneHeight f.cone).Preserves (groupHeight f.group) f.equiv.toAlgHom :=
  preserves red f.rational.forward

theorem form_inverse :
    (groupHeight f.group).Preserves (coneHeight f.cone) f.equiv.symm.toAlgHom :=
  preserves red f.rational.backward

theorem equiv_height (m : ℤ) (z : f.cone.ring) :
    f.equiv z ∈ (groupHeight f.group).space m ↔ z ∈ (coneHeight f.cone).space m := by
  refine ⟨fun hz => ?_,form_forward f m _⟩
  rw [← f.equiv.symm_apply_apply z]
  exact form_inverse f m _ hz

def formGr : (coneHeight f.cone).Gr ≃ₐ[K] (groupHeight f.group).Gr :=
  Increasing.grEquiv (form_forward f) (form_inverse f)

theorem formGr_term (m : ℤ) (z : (coneHeight f.cone).space m) :
    formGr f ((coneHeight f.cone).term m z) =
      (groupHeight f.group).term m ⟨f.equiv z.val,form_forward f m _ z.property⟩ :=
  Increasing.grEquiv_term (form_forward f) (form_inverse f) m z

theorem formGr_grade (m : ℤ) (z : (coneHeight f.cone).Gr) :
    formGr f z ∈ (groupHeight f.group).grade m ↔ z ∈ (coneHeight f.cone).grade m :=
  Increasing.grEquiv_grade (form_forward f) (form_inverse f) m z

theorem formGr_degree (q : ℕ) (z : (coneHeight f.cone).Gr) :
    formGr f z ∈ groupDegree f.group q ↔ z ∈ coneDegree f.cone q :=
  symbols_equiv (form_forward f) (form_inverse f) (equiv_polynomial f q) z

end
end PhaseTwo.OrbitGroundFace
