import PhaseTwo.OrbitFieldForm
import CharTwo.BarFunctorInvariants

/-! # Comparison of the quotient action and its geometric presentation -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hx : FieldTest.Compatible h X Y)
variable {D : Type} [CommRing D] [Algebra L D] {Z : (G.extendField L).AlgebraAction D}
    {I : Ideal B} {π : C →ₐ[L] D}

namespace Presentation
variable (w : Presentation X Y j I Z π)

theorem point : FieldTest.Compatible w.scalar_quotient w.action Z := by
  intro R _ _ _ _ p g
  apply AlgHom.ext
  intro x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
  have e : (w.scalar_quotient.point p).comp (restriction K I) =
      w.scalar.point (p.comp π) := rfl
  change ((Z.point p g).comp π) (j b) =
    ((w.action.point (w.scalar_quotient.point p) (G.restrictPoint L R g)).comp
      (restriction K I)) b
  rw [w.equiv,w.equivariant,e,← w.compatible]
  rfl

theorem invariant_extends [CharP K 2] :
    Scalar.Extends K L (BarFunctor.firstMap w.scalar_quotient w.action Z w.point) :=
  BarFunctor.first_extends w.scalar_quotient w.action Z w.point

theorem action_unique (W : G.AlgebraAction (B ⧸ I)) (he : X.Equivariant W (restriction K I)) :
    W.ρ = w.action.ρ := by
  apply AlgHom.ext
  intro x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
  rw [equivariant_iff.mp he,equivariant_iff.mp w.equivariant]

end Presentation

open Orbit

theorem map_kernel {q : C →ₐ[L] L} {z : D →ₐ[L] L} (m : Model Y q Z z π) :
    RingHom.ker π.toRingHom = ideal Y q := by
  have e : (Z.orbitAt z).comp π = Y.orbitAt q := by
    unfold orbitAt
    rw [m.equiv]
    congr 1
    apply AlgHom.ext
    intro b
    exact congrArg (algebraMap L (L ⊗[K] A)) (m.base b)
  ext c
  change π c = 0 ↔ Y.orbitAt q c = 0
  rw [← e,AlgHom.comp_apply,map_eq_zero_iff _ m.inj]

include hx in
theorem from_model {q : C →ₐ[L] L} {z : D →ₐ[L] L} (m : Model Y q Z z π)
    (e : I.map j = ideal Y q) : Presentation X Y j I Z π :=
  ⟨h,hx,m.onto,m.equiv,e.trans (map_kernel m).symm⟩

variable {p : B →ₐ[K] K} {q : C →ₐ[L] L}
    (hp : ∀ b, q (j b) = algebraMap K L (p b))

include hx hp in
theorem from_rational :
    Presentation X Y j (ideal X p) (action Y q) (res Y q) :=
  from_model h hx (model Y q) (ideal_map h hx hp)

end
end PhaseTwo.OrbitField
