import PhaseTwo.OrbitModel
import CharTwo.VertexInducedAction

/-! # Orbit-closure coordinate algebras without density of ground-field points -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open Orbit
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable (X : G.AlgebraAction B) (p : B →ₐ[K] K)

theorem orbit_equivariant : X.Equivariant G.leftRegular (X.orbitAt p) := by
  intro R _ _ q g
  let y : G.Point R := ⟨q⟩
  change (G.leftRegular.point y.eval g).comp (X.orbitAt p) = X.point (y.eval.comp (X.orbitAt p)) g
  rw [G.leftRegular_point,X.orbitAt_comp,X.orbitAt_comp,mul_inv_rev,inv_inv,X.point_mul]

theorem action_exists :
    ∃ W : G.AlgebraAction (Closed X p), X.Equivariant W (res X p) := by
  apply AlgebraAction.exists_of_surjective _ _ (res_surj X p)
  intro u b h
  apply (res_zero X p _).mpr
  rw [← Equivariant.on_rep (orbit_equivariant X p),(res_zero X p b).mp h,map_zero]

def action : G.AlgebraAction (Closed X p) := (action_exists X p).choose

theorem equivariant : X.Equivariant (action X p) (res X p) :=
  (action_exists X p).choose_spec

theorem compare :
    ((action X p).orbitAt (Orbit.point X p)).comp (res X p) = X.orbitAt p := by
  unfold orbitAt
  rw [equivariant X p]
  rfl

theorem model :
    Model X p (action X p) (Orbit.point X p) (res X p) := by
  refine ⟨res_surj X p,equivariant X p,point_res X p,?_⟩
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨b,rfl⟩ := res_surj X p c
  rw [← AlgHom.comp_apply,compare] at hc
  exact (res_zero X p _).mpr hc

theorem action_unique (W : G.AlgebraAction (Closed X p)) (he : X.Equivariant W (res X p)) :
    W.ρ = (action X p).ρ := by
  apply AlgHom.ext
  intro x
  obtain ⟨b,rfl⟩ := res_surj X p x
  rw [equivariant_iff.mp he,equivariant_iff.mp (equivariant X p)]

theorem domain [IsDomain A] : IsDomain (Closed X p) :=
  Function.Injective.isDomain _ (model X p).inj

end
end PhaseTwo.OrbitField
