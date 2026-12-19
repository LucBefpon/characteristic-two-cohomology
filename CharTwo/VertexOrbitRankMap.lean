import CharTwo.OrbitPullback

/-!
# Tangent evaluations on functions along an orbit

At a field point y, an infinitesimal group action gives a derivation
into the residue field. We keep the values on all functions to allow
comparison with derivations on the function field.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} (Y : G.AlgebraAction R) (y : R →ₐ[K] K)

def orbitDifferential : G.lie →ₗ[K] Module.Dual K R where
  toFun i := y.toLinearMap.comp (Y.rep.action i.val)
  map_add' i j := by
    change y.toLinearMap.comp (Y.rep.action (i.val + j.val)) = _
    rw [map_add,LinearMap.comp_add]
  map_smul' c i := by
    change y.toLinearMap.comp (Y.rep.action (c • i.val)) = _
    rw [map_smul,LinearMap.comp_smul]
    rfl

theorem orbitDifferential_apply (i : G.lie) (x : R) :
    Y.orbitDifferential y i x = y (Y.rep.action i.val x) := rfl

theorem orbitDifferential_mul (i : G.lie) (x z : R) :
    Y.orbitDifferential y i (x*z) =
      y x * Y.orbitDifferential y i z + y z * Y.orbitDifferential y i x := by
  simp only [orbitDifferential_apply,Y.lie_product,map_add,map_mul]

theorem orbitDifferential_inverse (i : G.lie) (x : R) :
    Y.orbitDifferential y i x = i.val.lin (G.σ (Y.orbitAt y x)) := by
  rw [Y.orbitAt_coefficient,Representation.coeff_eval]
  rfl

end
end CharTwo.AffineGroup.AlgebraAction
