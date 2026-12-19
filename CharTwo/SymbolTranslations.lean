import CharTwo.Morphisms

/-! # Left translation on the coordinate algebra of an affine group -/
namespace CharTwo.AffineGroup.Arc
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

/-- Left translation of functions by a rational point. -/
def leftPull (g : G.Point K) : A →ₐ[K] A := ((base A g)⁻¹ * G.generic).eval

theorem leftPull_mul (g h : G.Point K) :
    leftPull (g*h) = (leftPull g).comp (leftPull h) := by
  change ((base A (g*h))⁻¹ * G.generic).eval =
    (Point.extend (leftPull g) ((base A h)⁻¹ * G.generic)).eval
  rw [map_mul, map_inv, extend_base, base_mul, mul_inv_rev, mul_assoc]
  rfl

theorem leftPull_one : leftPull (1 : G.Point K) = AlgHom.id K A := by
  rw [leftPull, base_one, inv_one, one_mul]
  rfl

end
end CharTwo.AffineGroup.Arc
