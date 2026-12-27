import CharTwo.Linearization

/-!
# Restriction of fixed functions is infinitesimally invariant

At an involution x the two contributions to the infinitesimal change
of a fixed function under conjugation agree, since (xg)⁻¹ = g⁻¹x.
They therefore cancel in characteristic two. The test point x is the
universal involution of the reduced scheme.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] (G : AffineGroup K A)

/-- Infinitesimal cancellation, valid at any involution over any algebra. -/
theorem slope_at_involution (p : G.Point B) (hp : p ^ 2 = 1) (v : G.lie)
    {a : A} (ha : G.σ a = a) :
    G.slope v (((G.input B)⁻¹ * G.leftPoint p.eval * G.input B).eval a) = 0 := by
  let x := G.leftPoint p.eval
  let g := G.input B
  have hx : x⁻¹ = x := by
    have h : x ^ 2 = 1 := by
      change Point.extend (includeLeft (S := K) (B := A)) p ^ 2 = 1
      rw [← map_pow, hp, map_one]
    rw [sq] at h
    exact inv_eq_of_mul_eq_one_right h
  have he : (g⁻¹ * x).eval a = (x * g).eval a := by
    rw [← show (x * g)⁻¹ = g⁻¹ * x by rw [mul_inv_rev, hx], Point.inv_eval, ha]
  have ht : Point.extend (G.atOne B) (g⁻¹ * x) = p := by
    rw [map_mul, map_inv, show Point.extend (G.atOne B) g = 1 from G.atOne_input,
        inv_one, one_mul]
    exact G.atOne_left p.eval
  have h' : (G.slope v).comp (x*g).eval.toLinearMap =
      G.conv p.eval.toLinearMap ((G.slope v).comp g.eval.toLinearMap) := by
    rw [slope_point, show Point.extend (G.atOne B) x = p from G.atOne_left p.eval,
      show (G.slope v).comp x.eval.toLinearMap = 0 from G.slope_left _ _,
      conv_zero_left, add_zero]
  change ((G.slope v).comp (g⁻¹ * x * g).eval.toLinearMap) a = 0
  rw [slope_point, ht, show Point.extend (G.atOne B) g = 1 from G.atOne_input,
      conv_one, ← h', LinearMap.add_apply]
  change G.slope v ((x*g).eval a) + G.slope v ((g⁻¹*x).eval a) = _
  rw [he, twice K]

variable [Algebra.FiniteType K A] (s : G.Smooth)

theorem involution_coact (a : A) :
    (G.involutionAction s).ρ (Inversion.restrict G.σ a) =
      ((G.input G.Involutions)⁻¹ * G.leftPoint G.universalI.eval * G.input G.Involutions).eval a := by
  rw [← AlgebraAction.point_universal, ← AlgHom.comp_apply, G.involution_point]
  rfl

theorem involution_fixed_deriv (v : G.lie) {a : A} (ha : G.σ a = a) :
    (G.involutionAction s).deriv v (Inversion.restrict G.σ a) = 0 := by
  change G.slope v ((G.involutionAction s).ρ (Inversion.restrict G.σ a)) = 0
  rw [G.involution_coact]
  exact G.slope_at_involution _ G.universalI_sq v ha

/-- Inclusion in the first-kernel invariants in Theorem A, group side. -/
theorem evalT_invariant (b : G.T) : G.evalT b ∈ (G.involutionAction s).firstInvariants := by
  obtain ⟨a, rfl⟩ := Symbol.cls_surjective _ b
  rw [AlgebraAction.first_deriv]
  exact fun v => G.involution_fixed_deriv s v a.property

def evalTFirst : G.T →ₐ[K] (G.involutionAction s).firstInvariants :=
  G.evalT.codRestrict _ (G.evalT_invariant s)

theorem evalT_coeffs (b : G.T) (u : G.Involutions →ₗ[K] K) :
    Representation.coeff (G.involutionAction s).rep u (G.evalT b) ∈ squares K A :=
  ((G.involutionAction s).fixed_coeffs s _).mp (G.evalT_invariant s b) u

end
end CharTwo.AffineGroup
