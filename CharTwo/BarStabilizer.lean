import CharTwo.BarStabilizerSmooth

/-!
# Rank and smoothness of the orbit stabilizer

This is the stabilizer argument for `inputs/source/orbits.tex`,
Proposition `prop:degrees`. The stabilizer is the actual unreduced
scheme defined by `AlgebraAction.schemeStabilizer`.

* `BarStabilizerDescent` gives `OrbitRow.fraction_of_reduced`.
  If the stabilizer is reduced, all right invariants of its reduction
  descend rationally along the orbit map. Combined with the separate
  `OrbitRow.field_equal_iff` theorem this forces defect zero.
* `BarStabilizerDirections` uses the square-field degree from
  `DegreeFrobenius` to find at most D regular generators over squares
  in the function field, where D is the Krull dimension.
* `BarStabilizerChart` clears denominators on a nonempty principal open
  and proves a tangent detection result for arbitrary coefficient spaces.
* `BarStabilizerDifferential` transports this test to the dense orbit and
  proves that all coordinate values occur at full rank.
* `BarStabilizerLift` treats differences of lifts and the converse operation
  of adding a tangent vector with coefficients in a square-zero ideal.
* `BarStabilizerMotion` realizes the required corrections by actual group
  points over the test algebra.
* `BarStabilizerSmooth` proves `AlgebraAction.smooth_of_full_rank` and
  `OrbitRow.smooth_of_full_rank` by lifting every stabilizer point through
  every square-zero surjection.

The geometric argument does not require a quotient by that scheme to
have been constructed.
-/

namespace CharTwo.AffineGroup.AlgebraAction
open CharTwo.Stabilizer
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [IsDomain B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {y : B →ₐ[K] K} {D : ℕ}

/-- The differential of a dense orbit has rank at most the dimension
of its closure, even when the orbit map is inseparable. -/
theorem orbit_rank_bound
    (dense : ∀ b, (∀ g : G.Point K, g.eval (X.orbitAt y b) = 0) → b = 0)
    (hd : ringKrullDim B = D) :
    Module.finrank K (LinearMap.range (X.orbitDifferential y)) ≤ D := by
  obtain ⟨s, x, hs, hx⟩ := tangent_test_of_dense dense hd
  have hw : ∀ d ∈ LinearMap.range (X.orbitDifferential y), Tangent y d := by
    rintro d ⟨v, rfl⟩
    exact X.orbitDifferential_mul y v
  have hr := LinearMap.finrank_le_finrank_of_injective (hx.injective _ hw)
  rw [Module.finrank_pi] at hr
  exact hr.trans hs

end
end CharTwo.AffineGroup.AlgebraAction
