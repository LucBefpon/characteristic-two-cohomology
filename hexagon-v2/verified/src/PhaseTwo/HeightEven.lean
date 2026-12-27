import PhaseTwo.HeightTwistField

/-! # No odd height jumps for actions factoring through relative Frobenius -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {X : G.AlgebraAction R}

open Relative
variable [CharP K 2] [Algebra.FiniteType K A]

variable {U : G.frobeniusTwist.AlgebraAction R}

theorem even_closed [IsAlgClosed K] (red : G.Reductive)
    (hu : X.Over U G.relativeFrobenius (AlgHom.id K R)) (m : ℤ) :
    (height red X).space (2*m+1) = (height red X).space (2*m) := by
  obtain ⟨F⟩ := flag_existence K _ red
  obtain ⟨d⟩ := F.data_exists red
  rw [height_closed red _ d,height_closed red _ d]
  refine le_antisymm (d.W_maximal X.rep ((d.split X.rep).level_stable _) ?_)
    (d.W_mono X.rep (by omega))
  intro i x hx hw hn
  have hb := d.W_weight X.rep hx hw hn
  obtain ⟨j,rfl⟩ := d.even_weight X red.smooth (factors hu red.smooth) hw hn
  rw [d.height_add] at hb ⊢
  omega

theorem even_height (red : G.Reductive)
    (hu : X.Over U G.relativeFrobenius (AlgHom.id K R)) (m : ℤ) :
    (height red X).space (2*m+1) = (height red X).space (2*m) := by
  let L := AlgebraicClosure K
  apply extend_injective (Scalar.Extends.original K L R)
  rw [height_scalar _ (action_scalar L X),height_scalar _ (action_scalar L X)]
  exact even_closed (red.extendField L) (scalar_factor L red.smooth hu) m

theorem through_twist (red : G.Reductive)
    (hu : X.Over U G.relativeFrobenius (AlgHom.id K R)) (m : ℤ) :
    (height red X).space m = (height (twist_red red) U).space (m / 2) := by
  rw [twist_height red hu,half_space]
  rcases show m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 by omega with h|h
  · exact congrArg (height red X).space h
  exact (congrArg (height red X).space h).trans (even_height red hu (m / 2))

end
end PhaseTwo.HeightField
