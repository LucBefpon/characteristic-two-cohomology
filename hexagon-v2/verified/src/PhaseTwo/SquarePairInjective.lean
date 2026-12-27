import PhaseTwo.SquarePairRelative
import PhaseTwo.SquarePairDomains

/-! # The two semilinear maps and the two generic projections are injective -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {R : Type} [CommRing R] [Algebra K R]

theorem forward_injective : Function.Injective (forward red) := by
  let := (domains red).2
  intro a b h
  have e := congrArg (backward red) h
  rw [backward_forward,backward_forward,show (4 : ℕ) = 2*2 from rfl,pow_mul,pow_mul] at e
  exact sq_injective K (sq_injective K e)

theorem backward_injective : Function.Injective (backward red) := by
  let := (domains red).1
  intro a b h
  have e := congrArg (forward red) h
  rw [forward_backward,forward_backward,show (4 : ℕ) = 2*2 from rfl,pow_mul,pow_mul] at e
  exact sq_injective K (sq_injective K e)

variable {red} {x : G.Cone →ₐ[K] R} {y : G.Involutions →ₐ[K] R}

theorem Paired.injective_iff (h : Paired red x y) : Function.Injective x ↔ Function.Injective y := by
  constructor
  · intro hx a b e
    apply forward_injective red
    apply hx
    rw [h.forward_eq,h.forward_eq,e]
  intro hy a b e
  apply backward_injective red
  apply hy
  rw [h.backward_eq,h.backward_eq,e]

end
end PhaseTwo.SquarePair
