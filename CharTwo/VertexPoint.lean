import CharTwo.VertexRadical
import Mathlib.RingTheory.Localization.Ideal

/-!
# Local cohomology rings at points of the restricted nullcone

The localization is taken in the cohomology algebra, before quotienting
by the nilradical. A rational zero of the differential gives a character
of this algebra and hence a maximal ideal.
-/

noncomputable section
namespace CharTwo.Vertex

open MvPolynomial
set_option autoImplicit false

variable {ι K : Type} [Field K] {D : Differential K (Poly ι K)}
    {x : ι → K} (hx : ZeroOf D x)

/-- Evaluation of cohomology at a point where the vector field vanishes. -/
def pointEval (hx : ZeroOf D x) : D.H →ₐ[K] K :=
  D.descend (aeval x) hx.annihilates

@[simp] theorem pointEval_cls (z : D.cycles) : pointEval hx (D.cls z) = aeval x z.val := rfl

theorem pointEval_surjective : Function.Surjective (pointEval hx) :=
  fun c => ⟨algebraMap K D.H c, (pointEval hx).commutes c⟩

def pointIdeal (hx : ZeroOf D x) : Ideal D.H := RingHom.ker (pointEval hx)

instance pointIdeal_maximal : (pointIdeal hx).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (pointEval_surjective hx)

instance pointIdeal_prime : (pointIdeal hx).IsPrime := Ideal.IsMaximal.isPrime (α := D.H) (pointIdeal_maximal hx)

theorem mem_pointIdeal (a : D.H) : a ∈ pointIdeal hx ↔ pointEval hx a = 0 := Iff.rfl

/-- The local ring of `Spec D.H` at a rational zero of the vector field. -/
abbrev PointLocal (hx : ZeroOf D x) := Localization.AtPrime (R := D.H) (pointIdeal hx)

@[simp] theorem pointEval_squareClass [CharP K 2] (i : ι) :
    pointEval hx (squareClass D i) = x i ^ 2 := by
  rw [squareClass,pointEval_cls]
  change aeval x ((X i : Poly ι K) ^ 2) = _
  rw [map_pow,aeval_X]

end CharTwo.Vertex
