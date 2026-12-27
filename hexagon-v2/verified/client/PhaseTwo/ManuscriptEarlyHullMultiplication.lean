import PhaseTwo.ManuscriptEarlyHullConvolution
import PhaseTwo.ManuscriptEarlyHullTensorProduct

/-! # The multiplicative natural inclusion of Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

open AddMonoidAlgebra
variable {B : Type} [CommRing B] [Algebra K B] {X : G.AlgebraAction B}

def rowOne (d : F.Data) (X : G.AlgebraAction B) : Row d X.rep 0 :=
  pure ⟨0,d.height_zero⟩ ⟨1,d.nabla_one⟩
    ⟨1,⟨Submodule.mem_top,by rw [height_zero]; exact d.W_one X⟩,d.weight_one X⟩

theorem evaluate_one (d : F.Data) (X : G.AlgebraAction B) (g : G.Point K) :
    evaluate d X 0 g (rowOne d X) = 1 := by
  rw [rowOne,pure,evaluate_pure]
  change single (0 : F.P) ((1 : K) • (1 : B)) = 1
  rw [one_smul]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

/-- Lemma 3.1. Multiplication on quotient classes is computed using any
representatives. `product_pure` specifies the product on the right, and
`product_add` and `add_product` extend it to arbitrary sums. -/
theorem lemma3_1_multiplicative (x : d.W X.rep m) (y : d.W X.rep n) :
    inclusion red d X.rep (m+n) ((Prev d X.rep (m+n)).mkQ (d.Wprod X x y)) =
      product (inclusion red d X.rep m ((Prev d X.rep m).mkQ x))
        (inclusion red d X.rep n ((Prev d X.rep n).mkQ y)) := by
  apply evaluate_ext red
  intro g
  rw [evaluate_product,inclusion_mk,inclusion_mk,inclusion_mk]
  exact orbit_mul red g x y

theorem lemma3_1_unit (d : F.Data) (X : G.AlgebraAction B) :
    inclusion red d X.rep 0 ((Prev d X.rep 0).mkQ ⟨1,d.W_one X⟩) = rowOne d X := by
  apply evaluate_ext red
  intro g
  rw [inclusion_mk,evaluate_one]
  exact orbit_unit red d X g

end
end PhaseTwo.Manuscript.Hull
