import PhaseTwo.OrbitFieldGradedLocalFirstFields
import PhaseTwo.OrbitFieldChainBase
import CharTwo.ScalarEquiv

/-! # The image of relative Frobenius on the tangent algebra under scalar extension -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open OrbitFieldChain

def squareIncl (K L A : Type) [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A] :
    squares K A →+* squares L (L ⊗[K] A) where
  toFun a := ⟨(1:L) ⊗ₜ[K] a.val,incl_squares L a.property⟩
  map_zero' := Subtype.ext (map_zero (Scalar.incl K L A))
  map_one' := Subtype.ext (map_one (Scalar.incl K L A))
  map_add' a b := Subtype.ext (map_add (Scalar.incl K L A) a.val b.val)
  map_mul' a b := Subtype.ext (map_mul (Scalar.incl K L A) a.val b.val)

theorem squares_span (K A : Type) [Field K] [CommRing A] [Algebra K A] :
    (squares K A).toSubmodule = Submodule.span K (Set.range (fun x : A => x^2)) := by
  let M : Submonoid A := {
    carrier := Set.range (fun x : A => x^2)
    one_mem' := ⟨1,one_pow _⟩
    mul_mem' := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a*b,mul_pow _ _ _⟩ }
  change (Algebra.adjoin K (M : Set A)).toSubmodule = _
  rw [Algebra.adjoin_eq_span,M.closure_eq]
  rfl

variable [CharP K 2]

theorem square_part (u : L →ₗ[K] K) {z : L ⊗[K] A} (hz : z ∈ squares L (L ⊗[K] A))
    (c : L) : (Scalar.Extends.original K L A).part u (c • z) ∈ squares K A := by
  change z ∈ (squares L (L ⊗[K] A)).toSubmodule at hz
  rw [squares_span] at hz
  induction hz using Submodule.span_induction generalizing c with
  | mem a ha =>
    obtain ⟨x,rfl⟩ := ha
    change (Scalar.Extends.original K L A).part u (c • x^2) ∈ squares K A
    obtain ⟨s,hs⟩ := Scalar.tensor_sum K L x
    rw [← hs,sum_sq K,Finset.smul_sum,map_sum]
    apply Subalgebra.sum_mem
    intro i _
    rw [Algebra.TensorProduct.tmul_pow,← Scalar.smul_one,smul_smul]
    change (Scalar.Extends.original K L A).part u
      (_ • (Scalar.incl K L A) _) ∈ squares K A
    rw [Scalar.Extends.part_smul]
    exact (squares K A).smul_mem (sq_mem K _) _
  | zero => rw [smul_zero,map_zero]; exact (squares K A).zero_mem
  | add x y _ _ hx hy =>
    rw [smul_add,map_add]
    exact (squares K A).add_mem (hx c) (hy c)
  | smul d _ _ hx => rw [smul_smul]; exact hx _

theorem square_extends : Scalar.Extends K L (squareIncl K L A) := by
  apply (Scalar.Extends.original K L A).subalgebra
    (squares K A).val (squares L (L ⊗[K] A)).val
    Subtype.val_injective Subtype.val_injective (fun _ => rfl)
  intro u d
  have ht := square_part u d.property 1
  rw [one_smul] at ht
  exact ⟨⟨_,ht⟩,rfl⟩

end
end PhaseTwo.OrbitFieldGradedLocal
