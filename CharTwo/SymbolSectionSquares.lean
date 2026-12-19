import CharTwo.SymbolSectionExtension
import CharTwo.Squares

/-!
# Descent of relative squares through a principal cover

If the values of global functions all belong to the relative square
subalgebra, then so does the value of every section. An ideal of
squared multipliers avoids any requirement of normality or a fraction
field in this argument.
-/
namespace CharTwo.Symbol.SectionPull
open Vertex.Cover
noncomputable section
set_option autoImplicit false

variable {K R A ι : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
  [CommRing A] [Algebra K A] [Fintype ι] [DecidableEq ι]

def squareMultipliers (K : Type) [Field K] [CharP K 2] [Algebra K A] (x : A) : Ideal A where
  carrier := {b | x * b^2 ∈ squares K A}
  zero_mem' := by
    change x * (0:A)^2 ∈ squares K A
    rw [zero_pow (show 2 ≠ 0 by decide),mul_zero]
    exact Subalgebra.zero_mem _
  add_mem' := by
    intro a b ha hb
    change x * (a+b)^2 ∈ squares K A
    rw [AffineGroup.add_sq K,mul_add]
    exact (squares K A).add_mem ha hb
  smul_mem' := by
    intro a b hb
    change x * (a*b)^2 ∈ squares K A
    rw [mul_pow,mul_left_comm]
    exact (squares K A).mul_mem (sq_mem K a) hb

theorem pull_squares (r : ι → R) (f : R →ₐ[K] A) (cover : Ideal.span (Set.range (f ∘ r)) = ⊤)
    (hsq : ∀ a, f a ∈ squares K A) (y : sections r) : pull r f cover y ∈ squares K A := by
  let x := pull r f cover y
  have ht : squareMultipliers K x = ⊤ := by
    apply ideal_top r f cover
    intro i
    obtain ⟨n,b,h⟩ := clear r y i
    have he : x * f (r i ^ n) = f b := value_mul r f cover y h
    refine ⟨n,?_⟩
    change x * (f (r i)^n)^2 ∈ squares K A
    rw [← map_pow,sq,← mul_assoc,he]
    exact (squares K A).mul_mem (hsq _) (hsq _)
  have h : x * (1:A)^2 ∈ squares K A := (squareMultipliers K x).eq_top_iff_one.mp ht
  rwa [one_pow,mul_one] at h

end
end CharTwo.Symbol.SectionPull
