import PhaseTwo.SquareFieldUniversal

/-! # A finite square test for any semilinear coordinate map -/
namespace PhaseTwo.SquareField
noncomputable section
open CharTwo CharTwo.Extension.TangentAndRees
set_option autoImplicit false
set_option maxHeartbeats 790000
variable {K : Type} [Field K] [CharP K 2]
variable {B R : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
variable (f : B →+* R) (hf : ∀ c : K, f (algebraMap K B c) = algebraMap K R c ^ 2)

def rootable : Subalgebra K B where
  carrier := {b | ∃ u, u^2 = f b}
  one_mem' := ⟨1,by simp⟩
  zero_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x*y,by rw [mul_pow,hx,hy,map_mul]⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [AffineGroup.add_sq K,hx,hy,map_add]⟩
  algebraMap_mem' c := ⟨_,(hf c).symm⟩

include hf in
theorem on_generators {s : Set B} (hs : Algebra.adjoin K s = ⊤) :
    (∀ b : B, ∃ u, u^2 = f b) ↔ ∀ b ∈ s, ∃ u, u^2 = f b := by
  refine ⟨fun h b _ => h b,fun h b => ?_⟩
  have ht : Algebra.adjoin K s ≤ rootable f hf := Algebra.adjoin_le h
  rw [hs] at ht
  exact ht (Algebra.mem_top : b ∈ (⊤ : Subalgebra K B))

variable (K B : Type) [Field K] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

def generators : Finset B := (Algebra.FiniteType.out (R := K) (A := B)).choose

theorem generated_top : Algebra.adjoin K (generators K B : Set B) = ⊤ :=
  (Algebra.FiniteType.out (R := K) (A := B)).choose_spec

end
end PhaseTwo.SquareField
