import PhaseTwo.OrbitFieldSplitMap
import CharTwo.LocalUniversal

/-! # Scalar extension preserves reducedness and commutes with radicals -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {R B U D : Type} [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing U] [Algebra E U] [CommRing D] [Algebra E D]
    {i : R →+* U} {j : B →+* D}

variable [CharP K 2]

theorem SquareIndependent.radical (h : SquareIndependent K E)
    (w : Scalar.Extends K E j) {I : Ideal B} (hi : I.IsRadical) : (I.map j).IsRadical := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  let f := Local.squareHom (twice K (1:B))
  let g := Local.squareHom (twice E (1:D))
  have hf : I.comap f = I := by
    ext x
    change x^2 ∈ I ↔ x ∈ I
    exact ⟨fun hx => hi ⟨2,hx⟩,fun hx => by rw [sq]; exact I.mul_mem_left _ hx⟩
  have he := h.map_comap w w f g (fun x => (map_pow j x 2).symm) (fun _ => rfl) I
  rw [hf] at he
  apply (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).mpr
  intro x hx
  exact he.ge (show x ∈ (I.map j).comap g from hx)

theorem SquareIndependent.map_radical (h : SquareIndependent K E)
    (w : Scalar.Extends K E j) (I : Ideal B) : I.radical.map j = (I.map j).radical := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    rintro b ⟨n,hn⟩
    exact ⟨n,by rw [← map_pow]; exact Ideal.mem_map_of_mem j hn⟩
  exact (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical)).trans
    (h.radical w I.radical_isRadical)

theorem SquareIndependent.reduced (h : SquareIndependent K E)
    (w : Scalar.Extends K E j) [IsReduced B] : IsReduced D := by
  have hr : (⊥ : Ideal B).IsRadical := by
    rintro b ⟨n,hn⟩
    exact IsNilpotent.eq_zero ⟨n,hn⟩
  have ht := h.radical w hr
  rw [Ideal.map_bot] at ht
  exact ⟨fun _ hx => ht hx⟩

theorem SquareIndependent.tensor (h : SquareIndependent K E)
    (B : Type) [CommRing B] [Algebra K B] [IsReduced B] : IsReduced (E ⊗[K] B) :=
  h.reduced (Scalar.Extends.original K E B)

theorem SquareIndependent.swap (h : SquareIndependent K E)
    (L A : Type) [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [IsReduced (L ⊗[K] A)] : IsReduced (L ⊗[K] (E ⊗[K] A)) := by
  let := h.tensor (L ⊗[K] A)
  exact isReduced_of_injective _ (Algebra.TensorProduct.leftComm K L E A).injective
end
end PhaseTwo.OrbitFieldSplit
