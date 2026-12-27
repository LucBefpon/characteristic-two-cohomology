import PhaseTwo.GaloisProjectionFixed
import PhaseTwo.HeightTower
import PhaseTwo.SquarePairTest
import CharTwo.ScalarDescent

/-! # Descent of square roots through a Galois splitting field with a test embedding -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open SquarePair GaloisProjection GaloisAction

/-- A root is already defined over K if its image under an embedding into
a geometrically reduced algebra is defined over K. -/
theorem root_image (x : A →ₐ[K] B) (hx : Function.Injective x)
    [CharP L 2] [IsReduced (L ⊗[K] B)] {a : A} {b : B} (he : x a = b^2)
    {z : L ⊗[K] A} (hz : z^2 = (1:L) ⊗ₜ[K] a) : ∃ c : A, c^2 = a := by
  let f : L ⊗[K] A →ₐ[L] L ⊗[K] B := Algebra.TensorProduct.map (AlgHom.id L L) x
  have hr : f z = (1:L) ⊗ₜ[K] b := by
    apply sq_injective L
    rw [← map_pow,hz]
    change ((1:L) ⊗ₜ[K] x a) = _
    rw [he,Algebra.TensorProduct.tmul_pow,one_pow]
  obtain ⟨c,hc⟩ := (Scalar.Extends.original K L A).range_descend
    (Scalar.Extends.original K L B) x f (fun _ => rfl) (c := b) hr
  exact ⟨c,hx (by rw [map_pow,hc,he])⟩

variable [CharP K 2] {E C : Type} [Field E] [Algebra K E] [IsGalois K E]
    [CommRing C] [Algebra E C] {i : A →+* C}

theorem root_galois [IsReduced C] (w : Scalar.Extends K E i)
    {a : A} {b : C} (hb : b^2 = i a) : ∃ c : A, c^2 = a := by
  let z := w.equiv.symm b
  have hz : z^2 = (1:E) ⊗ₜ[K] a := w.equiv.injective
    (by rw [map_pow,w.equiv.apply_symm_apply,hb,w.equiv_one])
  have ht : IsReduced (E ⊗[K] A) := isReduced_of_injective w.equiv w.equiv.injective
  have hf (σ : E ≃ₐ[K] E) : σ.toLinearMap.rTensor A z = z := by
    rw [tensor_permute]
    let := charP_of_injective_algebraMap (algebraMap K E).injective 2
    apply sq_injective E
    rw [← map_pow,hz,permute_tmul,map_one]
  have h := fixed_one z hf
  refine ⟨CharTwo.slice (coefficient K E) z,w.injective ?_⟩
  rw [map_pow,← w.equiv_one,h,w.equiv.apply_symm_apply,hb]

variable [Algebra E L] [IsScalarTower K E L] [CharP L 2] [IsReduced C]
    {D : Type} [CommRing D] [Algebra E D]

/-- A geometric root which becomes rational in one reduced model after
Galois splitting already lies in the original coordinate ring. -/
theorem root_split (w : Scalar.Extends K E i) (x : C →ₐ[E] D) (hx : Function.Injective x)
    [IsReduced (L ⊗[E] D)] {a : A} {b : D} (he : x (i a) = b^2)
    {z : L ⊗[K] A} (hz : z^2 = (1:L) ⊗ₜ[K] a) : ∃ c : A, c^2 = a := by
  let r := HeightField.compare w (Scalar.Extends.original K L A)
  have hz' : (r.symm z)^2 = (1:L) ⊗ₜ[E] i a := by
    apply r.injective
    rw [map_pow,r.apply_symm_apply,hz,HeightField.compare_ground,one_smul]
    rfl
  obtain ⟨c,hc⟩ := root_image x hx he hz'
  exact root_galois w hc

end
end PhaseTwo.OrbitFieldGradedLocal
