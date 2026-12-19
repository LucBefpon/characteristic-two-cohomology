import CharTwo.ScalarExtension
import CharTwo.ScalarLocalTensor

/-!
# Geometric reducedness from a dense family of points

Keeping the field coefficients in a tensor square is essential over an
imperfect field. Vanishing of each transferred evaluation in that square
can be tested locally. It then implies vanishing of every coefficient of
the original tensor by density over the smaller field.
-/
namespace CharTwo.Scalar
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L C : Type} [Field K] [Field L] [Algebra K L] [CommRing C] [Algebra K C]
    {ι : Type*} (p : ι → C →ₐ[K] L) (hd : ∀ x : C, (∀ i, p i x = 0) → x = 0)
include hd

theorem tensor_density {z : L ⊗[K] C}
    (hz : ∀ i, Algebra.TensorProduct.map (AlgHom.id L L) (p i) z = 0) : z = 0 := by
  let h := Extends.original K L C
  let k := Extends.original K L L
  have he (u : L →ₗ[K] K) : h.part u z = 0 := by
    refine hd _ fun i => ?_
    let e := Algebra.TensorProduct.map (AlgHom.id L L) (p i)
    have hn := h.part_natural k (p i) e (fun x => by
      change Algebra.TensorProduct.map (AlgHom.id L L) (p i) ((1 : L) ⊗ₜ[K] x) =
        (1 : L) ⊗ₜ[K] p i x
      rw [Algebra.TensorProduct.map_tmul,map_one]) u z
    rw [← hn,show e z = 0 from hz i,map_zero]
  obtain ⟨s,hs⟩ := h.expand z
  rw [← hs]
  exact Finset.sum_eq_zero fun _ _ => by rw [he,map_zero,smul_zero]

theorem reduced_of_dense [Normal K L]
    (hf : ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra L R] [Algebra K R]
      [IsScalarTower K L R] (g : L →ₐ[K] R),
      (∀ c, g c - algebraMap L R c ∈ nilradical R) → ∀ i, Factors g (p i)) :
    IsReduced (L ⊗[K] C) := by
  constructor
  intro z hz
  exact tensor_density p hd fun i => kill_tensor (p i) (fun R _ _ _ _ _ g h => hf R g h i) hz

end
end CharTwo.Scalar
