import CharTwo.ScalarDescent
import PhaseTwo.OrbitFieldSplitFinite

/-! # Separability and coefficients in the squares of a basis -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Linear independence of the squares of a ground basis. The argument
needs no spanning assumption on those squares. -/
def SquareIndependent (K E : Type) [Field K] [Field E] [Algebra K E] : Prop :=
  LinearIndependent K (fun i => (Scalar.basis K E i)^2)

theorem square_independent (K E : Type) [Field K] [Field E] [Algebra K E]
    [CharP K 2] [Algebra.IsSeparable K E] : SquareIndependent K E := by
  exact square_family (Scalar.basis K E).linearIndependent

theorem SquareIndependent.coordinates (h : SquareIndependent K E) (i : Scalar.Idx K E) :
    ∃ u : E →ₗ[K] K, u ((Scalar.basis K E i)^2) = 1 ∧
      ∀ k, k ≠ i → u ((Scalar.basis K E k)^2) = 0 := by
  unfold SquareIndependent at h
  obtain ⟨g,hg⟩ := LinearMap.exists_extend h.repr
  have hg' (k : Scalar.Idx K E) :
      g ((Scalar.basis K E k)^2) = Finsupp.single k 1 := by
    let v := fun j => (Scalar.basis K E j)^2
    let z : Submodule.span K (Set.range v) := ⟨v k,Submodule.subset_span ⟨k,rfl⟩⟩
    exact (LinearMap.congr_fun hg z).trans (h.repr_eq_single k z rfl)
  refine ⟨(Finsupp.lapply i).comp g,?_,?_⟩
  · change g _ i = _
    rw [hg',Finsupp.single_eq_same]
  intro k hk
  change g _ i = _
  rw [hg',Finsupp.single_eq_of_ne hk.symm]

variable {B D : Type} [CommRing B] [Algebra K B] [CommRing D] [Algebra E D]
    {j : B →+* D}

theorem SquareIndependent.sum_mem (h : SquareIndependent K E)
    (w : Scalar.Extends K E j) (I : Ideal B)
    (s : Finset (Scalar.Idx K E)) (v : Scalar.Idx K E → B)
    (hs : (∑ k ∈ s, (Scalar.basis K E k)^2 • j (v k)) ∈ I.map j)
    {i : Scalar.Idx K E} (hi : i ∈ s) : v i ∈ I := by
  obtain ⟨u,hu,hu'⟩ := h.coordinates i
  have hm := w.part_mem u hs
  rw [map_sum,Finset.sum_eq_single_of_mem i hi,w.part_smul,hu,one_smul] at hm
  · exact hm
  intro k _ hk
  rw [w.part_smul,hu' k hk,zero_smul]
end
end PhaseTwo.OrbitFieldSplit
