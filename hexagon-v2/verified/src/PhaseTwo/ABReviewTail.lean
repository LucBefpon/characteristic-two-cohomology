import PhaseTwo.ABReviewSymbol

/-! # Strictness for homomorphisms of graded cohomology algebras -/

namespace PhaseTwo.ABReview
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.Extension.ConstantRees CharTwo.Symbol
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CharP K 2]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {ι : L.Hom G}


def Graded (f : G.FirstExt →ₐ[K] L.FirstExt) : Prop :=
  ∀ q, ∀ a ∈ G.FirstExtq q, f a ∈ L.FirstExtq q

theorem Graded.proj {f : G.FirstExt →ₐ[K] L.FirstExt} (hf : Graded f)
    (j : ℕ) (x : G.FirstExt) :
    L.extInternal.proj (j : ℤ) (f x) = f (G.extInternal.proj (j : ℤ) x) := by
  obtain ⟨S,hS⟩ := extInternal_decompose_nat x
  rw [← hS,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hq : f (G.extInternal.proj (q : ℤ) x) ∈ L.extGrading.space (q : ℤ) := by
    simpa [AffineGroup.extGrading,AffineGroup.extDegree_nat] using
      (hf q _ (extInternal_proj_mem_FirstExtq q x))
  rw [L.extInternal.on_pure hq _, G.extInternal.on_pure (G.extInternal.homogeneous _ _) _]
  split
  · rfl
  · exact (map_zero f).symm

theorem Graded.filtered {f : G.FirstExt →ₐ[K] L.FirstExt} (hf : Graded f)
    {q : ℕ} {x : G.FirstExt} (hx : x ∈ extTail G q) : f x ∈ extTail L q := by
  intro j hj
  rw [hf.proj, hx j hj, map_zero]

/-- A map that preserves each cohomological degree is strict, even when
its kernel and cokernel are both nonzero. -/
theorem Graded.strict {f : G.FirstExt →ₐ[K] L.FirstExt} (hf : Graded f)
    {q : ℕ} (x : G.FirstExt) (hx : f x ∈ extTail L q) :
    ∃ y ∈ extTail G q, f y = f x := by
  obtain ⟨S,hS⟩ := extInternal_decompose_nat x
  refine ⟨∑ k ∈ S, if q ≤ k then G.extInternal.proj (k : ℤ) x else 0,?_,?_⟩
  · intro j hj
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    split
    · rw [G.extInternal.on_pure (G.extInternal.homogeneous _ _) _,ite_eq_right (by omega)]
    · exact map_zero _
  conv_rhs => rw [← hS]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  split
  · rfl
  · rw [map_zero,← hf.proj,hx k (by omega)]

theorem graded_of_over (redL : L.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {f : G.FirstExt →ₐ[K] L.FirstExt} (hf : L.extAction.Over G.extAction ι f) : Graded f :=
  ((theoremA_levi redL redG ι hι).2.2.2.2.2 f hf).1


end
end PhaseTwo.ABReview
