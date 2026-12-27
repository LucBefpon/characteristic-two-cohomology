import CharTwo.ActionLaws

/-!
# Coefficient operators on products

A coefficient of a product of two rational vectors can be expressed by
finitely many products of coefficients of the vectors. The same expansion
can be used in two different algebras, even for an infinite-dimensional
coordinate ring. This lets one transport bilinear operations on subquotients.
-/
namespace CharTwo
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B C M ι : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [AddCommGroup M] [Module K M]

namespace Bar.FiniteGroup

theorem slices_finite (b : Module.Basis ι K A) (t : M ⊗[K] A) :
    ∃ s : Finset ι, ∀ S : Finset ι, s ⊆ S →
      ∑ i ∈ S, slice (b.coord i) t ⊗ₜ[K] b i = t := by
  classical
  induction t using TensorProduct.inductionOn with
  | add t u ht hu =>
    obtain ⟨s, hs⟩ := ht
    obtain ⟨r, hr⟩ := hu
    refine ⟨s ∪ r, fun S h => ?_⟩
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib,
      hs S (Finset.subset_union_left.trans h), hr S (Finset.subset_union_right.trans h)]
  | tmul x a =>
    refine ⟨(b.repr a).support, fun S h => ?_⟩
    have he := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h _ (by
      intro i _; exact zero_smul K _)] at he
    simp only [slice_simple, Module.Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, he]

theorem slice_mul_simple (u : A →ₗ[K] K) (x : B) (a : A) (t : B ⊗[K] A) :
    slice u ((x ⊗ₜ[K] a) * t) = x * slice (u.comp (LinearMap.mulLeft K a)) t := by
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => rw [mul_add, map_add, ht, hr, map_add, mul_add]
  | tmul y c =>
    rw [tmul_mul_tmul, slice_simple, slice_simple, mul_smul_comm]
    rfl

theorem product_expansion (b : Module.Basis ι K A) (t : B ⊗[K] A) :
    ∃ s : Finset ι, ∀ S : Finset ι, s ⊆ S → ∀ (u : A →ₗ[K] K) (y : B ⊗[K] A),
      slice u (t * y) =
        ∑ i ∈ S, slice (b.coord i) t * slice (u.comp (LinearMap.mulLeft K (b i))) y := by
  obtain ⟨s, hs⟩ := slices_finite b t
  refine ⟨s, fun S h u y => ?_⟩
  conv_lhs => rw [← hs S h]
  rw [Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun _ _ => slice_mul_simple _ _ _ _

end Bar.FiniteGroup

namespace AffineGroup.AlgebraAction
open Bar.FiniteGroup
variable {G : AffineGroup K A} (X : G.AlgebraAction B) (Y : G.AlgebraAction C)

/-- A common finite expansion on both sides of a bilinear comparison. -/
theorem action_products (x y : B) (z w : C) (u : G.Dual) :
    ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex K A))
      (p q : Module.Basis.ofVectorSpaceIndex K A → G.Dual),
      X.rep.action u (x*y) = ∑ i ∈ s, X.rep.action (p i) x * X.rep.action (q i) y ∧
      Y.rep.action u (z*w) = ∑ i ∈ s, Y.rep.action (p i) z * Y.rep.action (q i) w := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  obtain ⟨s, hs⟩ := product_expansion b (X.ρ x)
  obtain ⟨r, hr⟩ := product_expansion b (Y.ρ z)
  refine ⟨s ∪ r, (fun i => Dual.ofLin G (b.coord i)),
    (fun i => Dual.ofLin G (u.lin.comp (LinearMap.mulLeft K (b i)))), ?_, ?_⟩
  · change Bar.FiniteGroup.slice u.lin (X.ρ (x*y)) = _
    rw [map_mul]
    exact hs _ Finset.subset_union_left _ _
  · change Bar.FiniteGroup.slice u.lin (Y.ρ (z*w)) = _
    rw [map_mul]
    exact hr _ Finset.subset_union_right _ _

end AffineGroup.AlgebraAction
end
end CharTwo
