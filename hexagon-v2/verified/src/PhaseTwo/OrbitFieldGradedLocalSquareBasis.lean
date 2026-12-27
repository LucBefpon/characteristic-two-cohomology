import PhaseTwo.OrbitFieldGradedLocalTower
import PhaseTwo.OrbitFieldSplitReduced
import PhaseTwo.SquareField

/-! # Ground coefficients of squares after adjoining square roots -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
variable [CharP K 2]

/-- Over an extension containing the square roots of K, the squares of a
linearly independent family are linearly independent over the ground field. -/
theorem independent_squares (h : SquareField.HasRoots (Set.univ : Set K) E)
    {ι : Type} {v : ι → L} (hv : LinearIndependent E v) :
    LinearIndependent K (fun i => (v i)^2) := by
  choose r hr using (fun c : K => h c (Set.mem_univ c))
  refine linearIndependent_iff'.mpr ?_
  intro s g hz i hi
  have hs : (∑ k ∈ s, r (g k) • v k)^2 = 0 := by
    let w := Local.squareHom (twice K (1:L))
    change w _ = 0
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hz
    change (r (g k) • v k)^2 = g k • (v k)^2
    rw [Algebra.smul_def,mul_pow,← map_pow,hr,Algebra.smul_def,
      IsScalarTower.algebraMap_apply K E L]
  have hh := (linearIndependent_iff'.mp hv s (fun k => r (g k)) (eq_zero_of_pow_eq_zero hs)) i hi
  apply (algebraMap K E).injective
  rw [← hr,hh,map_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem square_coord (h : SquareField.HasRoots (Set.univ : Set K) E)
    (i : Scalar.Idx E L) :
    ∃ u : L →ₗ[K] K, u ((Scalar.basis E L i)^2) = 1 ∧
      ∀ k, k ≠ i → u ((Scalar.basis E L k)^2) = 0 := by
  have hv := independent_squares h (Scalar.basis E L).linearIndependent
  obtain ⟨g,hg⟩ := LinearMap.exists_extend hv.repr
  have hg' (k : Scalar.Idx E L) :
      g ((Scalar.basis E L k)^2) = Finsupp.single k 1 := by
    let v := fun j => (Scalar.basis E L j)^2
    let z : Submodule.span K (Set.range v) := ⟨v k,Submodule.subset_span ⟨k,rfl⟩⟩
    exact (LinearMap.congr_fun hg z).trans (hv.repr_eq_single k z rfl)
  refine ⟨(Finsupp.lapply i).comp g,?_,?_⟩
  · change g _ i = _
    rw [hg',Finsupp.single_eq_same]
  intro k hk
  change g _ i = _
  rw [hg',Finsupp.single_eq_of_ne hk.symm]

theorem ground_square (h : ∀ y : E, ∃ c : K, y^2 = algebraMap K E c) (x : E ⊗[K] A) :
    ∃ a : A, x^2 = (1:E) ⊗ₜ[K] a := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [AffineGroup.add_sq K,ha,hb,TensorProduct.tmul_add]⟩
  | tmul e x =>
    obtain ⟨c,hc⟩ := h e
    refine ⟨c • x^2,?_⟩
    rw [sq,Algebra.TensorProduct.tmul_mul_tmul,← sq,hc,← TensorProduct.smul_tmul,
      Algebra.smul_def,mul_one,sq]

end
end PhaseTwo.OrbitFieldGradedLocal
