import PhaseTwo.ManuscriptPicardUTransport
import PhaseTwo.ManuscriptEmbeddingChartInterpolation

/-! # Corollary 10.3, transport between the two ends of a polynomial family -/

namespace PhaseTwo.ManuscriptPicard.Unipotent
noncomputable section
open Polynomial
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Project to the ground field by a linear functional taking one to
one. The resulting polynomial has the same values on the ground field. -/
theorem polynomial_range [Infinite K] {f : L[X]}
    (h : ∀ t : K, ∃ x : K, algebraMap K L x = f.eval (algebraMap K L t)) :
    f ∈ (mapRingHom (algebraMap K L)).range := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  obtain ⟨q,_,hq⟩ := PhaseTwo.ManuscriptEmbedding.ChartModel.dual_poly l f
  refine ⟨q,?_⟩
  change q.map (algebraMap K L) = f
  apply PhaseTwo.ManuscriptEmbedding.ChartModel.ext_poly (K := K)
  intro t
  obtain ⟨x,hx⟩ := h t
  rw [eval_map_apply,hq,← hx]
  have he : l (algebraMap K L x) = x := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hl,smul_eq_mul,mul_one]
  rw [he]

/-- The trace-one families can be normalized together at zero. The
cross product between the two ends is therefore defined over K. -/
theorem ends {ι κ τ : Type} [Fintype τ]
    {U : ι → L[X]} {V : κ → L[X]} {x : τ → ι} {y : τ → κ}
    (ht : ∑ i, U (x i) * V (y i) = 1)
    (he : ∀ i j, U i * V j ∈ (mapRingHom (algebraMap K L)).range) (i : ι) (j : κ) :
    ∃ c : K, algebraMap K L c = (U i).eval 1 * (V j).eval 0 := by
  let f := algebraMap K L
  let u (a : ι × κ) := U a.1 * C ((V a.2).eval 0)
  let v (a : ι × κ) := V a.2 * C ((U a.1).eval 0)
  let X' (a : τ × τ) := (x a.1,y a.2)
  let Y' (a : τ × τ) := (x a.2,y a.1)
  let Z (a : τ) := (x a,y a)
  have ht' : ∑ a, u (X' a) * v (Y' a) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a, ∑ b, U (x a) * V (y a) * C ((U (x b) * V (y b)).eval 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp only [u,v,X',Y']
        rw [eval_mul,C_mul]
        ring
      _ = 1 := by
        simp only [← Finset.mul_sum,← map_sum,← eval_finsetSum,ht,eval_one,map_one,mul_one]
  have hz : ∑ a, (U (x a)).eval 0 * (V (y a)).eval 0 = 1 := by
    simp only [← eval_mul,← eval_finsetSum,ht,eval_one]
  have hu : ∑ a, (u (Z a)).eval 0 = 1 := by
    simp only [u,Z,eval_mul,eval_C,hz]
  have hv : ∑ a, (v (Z a)).eval 0 = 1 := by
    simpa only [v,Z,eval_mul,eval_C,mul_comm ((V _).eval 0)] using hz
  have he' (a b) : u a * v b ∈ (mapRingHom f).range := by
    obtain ⟨c,hc⟩ := he a.1 b.2
    obtain ⟨d,hd⟩ := he b.1 a.2
    change c.map f = U a.1 * V b.2 at hc
    change d.map f = U b.1 * V a.2 at hd
    refine ⟨c * C (d.eval 0),?_⟩
    change (c * C (d.eval 0)).map f = _
    dsimp only [u,v]
    rw [Polynomial.map_mul,map_C,hc,← Polynomial.eval_zero_map f,hd,eval_mul,C_mul]
    ring
  obtain ⟨c,hc⟩ := traced_normalization (U := u) (V := v) (x := X') (y := Y') (m := Z) (n := Z)
    f.injective ht' hu hv he' (i,j)
  change c.map f = U i * C ((V j).eval 0) at hc
  exact ⟨c.eval 1,by rw [← Polynomial.eval_one_map f,hc,eval_mul,eval_C]⟩

end
end PhaseTwo.ManuscriptPicard.Unipotent
