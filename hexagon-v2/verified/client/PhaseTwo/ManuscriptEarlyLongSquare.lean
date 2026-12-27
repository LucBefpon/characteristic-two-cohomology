import PhaseTwo.ManuscriptEarlyLongBlocks

/-! # Squaring the simultaneous polynomial numerator -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Stabilization
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {W J I : Type} [AddCommGroup W] [Module K W] [Fintype I]
    {P : Law K W J} {y : G.lie} {hy : G.rsq y = 0}

variable {m : W →ₗ[K] G.lie} {B : I → Block G W}
    (s : Blocks m B hy P)
open scoped Classical

omit [Fintype I] in
theorem square_sum (u : I → G.lie) (h : ∀ i j, i ≠ j → G.model.ad (u i) (u j) = 0)
    (S : Finset I) : G.rsq (∑ i ∈ S, u i) = ∑ i ∈ S, G.rsq (u i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,G.local_rsq_zero,Finset.sum_empty]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,lie_square_sum,ih,map_sum,
      Finset.sum_eq_zero (fun j hj => h i j (by rintro rfl; exact hi hj)),add_zero]

namespace Blocks
include s

theorem row_square (i : I) (w : W) :
    G.rsq (row m B i w) = ((common B w)^2)^2 • ((B i).num m w • (B i).H) := by
  rw [row,lie_square_sum,lie_square_smul,lie_square_smul,s.low_square,s.top_square,
    smul_zero,smul_zero,zero_add,zero_add,G.model.ad_symm,map_smul,
    G.model.ad_symm _ ((B i).L w),map_smul,← (B i).den_eq w (s.mixed w i)]
  have he : (B i).den w * rest B i w = common B w :=
    Finset.mul_prod_erase _ (fun j => (B j).den w) (Finset.mem_univ i)
  rw [coefficient,smul_smul,smul_smul,smul_smul]
  congr 1
  calc
    _ = (common B w)^2 * (common B w * ((B i).den w * rest B i w)) * (B i).num m w := by ring
    _ = _ := by rw [he]; ring

theorem sum_error (w : W) :
    ∑ i, (B i).num m w • (B i).H = ∑ i, (B i).γ (G.rsq (m w)) • (B i).H := by
  simp only [Block.num,add_smul,Finset.sum_add_distrib,s.end_zero,zero_add]

theorem square (w : W) : G.rsq (lift m B w) = (common B w)^2 • slope m B P w := by
  have hr : G.rsq (∑ i, row m B i w) = ((common B w)^2)^2 •
      ∑ i, (B i).γ (G.rsq (m w)) • (B i).H := by
    rw [square_sum (fun i => row m B i w) (fun i j hij => s.separated w i j hij _ _ _ _),
      ← s.sum_error,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => s.row_square i w
  rw [lift,lie_square_sum,lie_square_smul,hr,G.model.ad_symm,map_smul,G.model.ad_symm _ (m w),
    slope,smul_add,smul_smul,sq ((common B w)^2)]
  nth_rw 1 [s.error]
  rw [smul_add,add_assoc (_ • m _),twice K,add_zero]

theorem lift_zero : lift m B 0 = y := by
  simp only [lift,map_zero,smul_zero,zero_add,row_zero,s.initial]

end Blocks

end
end PhaseTwo.Manuscript.Long
