import PhaseTwo.ManuscriptEarlyProjectiveRatios

/-! # Multiplication, inversion and scalar change in the ratio equations -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

private def shift : J × J ≃ J × J where
  toFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  invFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

namespace Valid
variable {a b : Space R}

theorem product (h : Valid a) (k : Valid b) : Valid (a*b) where
  flat i j u l p q r s := by
    simp only [Matrix.mul_apply,Finset.sum_mul_sum,← Fintype.sum_prod_type']
    apply Fintype.sum_equiv shift
    rintro ⟨⟨x,y⟩,⟨z,w⟩⟩
    change a (i,l) (x,y) * b (x,y) (j,u) * (a (p,s) (z,w) * b (z,w) (q,r)) =
      a (i,s) (x,w) * b (x,w) (j,r) * (a (p,l) (z,y) * b (z,y) (q,u))
    rw [mul_mul_mul_comm,h.flat,k.flat,mul_mul_mul_comm]
  left i l := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm,Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,k.left,Matrix.one_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,h.left]
  right j u := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm,Fintype.sum_prod_type]
    simp only [← Finset.sum_mul,h.right,Matrix.one_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,k.right]

theorem map (h : Valid a) (f : R →+* S) : Valid (f.mapMatrix a) where
  flat i j k l p q r s := by
    change f _ * f _ = f _ * f _
    rw [← map_mul,h.flat,map_mul]
  left i l := by
    change ∑ j, f (a (i,l) (j,j)) = _
    rw [← map_sum,h.left];simp [Matrix.one_apply]
  right j k := by
    change ∑ i, f (a (i,i) (j,k)) = _
    rw [← map_sum,h.right];simp [Matrix.one_apply]

end Valid

end
end PhaseTwo.Manuscript.Projective
