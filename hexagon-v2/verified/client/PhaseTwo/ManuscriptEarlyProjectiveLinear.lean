import PhaseTwo.ManuscriptEarlyProjectiveFunctor

/-! # Projective ratios of invertible matrices -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

abbrev GL4 (R : Type) [CommRing R] := Matrix.GeneralLinearGroup I R

def ratio (X Y : Mat R) : Space R :=
  Matrix.of (fun i j => X i.1 j.1 * Y j.2 i.2)

theorem ratio_apply (X Y : Mat R) (i j k l : I) :
    ratio X Y (i,l) (j,k) = X i j * Y k l := rfl

theorem ratio_valid (g : GL4 R) : Valid (ratio g.val (g⁻¹).val) where
  flat i j k l p q r s := by simp only [ratio_apply]; ring
  left i l := by
    simp only [ratio_apply]
    rw [← Matrix.mul_apply,Units.mul_inv]
  right j k := by
    simp only [ratio_apply]
    simp_rw [mul_comm (g.val _ j)]
    rw [← Matrix.mul_apply,Units.inv_mul]

theorem ratio_product (X Y Z W : Mat R) :
    ratio X Y * ratio Z W = ratio (X*Z) (W*Y) := by
  ext ⟨i,l⟩ ⟨j,k⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,ratio_apply,Matrix.mul_apply,Matrix.mul_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [ratio_apply,ratio_apply]
  ring

def project : GL4 R →* Ratios R where
  toFun g := ⟨_,ratio_valid g⟩
  map_one' := by
    apply Ratios.ext
    ext ⟨i,l⟩ ⟨j,k⟩
    exact (one_pair i j k l).symm
  map_mul' g h := by
    apply Ratios.ext
    rw [Ratios.mul]
    change ratio (g*h).val ((g*h)⁻¹).val = _
    rw [_root_.mul_inv_rev]
    exact (ratio_product _ _ _ _).symm

theorem project_entry (g : GL4 R) (i j k l : I) :
    (project g).matrix (i,l) (j,k) = g.val i j * (g⁻¹).val k l := rfl

end
end PhaseTwo.Manuscript.Projective
