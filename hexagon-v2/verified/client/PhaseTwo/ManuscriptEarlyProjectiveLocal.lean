import PhaseTwo.ManuscriptEarlyProjectiveLinear

/-! # Local lift of each ratio matrix through GL₄ -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

theorem of_ratio (z : Ratios R) (X Y : Mat R)
    (h : ∀ i j k l, X i j * Y k l = z.matrix (i,l) (j,k)) :
    ∃ g : GL4 R, project g = z := by
  have hxy : X * Y = 1 := by
    ext i l
    rw [Matrix.mul_apply]
    simp only [h,z.valid.left]
  have hyx : Y * X = 1 := by
    ext k j
    rw [Matrix.mul_apply]
    simp_rw [mul_comm (Y k _),h]
    exact z.valid.right j k
  refine ⟨⟨X,Y,hxy,hyx⟩,Ratios.ext ?_⟩
  ext ⟨i,l⟩ ⟨j,k⟩
  exact h i j k l

def patch (z : Ratios R) (m : I) : R := z.matrix (0,0) (m,m)

theorem cover (z : Ratios R) : ∑ m, patch z m = 1 := z.valid.left 0 0

theorem lift (z : Ratios R) (m : I) (h : IsUnit (patch z m)) :
    ∃ g : GL4 R, project g = z := by
  obtain ⟨c,hc⟩ := h
  let X : Mat R := Matrix.of fun i j => z.matrix (i,0) (j,m)
  let Y : Mat R := Matrix.of fun k l => z.matrix (0,l) (m,k) * (c⁻¹).val
  apply of_ratio z X Y
  intro i j k l
  change z.matrix (i,0) (j,m) * (z.matrix (0,l) (m,k) * (c⁻¹).val) = _
  change c.val = z.matrix (0,0) (m,m) at hc
  rw [← mul_assoc,z.valid.flat,← hc,mul_assoc,Units.mul_inv,mul_one]

theorem lift_after (z : Ratios R) (m : I) (f : R →+* S) (h : IsUnit (f (patch z m))) :
    ∃ g : GL4 S, project g = Ratios.map f z :=
  lift _ m h

end
end PhaseTwo.Manuscript.Projective
