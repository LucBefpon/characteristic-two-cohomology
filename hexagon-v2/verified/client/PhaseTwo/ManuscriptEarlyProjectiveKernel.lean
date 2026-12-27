import PhaseTwo.ManuscriptEarlyProjectiveLinear

/-! # The scalar kernel and the fibers of GL₄ → PGL₄ -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

theorem project_eq_one (g : GL4 R) :
    project g = 1 ↔ ∃ c : Rˣ, g.val = c.val • (1 : Mat R) := by
  constructor
  · intro h
    have he (i j : I) : g.val i j * (g⁻¹).val 0 0 = (1 : Mat R) i j := by
      rw [← project_entry,h,Ratios.one,one_pair,Matrix.one_apply_eq,mul_one]
    have h1 : g.val 0 0 * (g⁻¹).val 0 0 = 1 := he 0 0
    let c : Rˣ := ⟨_,_,h1,(mul_comm _ _).trans h1⟩
    refine ⟨c,?_⟩
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,← he i j,mul_left_comm]
    exact ((congrArg (g.val i j * ·) h1).trans (mul_one _)).symm
  rintro ⟨c,hc⟩
  have hi : (g⁻¹).val = (c⁻¹).val • (1 : Mat R) := by
    apply g.isUnit.mul_right_inj.mp
    rw [Units.mul_inv,hc,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,Units.mul_inv,one_smul]
  apply Ratios.ext
  ext ⟨i,l⟩ ⟨j,k⟩
  rw [project_entry,hc,hi,Ratios.one,one_pair,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,Units.mul_inv,one_mul]

theorem fibers (g h : GL4 R) :
    project g = project h ↔ ∃ c : Rˣ, g.val = c.val • h.val := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,project_eq_one]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    have he := congrArg (fun X : Mat R => X * h.val) hc
    simpa only [Units.val_mul,mul_assoc,Units.inv_mul,mul_one,smul_mul_assoc,one_mul] using he
  rintro ⟨c,hc⟩
  refine ⟨c,?_⟩
  rw [Units.val_mul,hc,smul_mul_assoc,Units.mul_inv]

end
end PhaseTwo.Manuscript.Projective
