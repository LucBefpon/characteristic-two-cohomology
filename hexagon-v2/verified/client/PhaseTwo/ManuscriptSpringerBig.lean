import PhaseTwo.ManuscriptSpringerOpenProduct

/-!
# The opposite-cell product contains a principal open about the identity
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [IsAlgClosed K]

open CrossSection

theorem upper_le (g : Geometry d) : upper d ≤ (F.T.rising d.twiceRho).toSubmonoid := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨a,ha,q,t,rfl⟩
  exact root_mem q (g.support.positive _ ha) t

theorem lower_le (g : Geometry d) : BigCell.lower d ≤ (F.T.rising (-d.twiceRho)).toSubmonoid := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨a,ha,q,t,rfl⟩
  exact root_mem q (by rw [neg_pair,pair_neg',neg_neg];exact g.support.positive _ ha) t

theorem big_neighborhood [Algebra.FiniteType K A] [IsDomain A] (g : Geometry d) :
    ∃ a : A, (1 : G.Point K).eval a ≠ 0 ∧ ∀ x : G.Point K, x.eval a ≠ 0 →
      ∃ y ∈ F.T.rising (-d.twiceRho), ∃ b ∈ F.T.half d.twiceRho, x = y*b := by
  apply product_open _ _ (F.T.rising_closed _) (F.T.half_closed _)
  intro a ha
  apply BigCell.dense g
  intro u hu t v hv
  rw [mul_assoc]
  exact ha u (lower_le g hu) _
    ((F.T.half _).mul_mem (F.T.torus_half _ ⟨t,rfl⟩) (F.T.rising_half _ (upper_le g hv)))

omit [IsAlgClosed K] in
theorem stable_half {b x : G.Point K} (hb : b ∈ F.T.half η) (hx : x ∈ F.T.rising η) :
    b*x*b⁻¹ ∈ F.T.rising η := by
  obtain ⟨t,ht,y,hy,rfl⟩ := F.T.half_mem.mp hb
  have h := F.T.rising_normal η t ht (y*x*y⁻¹)
    ((F.T.rising η).mul_mem ((F.T.rising η).mul_mem hy hx) ((F.T.rising η).inv_mem hy))
  simpa only [mul_assoc,mul_inv_rev] using h

end
end PhaseTwo.ManuscriptSpringer
