import PhaseTwo.ManuscriptEarlyLongComponents

/-! # A projection onto the defect with linear coefficient functions -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

/-- Choose coefficients correcting the defect. The projection kills all
middle lines and is the identity on the actual toral defect. -/
theorem Frame.correction_exists :
    ∃ γ : G.lie →ₗ[K] r.L, (∀ x, r.H (γ x) ∈ r.D) ∧
      (∀ x ∈ r.D, r.H (γ x) = x) ∧ (∀ x, γ (r.single x) = γ x) := by
  let f := r.H.comp r.Cmap
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  refine ⟨r.Cmap.comp (s.comp (p.comp r.single)),fun x => ?_,fun x hx => ?_,fun x => ?_⟩
  · rw [r.D_eq]
    exact ⟨s (p (r.single x)),rfl⟩
  · change f (s (p (r.single x))) = x
    rw [r.single_plain (r.toral_plain (r.D_toral hx))]
    rw [r.D_eq] at hx
    have he : p x = (⟨x,hx⟩ : f.range) := LinearMap.congr_fun hp ⟨x,hx⟩
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨x,hx⟩)
  · have he : r.single (r.single x) = r.single x := by
      rw [r.single_eq (r.single x),Finset.sum_eq_zero (fun i _ => r.single_proj i x),sub_zero]
    simp only [LinearMap.comp_apply,he]

def Frame.γ := r.correction_exists.choose

theorem Frame.Hγ (x : G.lie) : r.H (r.γ x) ∈ r.D := r.correction_exists.choose_spec.1 x

theorem Frame.Hγ_id {x : G.lie} (hx : x ∈ r.D) : r.H (r.γ x) = x :=
  r.correction_exists.choose_spec.2.1 x hx

theorem Frame.γ_single (x : G.lie) : r.γ (r.single x) = r.γ x :=
  r.correction_exists.choose_spec.2.2 x

end
end PhaseTwo.Manuscript.Long
