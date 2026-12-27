import RealizationField
import CharTwo.VertexSmooth

/-! # Smoothness of the integral target follows from the field hypotheses -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.Local.Thickening
set_option autoImplicit false
variable {L B : Type} [Field L] [CommRing B] [Algebra L B] [CharZero L] [IsDomain B]

theorem genericCorrection {ι : Type} [Finite ι] (π : MvPolynomial ι L →ₐ[L] B)
    (hπ : Function.Surjective π) : ∃ r ∈ good (small π), project π r ≠ 0 := by
  let p := project π
  obtain ⟨w,hw⟩ := fieldSection (reduction_surj p (project_onto π hπ)) (reduction_small p (small π))
  let s := w.comp (IsScalarTower.toAlgHom L B (FractionRing B))
  obtain ⟨u,g,hg,hg'⟩ := interpolate (small π) (quotient π) s
    (fun a => DFunLike.congr_fun hw (algebraMap B _ a))
  obtain ⟨t,ht,ht'⟩ := descend π (small π) g (AlgHom.id L B) hg
  refine improve (small π) u t ht' ?_
  intro x hx
  obtain ⟨x,rfl⟩ := quotient_onto π x
  rw [ht,hg',hx,map_zero,map_mul,map_sub,map_one]
  ring

theorem smoothTarget [IsAlgClosed L] [Algebra.FiniteType L B] (H : AffineGroup L B) : H.Smooth := by
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType L B)
  have hg := H.translate_good H.separating_of_reduced (project π)
    (project_onto π hπ) (small π) (universal π (project π) (project_onto π hπ) (small π))
    (genericCorrection π hπ)
  obtain ⟨s,hs⟩ := section_of_good (project_onto π hπ) (small π) hg
  apply (H.smooth_iff_section π hπ).mpr
  exact ⟨s,AlgHom.ext hs⟩

#print axioms genericCorrection
#print axioms smoothTarget

end PhaseTwo.Manuscript.Forms.Realization
