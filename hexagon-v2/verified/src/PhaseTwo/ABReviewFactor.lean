import PhaseTwo.ABReviewTate

/-! # Tate analogue of the Levi factorization -/

namespace PhaseTwo.ABReview
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.Extension.ConstantRees CharTwo.Symbol
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CharP K 2]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {ι : L.Hom G}


/-- Conjugating any equivariant cohomology endomorphism yields
an equivariant endomorphism of the Tate algebra. -/
theorem conjugate_end (redL : L.Reductive) {r : L.FirstExt →ₐ[K] L.FirstExt}
    (hr : L.extAction.Equivariant L.extAction r) :
    L.tateAction.Equivariant L.tateAction
      (((splitting redL).toAlgHom.comp r).comp (splitting redL).symm.toAlgHom) := by
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  rw [AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply]
  rw [AlgebraAction.Equivariant.on_rep (splitting_spec redL).equivariant.forward,
      AlgebraAction.Equivariant.on_rep hr,
      AlgebraAction.Equivariant.on_rep (splitting_spec redL).equivariant.backward]

/-- Every equivariant algebra map on Tate algebras factors through restriction.
Its factor is unique even among unrestricted algebra endomorphisms. -/
theorem tate_factor (redL : L.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {f : G.T →ₐ[K] L.T} (hf : L.tateAction.Over G.tateAction ι f) :
    TateGraded redL redG f ∧ Strict f ∧
    (∀ x, ι.pullT x = 0 → f x = 0) ∧
    ∃ ψ : L.T →ₐ[K] L.T, L.tateAction.Equivariant L.tateAction ψ ∧
      TateGraded redL redL ψ ∧ Strict ψ ∧ f = ψ.comp ι.pullT ∧
      ∀ χ : L.T →ₐ[K] L.T, f = χ.comp ι.pullT → χ = ψ := by
  obtain ⟨hg,hs⟩ := tate_strict redL redG hι hf
  obtain ⟨hcomp,_,hsurj,_,_,hfac⟩ := theoremA_levi redL redG ι hι
  obtain ⟨_,_,r,⟨hr,_,e⟩,_⟩ := hfac _ (tateSymbol_over redL redG hf)
  let ψ := ((splitting redL).toAlgHom.comp r).comp (splitting redL).symm.toAlgHom
  have he : L.tateAction.Equivariant L.tateAction ψ := conjugate_end redL hr
  obtain ⟨hp,hq⟩ := tate_equivariant redL he
  have hψ : f = ψ.comp ι.pullT := by
    apply AlgHom.ext
    intro x
    obtain ⟨z,rfl⟩ := (splitting redG).surjective x
    rw [← tateSymbol_apply redL redG f,e,AlgHom.comp_apply,AlgHom.comp_apply,hcomp]
    change splitting redL (r (ι.pullExt z)) =
      splitting redL (r ((splitting redL).symm (splitting redL (ι.pullExt z))))
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨hg,hs,?_,ψ,he,hp,hq,hψ,?_⟩
  · intro x hx
    rw [hψ,AlgHom.comp_apply,hx,map_zero]
  intro χ hχ
  apply AlgHom.ext
  intro x
  obtain ⟨y,rfl⟩ := hsurj x
  exact DFunLike.congr_fun (hχ.symm.trans hψ) y


end
end PhaseTwo.ABReview
