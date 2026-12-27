import PhaseTwo.ManuscriptIntervalMarks

/-! # Corollary 9.4. Restricting both invariant spectra through the splitting -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}



open CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.ManuscriptOrbit.Models
variable {k c : GroupCoord red x →ₐ[K] K} {x₀ : Null G} {Lx : Coord x.property →ₐ[K] K}

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {redM : M.Reductive}
    {zM : Null M} {l : ℕ}


theorem group_transfer (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hk : k.comp (groupRestrict red x) = n.eval)
    (hn : IsConj (expPoint red x₀).val n)
    (h : Restricts (cupG red x) (cupG redM zM) (groupMark k)
      (groupMark (groupOne redM zM)) l) :
    Restricts (cupG red x) (cupG redM zM) (groupMark c)
      (groupMark (groupOne redM zM)) l := by
  let := G.H_finiteType
  let := (group_properties red x).1
  obtain ⟨t,ht⟩ := isConj_iff.mp hn.symm
  rw [← ht] at h₀
  have he := group_mark t hk
  have he' := on_unique he h₀
  refine h.change (Isomorphism.actEquiv G.cupAction t⁻¹)
    (Isomorphism.actEquiv (firstAction (groupAction red x) red.smooth) t⁻¹)
    AlgEquiv.refl AlgEquiv.refl (AlgHom.ext fun a => (cupG_equiv red x t⁻¹ a).symm) rfl ?_ rfl
  rw [groupMark,groupMark,← he']
  apply AlgHom.ext
  intro a
  exact congrArg k (Equivariant.on_act (first_equivariant (groupAction red x) red.smooth)
    t⁻¹ a).symm

theorem lie_transfer (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (h : Restricts (cupG red x) (cupG redM zM) (groupMark c)
      (groupMark (groupOne redM zM)) l) :
    Restricts (cupL red x) (cupL redM zM) (lieMark red Lx)
      (lieMark redM (lieOrigin redM zM)) l := by
  let := G.H_finiteType
  let := (group_properties red x).1
  obtain ⟨e,he,he'⟩ := invariant_marks h₀ hl
  let z : Null M := ⟨0,M.local_rsq_zero⟩
  have h₁ : (groupOne redM zM).comp (groupRestrict redM zM) = (expPoint redM z).val.eval := by
    rw [show (expPoint redM z).val = 1 from expPoint_zero redM]
    exact AlgHom.ext fun r => groupOne_apply redM zM r
  obtain ⟨f,hf,hf'⟩ := invariant_marks h₁
    (show (lieOrigin redM zM).comp (lieRestrict zM) = M.model.atVector z.val from
      AlgHom.ext fun r => lieOrigin_apply redM zM r)
  exact h.change AlgEquiv.refl e AlgEquiv.refl f (AlgHom.ext he') (AlgHom.ext hf') he hf

theorem tate_transfer
    (h : Restricts (cupG red x) (cupG redM zM) (groupMark k)
      (groupMark (groupOne redM zM)) l) :
    Restricts (tateRes red x) (tateRes redM zM) (groupMark k)
      (groupMark (groupOne redM zM)) l := by
  let := G.H_finiteType
  let := (group_properties red x).1
  exact h.change (G.barExt.trans (splitting red)).symm AlgEquiv.refl
    (M.barExt.trans (splitting redM)).symm AlgEquiv.refl rfl rfl rfl rfl

theorem ext_transfer
    (h : Restricts (cupL red x) (cupL redM zM) (lieMark red Lx)
      (lieMark redM (lieOrigin redM zM)) l) :
    Restricts (extRes red x) (extRes redM zM) (lieMark red Lx)
      (lieMark redM (lieOrigin redM zM)) l := by
  let := G.H_finiteType
  let := Algebra.FiniteType.of_surjective _ (cupL_surj red x)
  exact h.change G.barExt.symm AlgEquiv.refl M.barExt.symm AlgEquiv.refl rfl rfl rfl rfl

end
end PhaseTwo.ManuscriptInterval
