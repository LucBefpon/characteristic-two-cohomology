import PhaseTwo.ManuscriptIntervalRestricted
import PhaseTwo.ManuscriptIntervalInvariantProduct

/-! # Corollary 9.4. Comparing dense and closed orbits by the actual quotient maps -/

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




theorem dense_cup {a : Null G} (ha : Function.Bijective (groupRes red a)) :
    Function.Bijective (cupG red a) := by
  refine ⟨fun v w h => ?_,cupG_surj red a⟩
  apply G.barExt.injective
  apply (splitting red).injective
  apply CharTwo.Extension.TangentAndRees.evalT_injective red
  apply ha.1
  exact congrArg Subtype.val h

theorem residual_maps {a : Null G} (ha : Function.Bijective (groupRes red a))
    (x : Null G) :
    ∃ (e : G.H ≃ₐ[K] groupRing red a)
      (f : GroupCoord red a →ₐ[K] GroupCoord red x)
      (g : groupRing red a →ₐ[K] groupRing red x),
      e.toAlgHom = cupG red a ∧ f.comp (groupProjection red a) = groupProjection red x ∧
      (groupRing red x).val.comp g = f.comp (groupRing red a).val ∧
      g.comp e.toAlgHom = cupG red x ∧
      (groupMark (groupOne red x)).comp g = groupMark (groupOne red a) := by
  let i := AlgEquiv.ofBijective _ ha
  let e := AlgEquiv.ofBijective _ (dense_cup ha)
  let f := (groupRes red x).comp i.symm.toAlgHom
  let g := (cupG red x).comp e.symm.toAlgHom
  have hf : f.comp (groupRes red a) = groupRes red x :=
    AlgHom.ext fun t => congrArg (groupRes red x) (i.symm_apply_apply t)
  have hg : g.comp e.toAlgHom = cupG red x :=
    AlgHom.ext fun t => congrArg (cupG red x) (e.symm_apply_apply t)
  have h : (groupRing red x).val.comp g = f.comp (groupRing red a).val := by
    apply AlgHom.ext
    intro t
    obtain ⟨v,rfl⟩ := e.surjective t
    change ((g.comp e.toAlgHom) v).val = f (cupG red a v).val
    rw [hg,cupG_apply,cupG_apply,← AlgHom.comp_apply f,hf]
  have hf' : f.comp (groupProjection red a) = groupProjection red x := by
    change f.comp ((groupRes red a).comp _) = _
    rw [← AlgHom.comp_assoc,hf]
    rfl
  have h₁ : (groupOne red x).comp f = groupOne red a := by
    apply AlgHom.ext
    intro t
    obtain ⟨u,rfl⟩ := groupProjection_surj red a t
    change groupOne red x ((f.comp (groupProjection red a)) u) = _
    rw [hf']
    exact (groupOne_apply red x u).trans (groupOne_apply red a u).symm
  refine ⟨e,f,g,rfl,hf',h,hg,?_⟩
  rw [groupMark,groupMark,AlgHom.comp_assoc,h,← AlgHom.comp_assoc,h₁]

end
end PhaseTwo.ManuscriptInterval
