import PhaseTwo.ManuscriptIntervalGroupAll
import PhaseTwo.ManuscriptIntervalChange

/-! # Corollary 9.4. The Tate and first Ext presentations, with their markings -/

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

def tateRes (red : G.Reductive) (x : Null G) : G.T →ₐ[K] groupRing red x :=
  (cupG red x).comp (G.barExt.trans (splitting red)).symm.toAlgHom

def extRes (red : G.Reductive) (x : Null G) : G.FirstExt →ₐ[K] lieRing red x :=
  (cupL red x).comp G.barExt.symm.toAlgHom

theorem tateRes_apply (red : G.Reductive) (x : Null G) (u : G.T) :
    (tateRes red x u).val = groupRes red x (G.evalT u) := by
  let e := G.barExt.trans (splitting red)
  change groupRes red x (G.evalT (e (e.symm u))) = _
  rw [e.apply_symm_apply]

theorem extRes_apply (red : G.Reductive) (x : Null G) (u : G.FirstExt) :
    (extRes red x u).val = quotient x.property (evalExt red u) := by
  obtain ⟨t,rfl⟩ := G.barExt.surjective u
  change (cupL red x (G.barExt.symm (G.barExt t))).val = _
  rw [G.barExt.symm_apply_apply,cupL_apply,evalExt_apply,red.extEvaluation_bar]
  rfl

theorem tateRes_mark (hk : k.comp (groupRestrict red x) = n.eval) (hi : n^2 = 1) :
    (groupMark k).comp (tateRes red x) = tateMark n hi := by
  apply AlgHom.ext
  intro u
  change k (tateRes red x u).val = _
  rw [tateRes_apply,← AlgHom.comp_apply,on_involution hk hi]
  rfl

theorem extRes_mark (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val) :
    (lieMark red Lx).comp (extRes red x) = extMark red x₀ := by
  have he : Lx.comp (quotient x.property) = coneEval x₀.val x₀.property := by
    apply AlgHom.ext
    intro u
    obtain ⟨t,rfl⟩ := G.polyD.restrict_surjective u
    exact DFunLike.congr_fun hl t
  apply AlgHom.ext
  intro u
  change Lx (extRes red x u).val = _
  rw [extRes_apply,← AlgHom.comp_apply,he]
  rfl

end
end PhaseTwo.ManuscriptInterval
