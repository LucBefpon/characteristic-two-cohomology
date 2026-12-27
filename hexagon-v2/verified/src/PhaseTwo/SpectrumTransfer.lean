import PhaseTwo.SpectrumLabel
import PhaseTwo.SlicePoints
import PhaseTwo.RepTowerTransport

/-! # Marked points of the invariant spectra and the Lie product -/
namespace PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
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


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K} {y₀ : G.Point K}
    {v₀ : F.P ≃ₗ[ℤ] F.P} {k₀ : GroupCoord red x₀ →ₐ[K] K}
variable {Lx : Coord x.property →ₐ[K] K} {a : F.P} {p : d.RootGroups}
open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}
open CharTwo.Extension.TangentAndRees
variable {q : B →ₐ[K] K}

theorem transport (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hn : k.comp (groupRestrict red x) = n.eval)
    (hy : IsConj (expPoint red x₀).val n) (h : ModelAt (groupMark k) q) :
    ModelAt (groupMark c) q := by
  obtain ⟨t,ht⟩ := isConj_iff.mp hy.symm
  rw [← ht] at h₀
  apply h.target_jet (jet_action (firstAction (groupAction red x) red.smooth) t⁻¹ (groupMark k))
  have he := group_mark t hn
  have he' := on_unique he h₀
  rw [groupMark,groupMark,← he']
  apply AlgHom.ext
  intro r
  exact congrArg k (Equivariant.on_act (first_equivariant (groupAction red x) red.smooth)
    t⁻¹ r).symm

theorem invariant_marks
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val) :
    ∃ e : lieRing red x ≃ₐ[K] groupRing red x,
      (groupMark c).comp e.toAlgHom = lieMark red Lx ∧
      ∀ v, e (cupL red x v) = cupG red x v := by
  obtain ⟨e,_,he⟩ := paired_invariants red x
  have hc := on_involution h₀ (expPoint red x₀).property
  have hl' : Lx.comp (quotient x.property) = coneEval x₀.val x₀.property := by
    apply AlgHom.ext
    intro r
    obtain ⟨t,rfl⟩ := G.polyD.restrict_surjective r
    exact DFunLike.congr_fun hl t
  refine ⟨e,AlgHom.ext fun r => ?_,he⟩
  obtain ⟨v,rfl⟩ := cupL_surj red x r
  change c (e (cupL red x v)).val = Lx (cupL red x v).val
  rw [he,cupG_apply,cupL_apply,← AlgHom.comp_apply,hc,← AlgHom.comp_apply Lx,hl',
    evalT_eq_tateEvaluation red,splitting_closed,expPoint_pullback_eq_splitting,
    red.extEvaluation_bar]
  rfl

theorem vertex_equiv (red : G.Reductive) (x : Null G) :
    ∃ e : groupRing red x ≃ₐ[K] lieRing red x,
      (lieMark red (lieOrigin red x)).comp e.toAlgHom = groupMark (groupOne red x) := by
  let z : Null G := ⟨0,G.local_rsq_zero⟩
  have h₀ : (groupOne red x).comp (groupRestrict red x) = (expPoint red z).val.eval := by
    rw [show (expPoint red z).val = 1 from expPoint_zero red]
    exact AlgHom.ext fun r => groupOne_apply red x r
  obtain ⟨e,he,_⟩ := invariant_marks h₀
    (show (lieOrigin red x).comp (lieRestrict x) = G.model.atVector z.val from
      AlgHom.ext fun r => lieOrigin_apply red x r)
  exact ⟨e.symm,by rw [← he];exact AlgHom.ext fun r => congrArg (groupMark (groupOne red x)) (e.apply_symm_apply r)⟩

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {redM : M.Reductive}
    {zM : Null M} {b : ℕ}

theorem lie_product
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val)
    (h : ModelAt (groupMark c) (origin (groupMark (groupOne redM zM)) b)) :
    ModelAt (lieMark red Lx) (origin (lieMark redM (lieOrigin redM zM)) b) := by
  obtain ⟨e,he,_⟩ := invariant_marks h₀ hl
  exact transport_model (vertex_equiv redM zM) (h.target_jet (JetAt.of_equiv e _) he)


end
end PhaseTwo.Spectrum
