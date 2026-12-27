import PhaseTwo.SpectrumRestriction
import PhaseTwo.ResidualCocharPosition

/-! # Invariant spectrum at the open normalizer of the marked orbit -/
namespace PhaseTwo.Spectrum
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


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}

theorem invariant_product (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (hsg : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap) (hk : k.comp (groupRestrict red x) = n.eval)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) :
    let T := subtorus F.T hs
    let J := transverse T
    let M := Hull.scheme (fixed θ)
    let e := (Hull.incl J).comp (Hull.incl (fixed θ))
    let redN := central_reductive red d hs
    let sep := Hull.separating J
    let Q := quotientGroup sep f.central
    letI := f.target_finite redN
    let redQ := f.target redN
    let redM := f.source redN
    let α := f.map sep
    ∀ {D : M.Flag} {dM : D.Data} {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
      {V : Q.Flag} {dQ : V.Data} {j : V.P →ₗ[ℤ] F.P}
      {m : M.Point K} {u : D.P ≃ₗ[ℤ] D.P} {u' : V.P ≃ₗ[ℤ] V.P} {z : Null Q} {zM : Null M},
      Plus F w n hρ → FixedBase d w e dM ρ →
      Matched d w v n y e α dM dQ ρ j m u u' →
      (expPoint redQ z).val = α.point m → (expPoint redM zM).val = m →
      ModelAt (groupMark k) (origin (groupMark (groupOne redM zM)) (p_w d w + r_w w)) := by
  intro T J M e redN sep Q redQ redM α
  let := f.target_finite redN
  intro D dM ρ hρ V dQ j m u u' z zM p b lab hz hm
  let U := Hull.torus J F.T (torus_subcentral F.T hs)
  obtain ⟨a⟩ := frame_exists (inner T)
  obtain ⟨l⟩ := coordinates a (baseI sep f.central) (movedOrbits d w)
  obtain ⟨P,hP,hu⟩ := axes_of_signs red d h hn hi hsg
  obtain ⟨φ,hφ,hmark,hjet⟩ := full_piece redN hi hθ f hu l
  have ht (t) (ht : t ∈ (inner T).τ.range) : (Hull.incl J).point t ∈ F.plus := by
    rw [inner_range] at ht
    change (Hull.incl J).point t ∈ T.τ.range at ht
    obtain ⟨b,hb⟩ := ht
    exact F.torus_plus ⟨_,(subtorus_at F.T hs b).symm.trans hb⟩
  have hg := graph hθ f ht hP l hφ
  have he := hmark.trans (on_involution hk hi).symm
  have tp := torus_position red d hn hθ
  have hp := Toral.relative red redM h p hn hi (fixed_embedding hθ) b lab
  have hw := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
  have hv' := weyl_of_normalizer red d hv ((invol_iff _).mp (On.orbit hy).square)
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨rankM,_⟩ := root_structure K M redM D dM
  have hc : Fintype.card (movedOrbits d w) = p_w d w := by
    rw [Fintype.card_coe,movedOrbits_card_eq_p_w d hw.involutive hw.signed_mem]
  have ha := fixed_count p b hw hv' lab.nested lab.restriction
    rank.support.signed rankM.support.signed
  exact restricted red redN d dM h p (fun _ => rfl) hθ hi tp hp hy hv hm lab.label.imp
    hz hc ha hφ hg hjet he hy' lab.label


end
end PhaseTwo.Spectrum
