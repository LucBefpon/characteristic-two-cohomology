import PhaseTwo.IntervalRealize
import PhaseTwo.ResidualRoot

/-!
# The residual labels and products for any orbit closure through an open mark
-/
namespace PhaseTwo.Interval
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

theorem normalizer_interval (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (hsg : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap) (hk : k.comp (groupRestrict red x) = n.eval)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ)
    {D : (Hull.scheme (fixed θ)).Flag} (dM : D.Data) {ρ : F.P →ₗ[ℤ] D.P}
    (hplaced : Placement F D
      ((Hull.incl (transverse (subtorus F.T hs))).comp (Hull.incl (fixed θ))) n ρ) :
    let T := subtorus F.T hs
    let J := transverse T
    let M := Hull.scheme (fixed θ)
    let e := (Hull.incl J).comp (Hull.incl (fixed θ))
    let redN := central_reductive red d hs
    let sep := Hull.separating J
    let Q := quotientGroup sep f.central
    letI := f.target_finite redN
    let redQ := f.target redN
    (∃ m u, Label F D e n y m u) ∧
    ∀ (m : M.Point K) (u : D.P ≃ₗ[ℤ] D.P), Label F D e n y m u →
      ∀ z : Null Q, (expPoint redQ z).val = (f.map sep).point m →
        ModelAt k (Multiplicity.origin (groupOne redQ z) (p_w d w + r_w w)) := by
  intro T J M e redN sep Q redQ
  let := f.target_finite redN
  obtain ⟨a⟩ := frame_exists (inner T)
  obtain ⟨l⟩ := coordinates a (baseI sep f.central) (movedOrbits d w)
  obtain ⟨U,hU,hu⟩ := axes_of_signs red d h hn hi hsg
  obtain ⟨φ,hφ,hm,hjet⟩ := full_piece redN hi hθ f hu l
  have ht (t) (ht : t ∈ (inner T).τ.range) : (Hull.incl J).point t ∈ F.plus := by
    rw [inner_range] at ht
    change (Hull.incl J).point t ∈ T.τ.range at ht
    obtain ⟨b,hb⟩ := ht
    exact F.torus_plus ⟨_,(subtorus_at F.T hs b).symm.trans hb⟩
  have hg := graph hθ f ht hU l hφ
  have he := hm.trans (on_involution hk hi).symm
  refine ⟨hg.label hplaced (f.source redN) dM hy hy' hjet he,fun m u hl z hz => ?_⟩
  exact hg.product hplaced d (f.source redN) dM (transfer sep f) hy hy' hv hjet he hl hz
    (Chart.count h (weyl_of_normalizer red d hn ((invol_iff _).mp hi)))

end
end PhaseTwo.Interval
