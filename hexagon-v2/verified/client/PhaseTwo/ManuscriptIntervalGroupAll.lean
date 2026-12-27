import PhaseTwo.ManuscriptIntervalInvariant
import PhaseTwo.ManuscriptOrbitModelsInvariants

/-! # Corollary 9.4. Simultaneous restriction in the ordinary and invariant group cases -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Spectrum
open _root_.PhaseTwo.ManuscriptOrbit.Models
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

theorem group_restrictions (d : F.Data)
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
    let hα := f.central_isogeny redN
    ∀ {D : M.Flag} {dM : D.Data} {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ},
    let V := hα.pushFlag redM redQ D; ∀ {dQ : V.Data} {j : V.P →ₗ[ℤ] F.P}
      {m : M.Point K} {u : D.P ≃ₗ[ℤ] D.P} {u' : V.P ≃ₗ[ℤ] V.P} {z : Null Q} {zM : Null M},
      Plus F w n hρ → FixedBase d w e dM ρ →
      Projected d w dQ j →
      (∀ t, ρ (j t) = hα.characterPull redM redQ D t) →
      Matched d w v n y e α dM dQ ρ j m u u' →
      (expPoint redQ z).val = α.point m → (expPoint redM zM).val = m →
      Restricts (groupRes red x) (groupRes redQ z) k (groupOne redQ z) (p_w d w + r_w w) ∧
      Restricts (cupG red x) (cupG redM zM) (groupMark k) (groupMark (groupOne redM zM))
        (p_w d w + r_w w) := by
  intro T J M e redN sep Q redQ redM α
  let := f.target_finite redN
  intro hα D dM ρ hρ V dQ j m u u' z zM p b pr hρj lab hz hm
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
  obtain ⟨c⟩ := p.cocharacters h
  obtain ⟨hd,hd'⟩ := restricted c red redN d dM h p (fun _ => rfl) hθ hi tp hp hy hv hm
    lab.label.imp hz hc ha hφ hg hjet he hy' lab.label
  refine ⟨hd,?_⟩
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨hr,_⟩ := r.manuscript red
  have hv₀ := (r.formulas red).representative
  have ho₀ := ManuscriptOrbit.open_longest red hv₀ hr
  let x₀ := psiPoint red ⟨r.n,hr⟩
  have hx₀ : (expPoint red x₀).val = r.n := congrArg Subtype.val (expPoint_psiPoint red _)
  have hy₀ : IsConj (expPoint red x₀).val r.n := by rw [hx₀]
  have hA := longest_bijective red d x₀ (by rw [hx₀]; exact hv₀)
  obtain ⟨k₀,hk₀⟩ := denseMark red hA hi
  have he₀ := hmark.trans (on_involution hk₀ hi).symm
  obtain ⟨m₀,u₀,l₀⟩ := hg.label hp.place redM dM hy₀ ho₀ hjet he₀
  have tr := Interval.transfer sep f
  have tr' := Residual.transfer redM redQ hα tr.pts hρj
  obtain ⟨u₀',lab₀⟩ := l₀.matching red h p (fixed_embedding hθ) b pr tr' hp.place ho₀ hv₀
    hn hi (hα.pushFlag_plus redM redQ D) tr
  have hm₀ : (α.point m₀)^2 = 1 := by rw [← map_pow,(invol_iff _).mpr l₀.inv,map_one]
  obtain ⟨z₀,hz₀⟩ := (expEquiv redQ).surjective ⟨_,hm₀⟩
  have hz₀' : (expPoint redQ z₀).val = α.point m₀ := congrArg Subtype.val hz₀
  let zM₀ := psiPoint redM ⟨m₀,(invol_iff _).mpr l₀.inv⟩
  have hm₀' : (expPoint redM zM₀).val = m₀ := congrArg Subtype.val (expPoint_psiPoint redM _)
  have hv₀' := weyl_of_normalizer red d hv₀ ((invol_iff _).mp hr)
  have hu₀ := residual_longest red redM b hw hv₀' l₀.imp lab₀.nested lab₀.restriction
  have hM := longest_bijective redM dM zM₀ (by rw [hm₀',← hu₀]; exact l₀.imp)
  have hp₀ := Toral.relative red redM h p hn hi (fixed_embedding hθ) b lab₀
  have ha₀ := fixed_count p b hw hv₀' lab₀.nested lab₀.restriction
    rank.support.signed rankM.support.signed
  have hD := (restricted c red redN d dM h p (fun _ => rfl) hθ hi tp hp₀ hy₀ hv₀ hm₀'
    l₀.imp hz₀' hc ha₀ hφ hg hjet he₀ ho₀ l₀).2
  apply invariant_diagram _ hA hM hD hd'
  rw [hc,anti_rank h p.involutive]
  have hle := a_w_le_r_w w p.involutive
  omega

end
end PhaseTwo.ManuscriptInterval
