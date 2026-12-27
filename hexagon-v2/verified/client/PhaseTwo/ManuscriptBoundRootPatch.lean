import PhaseTwo.ManuscriptBoundRootRegular

/-! # Corollary 10.3, density of regular torus conjugates -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

variable [Infinite K] [Algebra.FiniteType K A] {t : TorusPoints K r} {b z : A}

theorem regular_patch_test (s : T.SelfCentralizing) (h : T.RegularAd t) (ht : T.τ.range ≤ H)
    (hz : ∀ g ∈ H, ∀ x ∈ T.τ.range, (g⁻¹*x*g).eval z = 0) :
    Tests H (G.regularR (T.τ t) z) := by
  intro R _ _ e hn p hp hs hq
  obtain ⟨x,hx,hm,he⟩ := toral_lift T hn hp
  let u := base R (T.τ t)
  have hut : InSubgroup T.τ.range u := InSubgroup.base_mem ⟨t,rfl⟩
  have hu : InSubgroup H u := fun a ha => hut a (fun y hy => ha _ (ht hy))
  have hx' : InSubgroup H x := fun a ha => hm a (fun y hy => ha _ (ht hy))
  let y := p⁻¹*x*(u*p*u⁻¹)
  refine ⟨y,?_,(hs.inv.mul hx').mul ((hu.mul hs).mul hu.inv),?_,?_⟩
  · simp only [y,map_mul,map_inv,hp,hx,inv_one,mul_one,mul_inv_cancel]
  · change (Point.extend y.eval (G.generic * base A (T.τ t))).eval z = 0
    rw [map_mul,extend_generic,extend_base]
    have hy : y*u = p⁻¹*(x*u)*p := by simp only [y,mul_assoc,inv_mul_cancel,mul_one]
    rw [hy]
    exact (hm.mul hut).conjugation hs hz
  intro L hL hf
  obtain ⟨v,hv⟩ := hL.derives hp
  obtain ⟨w,hw⟩ := hL.derives hx
  have hd := (((hv.inv hL).mul hL hw).mul hL (hv.conjugate_by (T.τ t))).zero hf
  have hw0 := ad_delta_zero T (hw.inside hm) hd
  rw [hw0,add_zero,neg_add_eq_zero] at hd
  apply hv.zero_of_surjective hq
  apply toral_zero (s _ (regular_fixed T h hd.symm))
  intro i
  rw [← hv.value,← he,hw.value,hw0]
  rfl

theorem regular_patch (s : T.SelfCentralizing) (h : T.RegularAd t)
    (hc : G.Connected (H : Set (G.Point K))) (ht : T.τ.range ≤ H)
    (hb : (T.τ t).eval b ≠ 0) (hz : ∀ g ∈ conjugatePatch H T.τ.range b, g.eval z = 0) :
    ∀ g ∈ H, g.eval z = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  have hzero (g) (hg : g ∈ H) (d) (hd : d ∈ T.τ.range) : (g⁻¹*d*g).eval z = 0 := by
    have hp : b * (conjugate g).pull z ∈ vanishIdeal (T.τ.range : Set (G.Point K)) := by
      intro x hx
      rw [map_mul,← Hom.point_eval,conjugate_at]
      by_cases he : x.eval b = 0
      · rw [he,zero_mul]
      rw [hz _ ⟨g,hg,x,⟨hx,he⟩,rfl⟩,mul_zero]
    rw [← conjugate_at,Hom.point_eval]
    exact (T.connected_points.prime.mem_or_mem hp).resolve_left (fun h => hb (h _ ⟨t,rfl⟩)) d hd
  intro g hg
  have hev := (regular_patch_test s h ht hzero).vanish hc (g*(T.τ t)⁻¹)
    (H.mul_mem hg (H.inv_mem (ht ⟨t,rfl⟩)))
  change G.regular (G.regularR (T.τ t) z) (g*(T.τ t)⁻¹) = 0 at hev
  rwa [G.regular_right,inv_mul_cancel_right,G.regular_apply] at hev

end
end PhaseTwo.ManuscriptBound
