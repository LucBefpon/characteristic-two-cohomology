import SchemeMarkedCharts
import PhaseTwo.ManuscriptIntervalSingle

/-!
# A fixed restriction of principal opens on the two local rings

The maps out of the four principal open rings are the canonical maps into
the localizations at the given marks. The surjectivity of the residual
restriction lets a test map invert all denominators on the closed product.
-/
namespace MarkBridge
noncomputable section

open CharTwo.OrbitOpen PhaseTwo.Chart PhaseTwo.Etale
open PhaseTwo.ManuscriptInterval PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B S T W : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] [CommRing W] [Algebra K W]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T}
    {u : A →ₐ[K] K} {x : B →ₐ[K] K} {w : S →ₐ[K] K} {y : T →ₐ[K] K}

theorem away_ext {a : A} (ha : u a ≠ 0) {f g : Stalk u →ₐ[K] W}
    (h : f.comp (awayGerm u ha) = g.comp (awayGerm u ha)) : f = g := by
  apply Formal.local_ext
  rw [← awayGerm_comp ha, ← AlgHom.comp_assoc, h, AlgHom.comp_assoc, awayGerm_comp]

theorem restrict_germ (hu : x.comp p = u) {a : A} (ha : u a ≠ 0) (hx : x (p a) ≠ 0) :
    (germMap p hu).comp (awayGerm u ha) = (awayGerm x hx).comp (restrictOpen p a) := by
  apply loc_ext
  rw [AlgHom.comp_assoc, awayGerm_comp, AlgHom.comp_assoc, restrictOpen_loc,
    ← AlgHom.comp_assoc, awayGerm_comp]
  exact AlgHom.ext (germMap_base p hu)

/-- A surjective restriction is still surjective on the actual local rings. -/
theorem germ_surjective (hp : Function.Surjective p) (hu : x.comp p = u) :
    Function.Surjective (germMap p hu) := by
  intro t
  obtain ⟨d, b, hd, hb⟩ := numerator x t
  obtain ⟨a, rfl⟩ := hp d
  obtain ⟨c, rfl⟩ := hp b
  have h : u a ≠ 0 := by
    rw [← hu, AlgHom.comp_apply, hd]
    exact one_ne_zero
  obtain ⟨e, he⟩ := (η_unit u h).pow 2
  let v := (↑(e⁻¹) : Stalk u) * η u c
  have hv : η u a ^ 2 * v = η u c := by
    dsimp only [v]
    rw [← he, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨v, ?_⟩
  apply ((η_unit x (show x (p a) ≠ 0 by rw [hd]; exact one_ne_zero)).pow 2).mul_right_inj.mp
  rw [hb, ← germMap_base p hu, ← map_pow, ← map_mul, hv, germMap_base]

/-- A test map on the smaller open, already compatible on the larger
local ring, has a unique extension to the smaller local ring. -/
theorem extend_germ (hq : Function.Surjective q) (hw : y.comp q = w)
    {d : S} (hd : w d ≠ 0) (hy : y (q d) ≠ 0)
    (b : Localization.Away (q d) →ₐ[K] W) (r : Stalk w →ₐ[K] W)
    (hb : b.comp (restrictOpen q d) = r.comp (awayGerm w hd)) :
    ∃! L : Stalk y →ₐ[K] W, L.comp (awayGerm y hy) = b := by
  let c := b.comp (loc K (q d))
  have hc : c.comp q = r.comp (η w) := by
    dsimp only [c]
    rw [AlgHom.comp_assoc, ← restrictOpen_loc, ← AlgHom.comp_assoc, hb,
      AlgHom.comp_assoc, awayGerm_comp]
  have hunit : ∀ t : Den y, IsUnit (c t) := by
    intro t
    obtain ⟨s, hs⟩ := hq t.val
    have hs' : w s ≠ 0 := by
      rw [← hw, AlgHom.comp_apply, hs]
      exact t.property
    rw [← hs, ← AlgHom.comp_apply, hc]
    exact (η_unit w hs').map r
  let L : Stalk y →ₐ[K] W := IsLocalization.liftAlgHom (M := Den y) (f := c) hunit
  have he : L.comp (awayGerm y hy) = b := by
    apply loc_ext
    rw [AlgHom.comp_assoc, awayGerm_comp]
    exact AlgHom.ext fun t =>
      IsLocalization.lift_eq (M := Den y) (S := RingAt y) (g := c.toRingHom) hunit t
  exact ⟨L, he, fun _ h => away_ext hy (h.trans he.symm)⟩

variable {a : A} {d : S}
    {F : Localization.Away a →ₐ[K] Localization.Away d}
    {H : Localization.Away (p a) →ₐ[K] Localization.Away (q d)}
    {U : Stalk u →ₐ[K] Stalk w} {V : Stalk x →ₐ[K] Stalk y}

/-- The given maps on germs are compared through their defining equations
on the principal opens. No choice of an étale neighborhood is made here. -/
theorem local_square (hu : x.comp p = u) (hw : y.comp q = w)
    (ha : u a ≠ 0) (hd : w d ≠ 0) (hx : x (p a) ≠ 0) (hy : y (q d) ≠ 0)
    (sq : H.comp (restrictOpen p a) = (restrictOpen q d).comp F)
    (hU : U.comp (awayGerm u ha) = (awayGerm w hd).comp F)
    (hV : V.comp (awayGerm x hx) = (awayGerm y hy).comp H) :
    V.comp (germMap p hu) = (germMap q hw).comp U := by
  apply away_ext ha
  rw [AlgHom.comp_assoc, restrict_germ hu ha hx, ← AlgHom.comp_assoc, hV,
    AlgHom.comp_assoc, sq, ← AlgHom.comp_assoc, ← restrict_germ hw hd hy,
    AlgHom.comp_assoc, ← hU]
  rfl

/-- The open Cartesian square stays Cartesian in the release's test-algebra
sense at these marked localizations. The test algebra need not be local. -/
theorem local_cartesian (hq : Function.Surjective q) (hu : x.comp p = u) (hw : y.comp q = w)
    (ha : u a ≠ 0) (hd : w d ≠ 0) (hx : x (p a) ≠ 0) (hy : y (q d) ≠ 0)
    (sq : Cartesian F (restrictOpen p a) H (restrictOpen q d))
    (hU : U.comp (awayGerm u ha) = (awayGerm w hd).comp F)
    (hV : V.comp (awayGerm x hx) = (awayGerm y hy).comp H) :
    Cartesian U (germMap p hu) V (germMap q hw) := by
  refine ⟨local_square hu hw ha hd hx hy sq.square hU hV, ?_⟩
  intro W _ _ l r h
  have hopen : (l.comp (awayGerm x hx)).comp (restrictOpen p a) =
      (r.comp (awayGerm w hd)).comp F := by
    rw [AlgHom.comp_assoc, ← restrict_germ hu ha hx, ← AlgHom.comp_assoc,
      h, AlgHom.comp_assoc, hU, AlgHom.comp_assoc]
  obtain ⟨b, ⟨hb, hb'⟩, _⟩ := sq.lift _ _ hopen
  obtain ⟨L, hL, _⟩ := extend_germ hq hw hd hy b r hb'
  have h₁ : L.comp V = l := by
    apply away_ext hx
    rw [AlgHom.comp_assoc, hV, ← AlgHom.comp_assoc, hL, hb]
  have h₂ : L.comp (germMap q hw) = r := by
    apply away_ext hd
    rw [AlgHom.comp_assoc, restrict_germ hw hd hy, ← AlgHom.comp_assoc, hL, hb']
  exact ⟨L, ⟨h₁, h₂⟩, fun _ e => cancel_quotient (germ_surjective hq hw) (e.2.trans h₂.symm)⟩

end
end MarkBridge

#print axioms MarkBridge.away_ext
#print axioms MarkBridge.restrict_germ
#print axioms MarkBridge.germ_surjective
#print axioms MarkBridge.extend_germ
#print axioms MarkBridge.local_square
#print axioms MarkBridge.local_cartesian
