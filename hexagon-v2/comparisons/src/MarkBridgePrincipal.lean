import MarkBridgeInterval

/-!
# A pair of marked arrows for a given square of principal opens

Here the restrictions can be arbitrary algebra maps. Two certificates,
the equation of the square and the marks suffice. This is the form to
use before any of the surjectivity clauses of AtMarks are available.
-/
namespace MarkBridge
noncomputable section
open CharTwo.OrbitOpen PhaseTwo.Chart PhaseTwo.Etale
open PhaseTwo.ManuscriptInterval PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {x : B →ₐ[K] K} {y : T →ₐ[K] K}

private theorem ambient_marks {a : A} {d : S} {z : Localization.Away (q d) →ₐ[K] K}
    {F : Localization.Away a →ₐ[K] Localization.Away d}
    {H : Localization.Away (p a) →ₐ[K] Localization.Away (q d)}
    (hz : z.comp (loc K (q d)) = y) (hm : (z.comp H).comp (loc K (p a)) = x)
    (sq : H.comp (restrictOpen p a) = (restrictOpen q d).comp F) :
    (z.comp (restrictOpen q d)).comp (loc K d) = y.comp q ∧
      ((z.comp (restrictOpen q d)).comp F).comp (loc K a) = x.comp p := by
  have hq : (z.comp (restrictOpen q d)).comp (loc K d) = y.comp q := by
    rw [AlgHom.comp_assoc, restrictOpen_loc, ← AlgHom.comp_assoc, hz]
  have hp : ((z.comp (restrictOpen q d)).comp F).comp (loc K a) = x.comp p := by
    rw [AlgHom.comp_assoc z, ← sq, ← AlgHom.comp_assoc, AlgHom.comp_assoc,
      restrictOpen_loc, ← AlgHom.comp_assoc, hm]
  exact ⟨hq, hp⟩

/-- The nonvanishing conditions, point equations and two certificates
are exactly the corresponding entries of an unpacked Principal witness.
Even without the lifting part of Cartesian, the completed square has it. -/
theorem marked_arrows {a : A} {d : S} {z : Localization.Away (q d) →ₐ[K] K}
    {F : Localization.Away a →ₐ[K] Localization.Away d}
    {H : Localization.Away (p a) →ₐ[K] Localization.Away (q d)}
    (hx : x (p a) ≠ 0) (hy : y (q d) ≠ 0)
    (hz : z.comp (loc K (q d)) = y) (hm : (z.comp H).comp (loc K (p a)) = x)
    (sq : H.comp (restrictOpen p a) = (restrictOpen q d).comp F)
    (hc : Certificate F) (hc' : Certificate H) :
    ∃ (U : Arrow (Germ.eval (x.comp p)) (Germ.eval (y.comp q)))
      (V : Arrow (Germ.eval x) (Germ.eval y)),
      IsLocalHom U.f.toRingHom ∧ IsLocalHom V.f.toRingHom ∧
      U.f.comp (awayGerm (x.comp p) (a := a) hx) =
        (awayGerm (y.comp q) (a := d) hy).comp F ∧
      V.f.comp (awayGerm x hx) = (awayGerm y hy).comp H ∧
      V.f.comp (germMap p (q := x) rfl) = (germMap q (q := y) rfl).comp U.f ∧
      Cartesian (Formal.iso U).toAlgHom (completedMap (p := p) (x := x) rfl)
        (Formal.iso V).toAlgHom (completedMap (p := q) (x := y) rfl) ∧
      ∀ b, adicAlong V (adicMap (p := p) (x := x) rfl b) =
        adicMap (p := q) (x := y) rfl (adicAlong U b) := by
  obtain ⟨hq, hp⟩ := ambient_marks hz hm sq
  obtain ⟨U, hU, hF, _⟩ := chart_germ (a := a) (d := d) (x := x.comp p) (y := y.comp q)
    hx hy hq hp hc
  obtain ⟨V, hV, hH, _⟩ := chart_germ hx hy hz hm hc'
  have he := local_square (p := p) (q := q) (x := x) (y := y)
    (u := x.comp p) (w := y.comp q) rfl rfl hx hy hx hy sq hF hH
  exact ⟨U, V, hU, hV, hF, hH, he, completion_cartesian rfl rfl he, adic_square rfl rfl he⟩

/-- Direct specialization to the release's predicate, retaining all the
open certificates and the induced maps. The restrictions need not be
presented by polynomials. Only the local lifting statement uses an extra
condition, which the interval's AtMarks already supplies. -/
theorem of_principal (h : Principal p q x y) :
    ∃ (a : A) (d : S) (z : Localization.Away (q d) →ₐ[K] K)
      (F : Localization.Away a →ₐ[K] Localization.Away d)
      (H : Localization.Away (p a) →ₐ[K] Localization.Away (q d))
      (U : Induced (x.comp p) (y.comp q) (z.comp (restrictOpen q d)) F)
      (V : Induced x y z H),
      Cartesian F (restrictOpen p a) H (restrictOpen q d) ∧
      IsLocalHom (germMap p (q := x) rfl).toRingHom ∧
      IsLocalHom (germMap q (q := y) rfl).toRingHom ∧
      V.arrow.f.comp (germMap p (q := x) rfl) =
        (germMap q (q := y) rfl).comp U.arrow.f ∧
      (Function.Surjective q → Cartesian U.arrow.f (germMap p (q := x) rfl)
        V.arrow.f (germMap q (q := y) rfl)) ∧
      Cartesian (Formal.iso U.arrow).toAlgHom (completedMap (p := p) (x := x) rfl)
        (Formal.iso V.arrow).toAlgHom (completedMap (p := q) (x := y) rfl) ∧
      ∀ b, adicAlong V.arrow (adicMap (p := p) (x := x) rfl b) =
        adicMap (p := q) (x := y) rfl (adicAlong U.arrow b) := by
  obtain ⟨a, d, z, F, H, hx, hy, hz, hm, sq, hc, hf, hj, hc', hf', hj'⟩ := h
  obtain ⟨hq, hp⟩ := ambient_marks hz hm sq.square
  let U := induce (u := x.comp p) (w := y.comp q) (a := a) (d := d) hx hy hq hp hc hf hj
  let V := induce hx hy hz hm hc' hf' hj'
  have he := local_square (p := p) (q := q) (x := x) (y := y)
    (u := x.comp p) (w := y.comp q) rfl rfl hx hy hx hy sq.square U.equation V.equation
  exact ⟨a, d, z, F, H, U, V, sq, point_local (Formal.local_point rfl),
    point_local (Formal.local_point rfl), he,
    fun hs => local_cartesian hs rfl rfl hx hy hx hy sq U.equation V.equation,
    completion_cartesian rfl rfl he, adic_square rfl rfl he⟩

end
end MarkBridge

#print axioms MarkBridge.marked_arrows
#print axioms MarkBridge.of_principal
