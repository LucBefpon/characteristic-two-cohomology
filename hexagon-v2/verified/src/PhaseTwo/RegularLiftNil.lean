import PhaseTwo.RegularLiftSquare
import PhaseTwo.EtaleNil

/-! # Lifting a regular homomorphism through a nilpotent quotient -/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

theorem Splits.lift_order (h : Splits X) (hx : _root_.commutator (X.Point E) = ⊤)
    (hs : Y.Smooth) {π : Y.Hom G} (hπ : CentralIsogeny π) (n : ℕ)
    (i : E →+* R) {p : R →ₐ[L] S} (hp : Function.Surjective p) (hq : RingHom.ker p ^ (n+1) = ⊥)
    (g : X.Point E →* G.Point R) (hg : Family (points X) i g)
    (f : X.Point E →* Y.Point S) (hf : Family (points X) (p.toRingHom.comp i) f)
    (he : ∀ s, π.point (f s) = Point.extend p (g s)) :
    ∃ z : X.Point E →* Y.Point R, Family (points X) i z ∧
      (∀ s, π.point (z s) = g s) ∧ ∀ s, Point.extend p (z s) = f s := by
  induction n generalizing R with
  | zero =>
    have ht : RingHom.ker p ^ 2 = ⊥ :=
      le_bot_iff.mp ((Ideal.pow_le_pow_right (by decide : 0+1 ≤ 2)).trans hq.le)
    exact h.lift_square hx hs hπ i hp ht g hg f hf he
  | succ n ih =>
    obtain ⟨D,_,_,q,r,heq,hq',hr,hsq,hrn⟩ := Etale.peel hp hq
    subst p
    let g' := (Point.extend q).comp g
    obtain ⟨z,hz,hzπ,hzr⟩ := ih (q.toRingHom.comp i) hr hrn g' (hg.reduce q) hf he
    obtain ⟨w,hw,hwπ,hwq⟩ := h.lift_square hx hs hπ i hq' hsq g hg z hz hzπ
    refine ⟨w,hw,hwπ,fun s => ?_⟩
    change Point.extend r (Point.extend q (w s)) = _
    rw [hwq,hzr]

theorem Splits.lift_nilpotent (h : Splits X) (hx : _root_.commutator (X.Point E) = ⊤)
    (hs : Y.Smooth) {π : Y.Hom G} (hπ : CentralIsogeny π)
    (i : E →+* R) {p : R →ₐ[L] S} (hp : Function.Surjective p) (hq : IsNilpotent (RingHom.ker p))
    (g : X.Point E →* G.Point R) (hg : Family (points X) i g)
    (f : X.Point E →* Y.Point S) (hf : Family (points X) (p.toRingHom.comp i) f)
    (he : ∀ s, π.point (f s) = Point.extend p (g s)) :
    ∃ z : X.Point E →* Y.Point R, Family (points X) i z ∧
      (∀ s, π.point (z s) = g s) ∧ ∀ s, Point.extend p (z s) = f s := by
  obtain ⟨n,hn⟩ := hq
  exact h.lift_order hx hs hπ n i hp (by rw [pow_succ,hn,zero_mul]; rfl) g hg f hf he

end
end PhaseTwo.RegularLift
