import PhaseTwo.RegularLiftCorrection
import PhaseTwo.CoverCommutator

/-!
# Multiplicative lifting over a square-zero ideal

The parameter group has perfect geometric points and vanishing
regular two-cohomology with trivial scalar coefficients. The target
homomorphism is a central isogeny with smooth source.
-/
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

theorem correct_mul {P Q : Type} [Group P] [Group Q] {f a : P → Q}
    (hc : ∀ x, a x ∈ Subgroup.center Q)
    (he : ∀ x y, a x * a y = defect f (x,y) * a (x*y)) (x y : P) :
    (a (x*y))⁻¹ * f (x*y) = ((a x)⁻¹ * f x) * ((a y)⁻¹ * f y) := by
  have hy := Subgroup.mem_center_iff.mp ((Subgroup.center Q).inv_mem (hc y))
  calc
    _ = (a x * a y)⁻¹ * (f x * f y) := by rw [he,defect]; group
    _ = (a y)⁻¹ * ((a x)⁻¹ * f x) * f y := by group
    _ = _ := by rw [← hy, mul_assoc ((a x)⁻¹ * f x)]

theorem Splits.lift_square (h : Splits X) (hx : _root_.commutator (X.Point E) = ⊤)
    (hs : Y.Smooth) {π : Y.Hom G} (hπ : CentralIsogeny π)
    (i : E →+* R) {p : R →ₐ[L] S} (hp : Function.Surjective p) (hq : RingHom.ker p ^ 2 = ⊥)
    (g : X.Point E →* G.Point R) (hg : Family (points X) i g)
    (f : X.Point E →* Y.Point S) (hf : Family (points X) (p.toRingHom.comp i) f)
    (he : ∀ s, π.point (f s) = Point.extend p (g s)) :
    ∃ z : X.Point E →* Y.Point R, Family (points X) i z ∧
      (∀ s, π.point (z s) = g s) ∧ ∀ s, Point.extend p (z s) = f s := by
  obtain ⟨t,ht,h₁,h₂⟩ := regular_lift hs hp hq π hg hf
    (CoverCommutator.lift_map hπ hx p g f he)
  obtain ⟨a,ha,hu,hv,he'⟩ := h.correct hq hπ ht
    (defect_trivial (Point.extend p) h₂) (defect_trivial π.point h₁)
  let z := MonoidHom.mk' (fun s => (a s)⁻¹ * t s)
    (correct_mul (fun s => hπ.central R _ (hv s)) he')
  refine ⟨z,ha.inv.mul ht,fun s => ?_,fun s => ?_⟩
  · change π.point ((a s)⁻¹ * t s) = _
    rw [map_mul,map_inv,hv,inv_one,one_mul,h₁]
  change Point.extend p ((a s)⁻¹ * t s) = _
  rw [map_mul,map_inv,hu,inv_one,one_mul,h₂]

end
end PhaseTwo.RegularLift
