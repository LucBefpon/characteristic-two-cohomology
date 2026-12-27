import PhaseTwo.ManuscriptChowFundamental
import PhaseTwo.ManuscriptChowPushLength

/-!
# Cycles of scheme-theoretic faces after decomposing a family
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

variable {r : R →ₐ[F] A} {t : A} {c : F} {I J : Ideal R} {L : Ideal A}

def baseSet (r : R →ₐ[F] A) (P : Component F R) : Submonoid A :=
  P.val.primeCompl.map r.toRingHom

def sectionIdeal (r : R →ₐ[F] A) (t : A) (c : F) (L : Ideal A) : Ideal R :=
  (cut L (delta t c)).comap r.toRingHom

theorem EndAt.section_bot (e : EndAt r t c I) : sectionIdeal r t c ⊥ = I := by
  ext x
  rw [e.ker,sectionIdeal,Ideal.mem_comap,cut,bot_sup_eq,Ideal.mem_span_singleton]
  rfl

theorem EndAt.section_bound (e : EndAt r t c I) (h : (codimThree F R).bound I)
    (L : Ideal A) : (codimThree F R).bound (sectionIdeal r t c L) := by
  apply bounded F h
  rw [← e.section_bot]
  exact Ideal.comap_mono (cut_le bot_le _)

def Leading (r : R →ₐ[F] A) (t : A) (c : F) (L : Ideal A) (z : IntegralCycles F R) : Prop :=
  ∀ P, Slope (thick (baseSet r P) (delta t c) L) (z P)

theorem Leading.unique {z w : IntegralCycles F R} (h : Leading r t c L z)
    (g : Leading r t c L w) : z = w := Finsupp.ext fun P => (h P).unique (g P)

theorem Leading.split [IsNoetherianRing A] {x : A} {z w : IntegralCycles F R}
    (h : Leading r t c (residual L x) z) (g : Leading r t c (cut L x) w) :
    Leading r t c L (z+w) := by
  intro P
  rw [Finsupp.add_apply]
  exact thick_add _ L x _ (h P) (g P)

variable [Algebra.FiniteType F R]
theorem EndAt.section_length (e : EndAt r t c I) (h : (codimThree F R).bound I)
    (L : Ideal A) (P : Component F R) :
    ∃ k : ℕ, mass (baseSet r P) (cut L (delta t c)) = k ∧
      fundamental F _ (e.section_bound h L) P = k := by
  have hs (y : A) : ∃ x, y - r.toRingHom x ∈ cut L (delta t c) := by
    obtain ⟨x,hx⟩ := e.onto y
    exact ⟨x,(show Ideal.span {delta t c} ≤ cut L (delta t c) from le_sup_right)
      (Ideal.mem_span_singleton.mpr hx)⟩
  have he := transfer_mass r.toRingHom (cut L (delta t c)) hs P.val.primeCompl
  unfold baseSet
  rw [← he]
  exact measures F _ (e.section_bound h L) P

theorem EndAt.section_leading (e : EndAt r t c I) (h : (codimThree F R).bound I)
    (reg : RegularOn (delta t c) L) :
    Leading r t c L (fundamental F _ (e.section_bound h L)) := by
  intro P
  obtain ⟨k,hk,he⟩ := e.section_length h L P
  rw [he]
  exact thick_regular _ reg hk

end
end PhaseTwo.ManuscriptChow
