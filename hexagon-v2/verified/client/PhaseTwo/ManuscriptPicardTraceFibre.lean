import PhaseTwo.ManuscriptPicardRegularFibre
import PhaseTwo.ManuscriptPicardUFormula

/-!
# Scheme-theoretic equations for the unipotent variety

Over the geometric field, suppose a family of trace equations
has the correct set of closed points. It suffices to know the
complete intersection and smoothness hypotheses about this fibre.
The argument proves that the fibre is reduced and normal, and that
the equations cut out the correct functor on nonreduced algebras.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

/-- The equations may be only some of the representation traces,
for instance those of the fundamental representations. -/
structure Equations (p : ℕ) (G : AffineGroup K A) (I : Ideal A) : Prop where
  trace : ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R), TraceFiber x →
    I ≤ RingHom.ker x.eval
  support : ∀ x : G.Point K, I ≤ RingHom.ker x.eval → Power p x

namespace Equations

variable {I : Ideal A} [IsAlgClosed K] [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]

theorem radical (d : Equations p G I) : I.radical = ideal p G := by
  apply le_antisymm
  · rintro a ⟨n,hn⟩ L _ _ x hx
    apply IsNilpotent.eq_zero
    exact ⟨n,by rw [← map_pow]; exact d.trace L x hx.trace hn⟩
  intro a ha
  apply (Vertex.vanishes_iff_radical K I a).mp
  intro f hf
  exact ha K ⟨f⟩ (d.support ⟨f⟩ hf)

theorem irreducible [IsDomain (Coord p G)] (d : Equations p G I) :
    Depth.OneComponent (A ⧸ I) := by
  have hn : ∀ a, restrict p G a = 0 → IsNilpotent (Ideal.Quotient.mk I a) := by
    intro a ha
    have he : a ∈ I.radical := by rw [d.radical]; exact Ideal.Quotient.eq_zero_iff_mem.mp ha
    obtain ⟨n,hn⟩ := he
    exact ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  have hm : I ≤ ideal p G := d.radical ▸ Ideal.le_radical
  have hi : I ≠ ⊤ := by
    intro ht
    have h₁ : 1 ∈ I := ht.symm ▸ Submodule.mem_top
    have he : restrict p G 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hm h₁)
    exact one_ne_zero ((map_one _).symm.trans he)
  refine ⟨⟨⟨Ideal.Quotient.mk I 1,0,fun he => hi ((Ideal.eq_top_iff_one I).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp he))⟩⟩,?_⟩
  intro a b hab
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul] at hab
  have h : restrict p G (r*s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hm (Ideal.Quotient.eq_zero_iff_mem.mp hab))
  rw [map_mul] at h
  exact (mul_eq_zero.mp h).imp (hn r) (hn s)

theorem normal [IsDomain (Coord p G)] (d : Equations p G I) (h : Depth.LocallyPresented K (A ⧸ I)) :
    TraceCut p G ∧ IsIntegrallyClosed (Coord p G) := by
  obtain ⟨hd,hn⟩ := h.normal p d.irreducible
  have he : I = ideal p G := by
    rw [← d.radical]
    apply le_antisymm Ideal.le_radical
    rintro a ⟨n,hn⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
  refine ⟨?_,?_⟩
  · intro R _ _ x hx
    rw [on_iff, ← he]
    exact d.trace R x hx
  · unfold Coord
    rw [← he]
    exact hn

end Equations
end PhaseTwo.ManuscriptPicard.Unipotent
