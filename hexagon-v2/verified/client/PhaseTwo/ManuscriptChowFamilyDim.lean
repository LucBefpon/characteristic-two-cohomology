import PhaseTwo.ManuscriptChowParams
import PhaseTwo.ManuscriptChowRational

/-!
# Dimension of the integral families giving nonzero face relations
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

theorem EndAt.fiber_equiv (e : EndAt r t c I) :
    Nonempty ((R ⧸ I) ≃ₐ[F] (A ⧸ Ideal.span {delta t c})) := by
  let q := Ideal.Quotient.mkₐ F (Ideal.span {delta t c})
  let u := q.comp r
  have hu : Function.Surjective u := by
    intro y
    obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mkₐ_surjective _ _) y
    obtain ⟨x,hx⟩ := e.onto z
    refine ⟨x,Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [show u x = q (r x) from rfl,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  have hk : I = RingHom.ker u := by
    ext x
    rw [e.ker,RingHom.mem_ker]
    exact Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [hk]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective hu⟩

theorem EndAt.dimension [Algebra.FiniteType F A] [IsDomain A] (e : EndAt r t c I)
    (hi : I ≠ ⊤) : trdeg F A = trdeg F (R ⧸ I) + 1 := by
  let J := Ideal.span {delta t c}
  let := Ideal.Quotient.nontrivial_iff.mpr hi
  obtain ⟨u⟩ := e.fiber_equiv
  let : Nontrivial (A ⧸ J) := u.injective.nontrivial
  have hj : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  rw [u.trdeg_eq]
  apply le_antisymm (hypersurface F _ hj)
  have hn : ¬Function.Injective (Ideal.Quotient.mkₐ F J) := by
    intro h
    have hx : delta t c = 0 := h (by
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
    exact one_ne_zero (e.regular 1 (by rw [hx,zero_mul]))
  have hd := dimension_drop _ (Ideal.Quotient.mkₐ_surjective F J) hn
  obtain ⟨n,hn⟩ := lt_aleph0.mp (show trdeg F (A ⧸ J) < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
  change trdeg F (A ⧸ J) + 1 ≤ trdeg F A
  rw [hn,Cardinal.natCast_add_one_le_iff]
  exact hn ▸ hd

end
end PhaseTwo.ManuscriptChow
