import PhaseTwo.ManuscriptLinearDomain
import PhaseTwo.ManuscriptLinearGroup

/-! # Section 12, the graded cohomology presentation for GLₙ -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.ManuscriptLinearGroup

def allEquations (K : Type) [Field K] (n : ℕ) : Ideal (Poly n K) :=
  Ideal.span (glSquareZeroRel K n ∪
    {x | ∃ j, 1 ≤ j ∧ j ≤ n ∧ x = glCharCoeff K n j})

variable (K) [CharP K 2] (n : ℕ)

/-- The full system and the selected scalar coefficients define the
same ideal before taking radicals, in every size. -/
theorem scalar_rule : allEquations K n = ideal K n := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro x (hx|⟨j,hj,hb,rfl⟩)
    · exact Ideal.subset_span (.inl hx)
    let := (Ideal.Quotient.isDomain_iff_prime _).mpr (prime K n)
    let := charP_of_injective_algebraMap (algebraMap K (Ring K n)).injective 2
    let φ := (project K n).toRingHom
    have h : ideal K n ≤ RingHom.ker φ := fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr hp
    have hr := relations (K := K) ((eval_ideal φ).mp h)
    have hs := hr.scalar j hj hb
    rw [scalar _ hb,show (glGenMatrix K n).map φ = φ.mapMatrix (glGenMatrix K n) from rfl,
      RingHom.mapMatrix_apply,Matrix.charpoly_map,Polynomial.coeff_map] at hs
    exact Ideal.Quotient.eq_zero_iff_mem.mp hs
  rintro x (hx|⟨j,hj,rfl⟩)
  · exact Ideal.subset_span (.inl hx)
  exact Ideal.subset_span (.inr ⟨j,hj.bounds.1,hj.bounds.2,rfl⟩)

variable [IsAlgClosed K]

theorem defining_ideal : ideal K n = vanishing K n := by
  refine le_antisymm (le_iInf fun Y => le_iInf fun hY => contained K hY) ?_
  intro p hp
  have hr : p ∈ (ideal K n).radical := by
    apply (Vertex.vanishes_iff_radical K _ _).mp
    intro φ hφ
    let Y := (glGenMatrix K n).map φ
    have he : Y * Y = 0 := ((eval_ideal φ.toRingHom).mp hφ).1
    have heq : eval K Y = φ := by
      ext ⟨i,j⟩
      exact MvPolynomial.aeval_X _ _
    rw [← heq]
    exact (iInf_le_of_le Y (iInf_le _ he) : vanishing K n ≤ RingHom.ker (eval K Y).toRingHom) hp
  rwa [(prime K n).radical] at hr

theorem linear_presentation :
    (allEquations K n = ideal K n) ∧ (ideal K n).IsPrime ∧
    ∃ E : (Poly n K ⧸ ideal K n) ≃ₐ[K] Untwist K (group K n).FirstExt,
      (∀ (d : ℕ) (x : Poly n K ⧸ ideal K n), E x ∈ Untwist.sub ((group K n).FirstExtq (2*d)) ↔
        ∃ p : Poly n K, p.IsHomogeneous d ∧ Ideal.Quotient.mk (ideal K n) p = x) ∧
      (∀ d : ℕ, (group K n).FirstExtq (2*d+1) = ⊥) ∧
      (∀ p : Poly n K, ((reductive K n).extEvaluation
        (Untwist.val (E (Ideal.Quotient.mk (ideal K n) p)))).val = (restrict K n p)^2) := by
  have h := defining_ideal K n
  exact ⟨scalar_rule K n,prime K n,equiv K n _ h,degree K n _ h,odd_zero K n,evaluation K n _ h⟩

end
end PhaseTwo.ManuscriptLate.LinearCone
