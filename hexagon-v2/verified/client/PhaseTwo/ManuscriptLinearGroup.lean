import PhaseTwo.ManuscriptLinearGroupCone
import PhaseTwo.ManuscriptLinearGroupDegrees

/-! # The ordinary square-zero ring as inverse-twisted cohomology of GLₙ -/
namespace PhaseTwo.ManuscriptLinearGroup
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Chart MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable (K : Type) [Field K] (n : ℕ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable [CharP K 2] [IsAlgClosed K] (I : Ideal (Poly K n)) (hI : I = vanishing K n)

/-- Identify the coordinate ring defined by the reduced vanishing
ideal with the intrinsic Lie cone. -/
def cone (hI : I = vanishing K n) : (Poly K n ⧸ I) ≃ₐ[K] (group K n).Cone :=
  (Ideal.quotientEquivAlgOfEq K (hI.trans (restrict_ker K n).symm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (restrict_surjective K n))

theorem cone_mk (p : Poly K n) :
    cone K n I hI (Ideal.Quotient.mk I p) = restrict K n p := by
  rw [cone,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

def equiv (hI : I = vanishing K n) : (Poly K n ⧸ I) ≃ₐ[K] Untwist K (group K n).FirstExt :=
  (cone K n I hI).trans (squareEquiv K n)

theorem evaluation (p : Poly K n) :
    ((reductive K n).extEvaluation
      (Untwist.val (equiv K n I hI (Ideal.Quotient.mk I p)))).val = (restrict K n p)^2 := by
  rw [equiv,AlgEquiv.trans_apply,cone_mk]
  exact square_eval K n _

theorem evaluation_at (p : Poly K n) (f : (group K n).Cone →ₐ[K] K) :
    f ((reductive K n).extEvaluation
      (Untwist.val (equiv K n I hI (Ideal.Quotient.mk I p)))).val =
    (evalMatrix ((natural K n).coneMatrix (basis K n) f) p)^2 := by
  rw [evaluation,map_pow,restrict_apply]

theorem degree (d : ℕ) (x : Poly K n ⧸ I) :
    equiv K n I hI x ∈ Untwist.sub ((group K n).FirstExtq (2*d)) ↔
      ∃ p : Poly K n, p.IsHomogeneous d ∧ Ideal.Quotient.mk I p = x := by
  change square K n (cone K n I hI x) ∈ _ ↔ _
  rw [square_degree,restrict_degree]
  exact exists_congr fun p => and_congr_right fun _ => by
    rw [← cone_mk K n I hI,(cone K n I hI).injective.eq_iff]

include hI in
/-- TeX 4018–4022, reduction of the graded self-Ext presentation
to the ordinary vanishing ideal, without assuming a generator theorem. -/
theorem presentation :
    ∃ e : (Poly K n ⧸ I) ≃ₐ[K] Untwist K (group K n).FirstExt,
      (∀ (d : ℕ) (x : Poly K n ⧸ I), e x ∈ Untwist.sub ((group K n).FirstExtq (2*d)) ↔
        ∃ p : Poly K n, p.IsHomogeneous d ∧ Ideal.Quotient.mk I p = x) ∧
      (∀ d : ℕ, (group K n).FirstExtq (2*d+1) = ⊥) :=
  ⟨equiv K n I hI,degree K n I hI,odd_zero K n⟩

end
end PhaseTwo.ManuscriptLinearGroup
