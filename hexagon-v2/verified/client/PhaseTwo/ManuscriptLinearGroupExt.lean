import PhaseTwo.ManuscriptLinearGroupCentral
import PhaseTwo.ManuscriptEarlySpecialEmbedding

/-! # Self-Ext of GLₙ via the square map -/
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

open _root_.PhaseTwo.Manuscript.Special
variable [CharP K 2] [IsAlgClosed K]

/-- Squaring in the ordinary cone, with values in the inverse
Frobenius twist of the injective-resolution self-Ext algebra. -/
def square : (group K n).Cone →ₐ[K] Untwist K (group K n).FirstExt :=
  (Untwist.equiv (group K n).barExt).toAlgHom.comp (squareEmbedding (reductive K n))

theorem square_eval (x : (group K n).Cone) :
    ((reductive K n).extEvaluation (Untwist.val (square K n x))).val = x^2 := by
  change ((reductive K n).extEvaluation ((group K n).barExt
    (Untwist.val (squareEmbedding (reductive K n) x)))).val = _
  rw [Reductive.extEvaluation_bar]
  exact Manuscript.Special.square_eval (reductive K n) x

theorem square_bijective : Function.Bijective (square K n) := by
  refine ⟨(Untwist.equiv (group K n).barExt).injective.comp
    (square_injective (reductive K n)),?_⟩
  intro x
  have hx := Set.ext_iff.mp (all_squares K n)
    ((reductive K n).extEvaluation (Untwist.val x)).val
  obtain ⟨y,hy⟩ := hx.mp ⟨Untwist.val x,rfl⟩
  refine ⟨y,(Untwist.of K (group K n).FirstExt).symm.injective
    ((reductive K n).extEvaluation.injective (Subtype.ext ?_))⟩
  exact (square_eval K n y).trans hy

def squareEquiv : (group K n).Cone ≃ₐ[K] Untwist K (group K n).FirstExt :=
  AlgEquiv.ofBijective _ (square_bijective K n)

theorem square_act (g : (group K n).Point K) (x : (group K n).Cone) :
    ((group K n).extUntwist (smooth K n)).act g (square K n x) =
    square K n (((group K n).coneAction (smooth K n)).act g x) := by
  have h := (group K n).untwistBar (smooth K n)
  have he (a : (group K n).Cone) :
      Untwist.equiv (group K n).barExt.symm (square K n a) =
      squareEmbedding (reductive K n) a := by
    apply (Untwist.of K (group K n).H).symm.injective
    exact (group K n).barExt.symm_apply_apply _
  apply (Untwist.equiv (group K n).barExt.symm).injective
  rw [← h.act,he,he]
  exact Manuscript.Special.square_act (reductive K n) g x

theorem square_equivariant : ((group K n).coneAction (smooth K n)).Equivariant
    ((group K n).extUntwist (smooth K n)) (square K n) :=
  AlgebraAction.equivariant_of_points
    ((group K n).separating_of_smooth (smooth K n)) (square_act K n)

end
end PhaseTwo.ManuscriptLinearGroup
