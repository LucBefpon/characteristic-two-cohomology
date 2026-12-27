import PhaseTwo.ManuscriptEarlyLocalGaugeSlope
import PhaseTwo.ManuscriptEarlyLocalClear

/-! # The gauge gives an actual pullback of polynomial cochains -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Gauge
open CharTwo.AffineGroup
open scoped TensorProduct

variable {S : Type} [CommRing S] [Algebra K S]
    {G : AffineGroup K A} (D : Differential K B) (g : G.Point B) (s : A →ₗ[K] B)

open MvPolynomial
variable [CharP K 2] [Algebra.FiniteType K A]

theorem vector_at (y : G.lie) : G.vector (G.model.atVector y) = y.val.lin := by
  have h : G.model.atVector y = G.ofVector y.val.lin := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [G.ofVector_X,G.coordLift_apply]
    exact G.model.atVector_X y i
  rw [h]
  exact G.vector_ofVector (show DerivesAt (1 : G.Point K) y.val.lin from y.property)

theorem vector_after (q : B →ₐ[K] S) (p : G.Q →ₐ[K] B) :
    G.vector (q.comp p) = q.toLinearMap.comp (G.vector p) := rfl

def onQ (p : G.Q →ₐ[K] B) : G.Q →ₐ[K] B := G.ofVector (field D g (G.vector p))

theorem onQ_vector (p : G.Q →ₐ[K] B) :
    G.vector (onQ D g p) = field D g (G.vector p) :=
  G.vector_ofVector (field_derives D g (G.vector p) (G.vector_derives p))

theorem onQ_chain (p : G.Q →ₐ[K] B) (h : ∀ a, p (G.polyD.d a) = D.d (p a))
    (a : G.Q) : onQ D g p (G.polyD.d a) = D.d (onQ D g p a) := by
  have hp : D.d.toLinearMap.comp (G.vector p) = G.conv (G.vector p) (G.vector p) :=
    LinearMap.ext fun b => (h (G.linearJet b)).symm.trans (G.vector_square p b)
  have hh := field_square D g (G.vector p) hp
  rw [← onQ_vector] at hh
  have hx (i : G.Index) : onQ D g p (G.polyD.d (X i)) =
      1 * D.d (onQ D g p (X i)) := by
    rw [one_mul,← G.linearJet_coordLift,G.vector_square,← hh]
    rfl
  simpa only [one_mul] using Germ.chain_ext (D := G.polyD) (E := D) (onQ D g p) 1 hx a

theorem onQ_point (q : B →ₐ[K] K) (hq : ∀ b, q (D.d b) = 0)
    (hg : q.toLinearMap.comp g.eval.toLinearMap = (1 : G.Point K).eval.toLinearMap)
    (p : G.Q →ₐ[K] B) : q.comp (onQ D g p) = q.comp p := by
  apply G.vector_injective
  rw [vector_after,vector_after,onQ_vector,at_point D g _ q hq hg]

end Gauge

end
end PhaseTwo.Manuscript.Local
