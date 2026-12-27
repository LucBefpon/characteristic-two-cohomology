import PhaseTwo.SeparablePointParameters
import PhaseTwo.SeparablePointOpen
import PhaseTwo.SeparablePointBox
import PhaseTwo.RepJetOpen
import PhaseTwo.IntervalDimension

/-! # Each nonempty open contains an étale point with ground-valued parameters -/
namespace PhaseTwo.SeparablePoint
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
open MvPolynomial PhaseTwo.Rep PhaseTwo.Multiplicity

variable [Infinite K] [CharP L 2] [IsAlgClosed L] [IsDomain (L ⊗[K] A)]
    [Algebra.FiniteType K A]

theorem chart_point (x₀ : L ⊗[K] A →ₐ[L] L) [Module.Finite L (tangentSpace x₀)]
    (hs : InfSmooth L (L ⊗[K] A)) {a : L ⊗[K] A} (ha : a ≠ 0) :
    ∃ (x : L ⊗[K] A →ₐ[L] L) (n : ℕ) (v : Fin n → A) (u : Fin n → K),
      x a ≠ 0 ∧ JetAt (parameters L v) x ∧ ∀ i, x (1 ⊗ₜ[K] v i) = algebraMap K L (u i) := by
  obtain ⟨n,v,hb⟩ := chart x₀
  let f := parameters (K := K) L v
  have hj : JetAt f x₀ := jet_inverse hs hb
  obtain ⟨t,ht,ho⟩ := jet_open hj
  have ht' : t ≠ 0 := fun h => one_ne_zero (ht.symm.trans (h ▸ map_zero x₀))
  obtain ⟨r,hr,h⟩ := open_image f (Interval.jet_injective hj) (mul_ne_zero ha ht')
  obtain ⟨u,hu⟩ := base_point (K := K) hr
  obtain ⟨x,hx,hn⟩ := h _ hu
  rw [map_mul] at hn
  refine ⟨x,n,v,u,left_ne_zero_of_mul hn,ho x (right_ne_zero_of_mul hn),fun i => ?_⟩
  have e := DFunLike.congr_fun hx (X i)
  rw [AlgHom.comp_apply,aeval_X] at e
  exact (congrArg x (aeval_X (R := L) (fun i => (1:L) ⊗ₜ[K] v i) i)).symm.trans e

end
end PhaseTwo.SeparablePoint
