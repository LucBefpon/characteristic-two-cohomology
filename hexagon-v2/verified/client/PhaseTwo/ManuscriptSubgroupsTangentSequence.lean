import PhaseTwo.ManuscriptSubgroupsTangentLift

/-! # Corollary 10.3, preserving the first two coefficients -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets PhaseTwo.ManuscriptBound
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {n : ℕ}

namespace Jet

/-- A compatible lift retaining the first derivative. -/
theorem sequence (f : T →ₐ[K] R) (i : T →ₐ[K] S) (a : R →ₐ[K] K) (b : S →ₐ[K] K)
    (hr : SmoothAt a) (hs : SmoothAt b)
    (hf : ∀ x : T →ₐ[K] Trunc K 2, (DualTest.origin K K).comp x = a.comp f →
      ∃ y : R →ₐ[K] Trunc K 2, (DualTest.origin K K).comp y = a ∧ y.comp f = x)
    (d : R →ₐ[K] Trunc K 2) (e : S →ₐ[K] Trunc K 2)
    (hd : (DualTest.origin K K).comp d = a) (he : (DualTest.origin K K).comp e = b)
    (h : d.comp f = e.comp i) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (D : R →ₐ[K] Trunc K n) (E : S →ₐ[K] Trunc K n),
      (origin K K (by omega : 0 < n)).comp D = a ∧
      (origin K K (by omega : 0 < n)).comp E = b ∧ D.comp f = E.comp i ∧
      ∀ r j, j < 2 → read K K n j (D r) = read K K 2 j (d r) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨d,e,hd,he,h,fun _ _ _ => rfl⟩
  | succ n hn ih =>
    obtain ⟨u,v,hu,hv,hc,hj⟩ := ih
    obtain ⟨D,hD⟩ := hr _ hn u hu
    obtain ⟨E,hE⟩ := hs _ hn v hv
    have h₁ := (origin_step hD (by omega)).trans hu
    have h₂ := (origin_step hE (by omega)).trans hv
    have h₃ : (truncate K n).comp (D.comp f) = (truncate K n).comp (E.comp i) := by
      rw [← AlgHom.comp_assoc,hD,← AlgHom.comp_assoc,hE,hc]
    obtain ⟨D',hD',hDE⟩ := correct hn f D (E.comp i) h₃ a h₁ hf
    have hu' := hD'.trans hD
    refine ⟨D',E,(origin_step hu' (by omega)).trans hu,h₂,hDE,fun r j h => ?_⟩
    rw [← read_truncate (show j < n by omega),show truncate K n (D' r) = u r from
      DFunLike.congr_fun hu' r,hj _ _ h]

end Jet

end
end PhaseTwo.ManuscriptSubgroups
