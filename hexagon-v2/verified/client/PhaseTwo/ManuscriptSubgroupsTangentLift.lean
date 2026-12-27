import PhaseTwo.ManuscriptSubgroupsTangentDeform

/-! # Corollary 10.3, tangent surjectivity lifts compatible jets -/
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

theorem lift_derivation (f : T →ₐ[K] R) (a : R →ₐ[K] K)
    (hf : ∀ x : T →ₐ[K] Trunc K 2, (DualTest.origin K K).comp x = a.comp f →
      ∃ y : R →ₐ[K] Trunc K 2, (DualTest.origin K K).comp y = a ∧ y.comp f = x)
    (D : T →ₗ[K] K) (hD : LeibnizAt (a.comp f) D) :
    ∃ L : R →ₗ[K] K, LeibnizAt a L ∧ ∀ t, L (f t) = D t := by
  obtain ⟨x,hx,hD'⟩ := dual hD
  obtain ⟨y,hy,he⟩ := hf _ hx
  refine ⟨(DualTest.slope K K).comp y.toLinearMap,fun r s => ?_,fun t => ?_⟩
  · have hu (u : R) : DualTest.origin K K (y u) = a u := DFunLike.congr_fun hy u
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,DualTest.slope_mul,hu]
  change DualTest.slope K K ((y.comp f) t) = _
  rw [he,hD']

theorem correct (hn : 2 ≤ n) (f : T →ₐ[K] R)
    (d : R →ₐ[K] Trunc K (n+1)) (e : T →ₐ[K] Trunc K (n+1))
    (h : (truncate K n).comp (d.comp f) = (truncate K n).comp e)
    (a : R →ₐ[K] K) (ha : (origin K K (Nat.succ_pos n)).comp d = a)
    (hf : ∀ x : T →ₐ[K] Trunc K 2, (DualTest.origin K K).comp x = a.comp f →
      ∃ y : R →ₐ[K] Trunc K 2, (DualTest.origin K K).comp y = a ∧ y.comp f = x) :
    ∃ D : R →ₐ[K] Trunc K (n+1), (truncate K n).comp D = (truncate K n).comp d ∧
      D.comp f = e := by
  subst a
  obtain ⟨L,hL,hf'⟩ := lift_derivation f _ hf (change (d.comp f) e) (leibniz (by omega) h)
  refine ⟨deform (by omega) d L hL,trunc_deform _ _ _ _,AlgHom.ext fun t => ?_⟩
  rw [AlgHom.comp_apply,deform_apply,hf']
  exact changes h t

theorem origin_step {d : R →ₐ[K] Trunc K (n+1)} {u : R →ₐ[K] Trunc K n}
    (h : (truncate K n).comp d = u) (hn : 0 < n) :
    (origin K K (Nat.succ_pos n)).comp d = (origin K K hn).comp u := by
  apply AlgHom.ext
  intro r
  rw [AlgHom.comp_apply,AlgHom.comp_apply,← read_origin,← read_origin,← read_truncate hn,← h]
  rfl

end Jet

end
end PhaseTwo.ManuscriptSubgroups
