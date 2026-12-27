import PhaseTwo.ManuscriptSubgroupsTangentOrder

/-! # Corollary 10.3, vanishing on the geometric fibre product -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets PhaseTwo.ManuscriptBound
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {n : ℕ}

open Algebra.TensorProduct

/-- The implication on ordinary points gives a uniform power identity
on compatible points over arbitrary test algebras. -/
theorem vanishing_power [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (f : T →ₐ[K] R) (i : T →ₐ[K] S) {r : R}
    (hz : ∀ (a : R →ₐ[K] K) (b : S →ₐ[K] K), a.comp f = b.comp i → a r = 0) :
    ∃ m : ℕ, ∀ (B : Type) [CommRing B] [Algebra K B]
      (d : R →ₐ[K] B) (e : S →ₐ[K] B), d.comp f = e.comp i → (d r)^m = 0 := by
  let := tensor_finiteType (K := K) (A₁ := R) (A₂ := S)
  let u : R →ₐ[K] R ⊗[K] S := includeLeft
  let v : S →ₐ[K] R ⊗[K] S := includeRight
  let J := Ideal.span (Set.range (fun t => u (f t) - v (i t)))
  have hp : u r ∈ J.radical := by
    apply (Vertex.vanishes_iff_radical K J _).mp
    intro z h
    apply hz (z.comp u) (z.comp v)
    apply AlgHom.ext
    intro t
    have he : z (u (f t) - v (i t)) = 0 :=
      h (Ideal.subset_span (Set.mem_range_self t))
    rw [map_sub,sub_eq_zero] at he
    exact he
  obtain ⟨m,hm⟩ := hp
  refine ⟨m,fun B _ _ d e h => ?_⟩
  have hk : J ≤ RingHom.ker (productMap d e) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact (product_left d e (f t)).trans
      ((DFunLike.congr_fun h t).trans (product_right d e (i t)).symm)
  have h0 : productMap d e (u r ^ m) = 0 := hk hm
  rw [map_pow,show productMap d e (u r) = d r from product_left d e r] at h0
  exact h0

end
end PhaseTwo.ManuscriptSubgroups
