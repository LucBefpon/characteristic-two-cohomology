import PhaseTwo.ManuscriptSubgroupsTangentZero
import PhaseTwo.ManuscriptSubgroupsTangentSequence

/-! # Corollary 10.3, vanishing on the tangent fibre -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets PhaseTwo.ManuscriptBound
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {n : ℕ}

/-- If the first map is surjective on tangents and both sources lift
jets through the marked points, equations on compatible ordinary
points also hold on compatible dual-number points. -/
theorem tangent [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (f : T →ₐ[K] R) (i : T →ₐ[K] S) (a : R →ₐ[K] K) (b : S →ₐ[K] K)
    (hr : SmoothAt a) (hs : SmoothAt b)
    (hf : ∀ x : T →ₐ[K] Trunc K 2, (DualTest.origin K K).comp x = a.comp f →
      ∃ y : R →ₐ[K] Trunc K 2, (DualTest.origin K K).comp y = a ∧ y.comp f = x)
    {r : R} (hz : ∀ (a' : R →ₐ[K] K) (b' : S →ₐ[K] K),
      a'.comp f = b'.comp i → a' r = 0)
    (d : R →ₐ[K] Trunc K 2) (e : S →ₐ[K] Trunc K 2)
    (hd : (DualTest.origin K K).comp d = a) (he : (DualTest.origin K K).comp e = b)
    (h : d.comp f = e.comp i) : d r = 0 := by
  obtain ⟨m,hm⟩ := vanishing_power f i hz
  obtain ⟨D,E,_,_,hk,hv⟩ := Jet.sequence f i a b hr hs hf d e hd he h (m+2) (by omega)
  exact Jet.first_zero (hm _ D E hk) (hv r)

end
end PhaseTwo.ManuscriptSubgroups
