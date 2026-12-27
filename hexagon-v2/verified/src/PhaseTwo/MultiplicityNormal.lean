import PhaseTwo.MultiplicityRank
import AstraSprint.NormalCone

/-!
# Extension of generic cancellation to the full normal locus

The relative argument uses the normalization-and-denominator theorem
on the extended Rees ring, then specializes the resulting relation.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol CharTwo.Family CharTwo.AstraSprint
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K S B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing S] [Algebra K S] [IsDomain S] [Algebra.FiniteType K S]
    [CommRing B] [Algebra K B] [IsDomain B]

theorem normal_kill (n : Ideal S) (A : Subalgebra K S) [IsDomain (Gr (subFilt n A))]
    (hA : ∀ s : S, s ^ 2 ∈ A)
    (f : Gr (adic n) →ₐ[K] B) (hf : Function.Surjective f)
    (gen : ∀ x, f x = 0 → ∃ u, f u ≠ 0 ∧ u * x = 0)
    (M : Submonoid B) (hle : M ≤ nonZeroDivisors B) (hn : IsIntegrallyClosed (Localization M)) :
    ∀ x, f x = 0 → ∃ u, f u ∈ M ∧ u * x = 0 := by
  let := reesS_isDomain (K := K) n
  let := reesA_isDomain n A
  let := finite_adic K n
  let j := (reesIncl n A).toRingHom
  let sp := (special K (adic n)).toRingHom
  let p := f.toRingHom.comp sp
  let π := t K (subFilt n A)
  have hp : Function.Surjective p := hf.comp (special_surjective K (adic n))
  have hπ : Prime π := (Ideal.span_singleton_prime (t_A_ne_zero n A)).mp (span_t_isPrime n A)
  have hs : sp (j π) = 0 := (special_zero K (adic n) _).mpr (by
    change t K (adic n) ∣ reesIncl n A (t K (subFilt n A))
    rw [reesIncl_t])
  have hπp : p (j π) = 0 := by rw [show p = _ from rfl,RingHom.comp_apply,hs,map_zero]
  have hg (x) (hx : p x = 0) : ∃ s, p s ≠ 0 ∧ j π ∣ s * x := by
    obtain ⟨u,hu,hux⟩ := gen (sp x) hx
    obtain ⟨s,hsp⟩ := special_surjective K (adic n) u
    change sp s = u at hsp
    refine ⟨s,?_,?_⟩
    · change f (sp s) ≠ 0
      rwa [hsp]
    change reesIncl n A (t K (subFilt n A)) ∣ _
    rw [reesIncl_t,← special_zero K (adic n)]
    change sp (s*x) = 0
    rw [map_mul,hsp,hux]
  intro x hx
  obtain ⟨y,hy⟩ := special_surjective K (adic n) x
  change sp y = x at hy
  obtain ⟨u,hu,w,hw⟩ := cancel_at_normal (K := K) j (reesIncl_injective n A)
    (reesS_sq_mem_range n A hA) π hπ p hπp hp hg M hle hn y (by
      change f (sp y) = 0
      rwa [hy])
  refine ⟨sp u,hu,?_⟩
  rw [← hy,← map_mul,hw,map_mul,hs,zero_mul]

end
end PhaseTwo.Multiplicity
