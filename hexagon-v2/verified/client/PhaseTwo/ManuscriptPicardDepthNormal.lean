import PhaseTwo.ManuscriptPicardDepthNumerical

/-!
# Reducedness and integral closedness by the numerical test

This is the version that will apply to a fixed number of character
equations inside a smooth covering group.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

open CharTwo PhaseTwo.Rep
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [IsAlgClosed K]
    {n r : ℕ} {q : Poly (Fin n) K →ₐ[K] A}

variable (p : ℕ) [Fact p.Prime] [CharP K p]
include p

theorem normal (hq : Function.Surjective q) (h : OneComponent A)
    (hg : LocalGenerators (RingHom.ker q) r)
    (hd : (r : WithBot ℕ∞) + ringKrullDim A ≤ (n : WithBot ℕ∞))
    (hs : ((r+2 : ℕ) : WithBot ℕ∞) + ringKrullDim (A ⧸ bad K A) ≤ (n : WithBot ℕ∞)) :
    IsDomain A ∧ IsIntegrallyClosed A := by
  let := Algebra.FiniteType.of_surjective q hq
  have hc : Codim (RingHom.ker q) r := by
    apply codim_of_dimension
    rw [(Ideal.quotientKerAlgEquivOfSurjective hq).toRingEquiv.ringKrullDim,Fintype.card_fin]
    exact hd
  have hb : Codim ((bad K A).comap q.toRingHom) (r+2) := by
    apply codim_of_dimension
    rw [comap_dim hq,Fintype.card_fin]
    exact hs
  have hr : IsReduced A := by
    rw [isReduced_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := hq y
    apply RingHom.mem_ker.mp
    refine test_local hq le_rfl hc hg hb.weaken ?_
    intro t ht
    suffices ∃ m : ℕ, t^m * q x = 0 by
      obtain ⟨m,hm⟩ := this
      exact ⟨m,by rw [hm]; exact Ideal.zero_mem _⟩
    by_cases hn : IsNilpotent t
    · obtain ⟨m,hm⟩ := hn
      exact ⟨m,by rw [hm,zero_mul]⟩
    obtain ⟨_,_⟩ := h.smooth_away p hn ht
    exact clear_zero (hy.map _).eq_zero
  let := h.domain
  refine ⟨h.domain,normal_of_extends ?_⟩
  intro b y hn hy
  obtain ⟨a,rfl⟩ := hq b
  obtain ⟨x,rfl⟩ := hq y
  have he : x ∈ adjoin (RingHom.ker q) a := by
    refine test_local hq le_sup_left (section_codim hq hd hn) (hg.adjoin_step a) hb ?_
    intro t ht
    by_cases hu : t = 0
    · exact ⟨1,by rw [pow_one,hu,zero_mul]; exact Ideal.zero_mem _⟩
    obtain ⟨_,_⟩ := h.smooth_away p (fun hz => hu hz.eq_zero) ht
    obtain ⟨m,z,hz⟩ := clear_dvd hu (hy _ _ (away_injective hu))
    have ha : q a ∈ (adjoin (RingHom.ker q) a).map q.toRingHom :=
      Ideal.mem_map_of_mem _ (mem_adjoin.mpr ⟨1,by simp⟩)
    exact ⟨m,by rw [hz]; exact Ideal.mul_mem_right z _ ha⟩
  obtain ⟨z,hz⟩ := mem_adjoin.mp he
  rw [RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hz
  exact ⟨q z,hz⟩

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
