import Char2AtlasCartier

/-! Clearing poles on an affine chart using compactness of its full prime spectrum. -/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false
variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {T : Subalgebra K E} {I : ∀ y, Ideal (L y)}

namespace Affine
variable (c : Affine L T)

theorem clear_near (h : EffectiveCartier I) (p : PrimeSpectrum T) :
    ∃ (W : Opens (PrimeSpectrum T)) (a : T), p ∈ W ∧ a ≠ 0 ∧
      ∀ q ∈ W, ∀ z ∈ poles I (c.pt q), (a : E) * z ∈ L (c.pt q) := by
  obtain ⟨V, hp, r, hr⟩ := h (c.pt p)
  obtain ⟨b, a, hb, he⟩ := (c.localRing p _).mp (sec_mem r ⟨c.pt p, hp⟩)
  refine ⟨⟨c.pt ⁻¹' (V : Set Y), V.isOpen.preimage c.emb.continuous⟩, a, hp, ?_, ?_⟩
  · intro h0
    rw [h0, Subalgebra.coe_zero] at he
    exact (mul_ne_zero (hr ⟨c.pt p, hp⟩).1 (ne_zero_of_avoids hb)) he
  · intro q hq z hz
    have he' : (a : E) = r.val ⟨c.pt q, hq⟩ * (b : E) := by
      rw [c.constant r (p := q) (q := p) hq hp, he]
    rw [he', mul_comm _ (b : E), mul_assoc]
    exact (L (c.pt q)).mul_mem (c.base_mem q b) ((hr.poles_iff ⟨c.pt q, hq⟩ z).mp hz)

/-- A nonzero multiple of local equations suffices on the whole affine open. -/
theorem clear_poles (h : EffectiveCartier I) :
    ∃ a : T, a ≠ 0 ∧ ∀ p : PrimeSpectrum T, ∀ z ∈ poles I (c.pt p),
      (a : E) * z ∈ L (c.pt p) := by
  classical
  choose W a hW hn he using c.clear_near h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (W p : Set (PrimeSpectrum T))) (fun p => (W p).isOpen)
    (fun q _ => Set.mem_iUnion.mpr ⟨q, hW q⟩)
  refine ⟨∏ p ∈ s, a p, Finset.prod_ne_zero_iff.mpr (fun p _ => hn p), ?_⟩
  intro q z hz
  obtain ⟨p, hp, hq⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q))
  obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a hp
  rw [hb, Subalgebra.coe_mul, mul_comm _ (b : E), mul_assoc]
  exact (L (c.pt q)).mul_mem (c.base_mem q b) (he p q hq z hz)

end Affine
end
end Char2Atlas
