import Char2AtlasAffine

/-!
Principal opens, actual germs of sections, and their comparison with the
localized coordinate ring. These results include D(0) and empty opens.
-/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum
open PhaseTwo.ManuscriptEmbedding PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
set_option autoImplicit false

variable {Y E K : Type} [TopologicalSpace Y] [Field K] [Field E] [Algebra K E]
    {L : Y → Subalgebra K E} {U V : Opens Y} {T : Subalgebra K E}

/-- Equality of germs is exactly equality in the local ring inside E. -/
theorem germ_eq_iff (s : Sec L U) (t : Sec L V) {y : Y} (hy : y ∈ U) (hy' : y ∈ V) :
    s.val ⟨y, hy⟩ = t.val ⟨y, hy'⟩ ↔
    ∃ (W : Opens Y) (_ : y ∈ W) (i : W ≤ U) (j : W ≤ V), restrict i s = restrict j t := by
  constructor
  · intro h
    obtain ⟨W, hw, hi, he⟩ := sec_locally s ⟨y, hy⟩
    obtain ⟨Z, hz, hj, hf⟩ := sec_locally t ⟨y, hy'⟩
    refine ⟨W ⊓ Z, ⟨hw, hz⟩, inf_le_left.trans hi, inf_le_right.trans hj, sec_ext fun x => ?_⟩
    exact (he ⟨x.val, hi x.property.1⟩ x.property.1).trans
      (h.trans (hf ⟨x.val, hj x.property.2⟩ x.property.2).symm)
  · rintro ⟨W, hw, i, j, e⟩
    exact congrArg (fun z : Sec L W => z.val ⟨y, hw⟩) e

theorem ne_zero_of_avoids {P : Ideal T} {b : T} (hb : b ∉ P) : (b : E) ≠ 0 :=
  fun he => hb ((show b = 0 from Subtype.ext he).symm ▸ P.zero_mem)

namespace Affine
variable (c : Affine L T)

theorem fraction_mem {z : E} {b a : T} (he : z * (b : E) = a)
    {y : Y} (hy : y ∈ c.basic b) : z ∈ L y := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact (c.localRing p z).mpr ⟨b, a, hp, he⟩

def fraction {z : E} {b a : T} (he : z * (b : E) = a) : Sec L (c.basic b) :=
  ⟨fun _ => z, locally_const _, fun x => c.fraction_mem he x.property⟩

theorem germ_surj (p : PrimeSpectrum T) (z : E) (hz : z ∈ L (c.pt p)) :
    ∃ (V : Opens Y) (hp : c.pt p ∈ V) (s : Sec L V), s.val ⟨c.pt p, hp⟩ = z := by
  obtain ⟨b, a, hb, he⟩ := (c.localRing p z).mp hz
  exact ⟨c.basic b, c.mem_basic.mpr hb, c.fraction he, rfl⟩

theorem stalk [IsFractionRing T E] (p : PrimeSpectrum T) :
    ∃ I : Ideal (L (c.pt p)), Stalk p.asIdeal (L (c.pt p)) I := by
  obtain ⟨B, I, h⟩ := stalk_exists (E := E) p.isPrime
  have he : L (c.pt p) = B := by
    ext z
    exact (c.localRing p z).trans (germ_iff h)
  rw [he]
  exact ⟨I, h⟩

theorem basic_power (b : T) (s : Sec L (c.basic b)) :
    ∃ (n : ℕ) (a : T), s * c.base (c.basic_le b) b ^ n = c.base (c.basic_le b) a := by
  by_cases hn : Nonempty ↥(c.basic b)
  · obtain ⟨x⟩ := hn
    have hg (p : PrimeSpectrum T) (hp : b ∉ p.asIdeal) :
        LocalIdeal p.asIdeal ⊤ (s.val x) := by
      let y : c.basic b := ⟨c.pt p, c.mem_basic.mpr hp⟩
      rw [localIdeal_top, ← c.localRing, c.one_value (c.basic_le b) s x y]
      exact sec_mem s y
    obtain ⟨n, a, _, ha⟩ := clear_on_basic hg
    refine ⟨n, a, sec_ext fun y => ?_⟩
    change s.val y * ((c.base (c.basic_le b) b ^ n).val y) = (a : E)
    rw [Subalgebra.coe_pow, Pi.pow_apply, c.base_apply, c.one_value (c.basic_le b) s y x, ha]
  exact ⟨0, 0, sec_ext fun y => (hn ⟨y⟩).elim⟩

/-- Over the chart map T → Γ(D(b)), the ring of sections is the localization away from b. -/
theorem basic_localization (b : T) :
    letI := (c.base (c.basic_le b)).toRingHom.toAlgebra
    IsLocalization.Away b (Sec L (c.basic b)) := by
  let := (c.base (c.basic_le b)).toRingHom.toAlgebra
  refine IsLocalization.Away.mk b ?_ (c.basic_power b) ?_
  · let s : Sec L (c.basic b) := ⟨fun _ => (b : E)⁻¹, locally_const _, by
      intro y
      obtain ⟨p, hp, hy⟩ := y.property
      change (b : E)⁻¹ ∈ L y.val
      rw [← hy, c.localRing]
      exact ⟨b, 1, hp, inv_mul_cancel₀ (ne_zero_of_avoids (P := p.asIdeal) hp)⟩⟩
    refine isUnit_iff_exists_inv.mpr ⟨s, sec_ext fun y => ?_⟩
    obtain ⟨p, hp, _⟩ := y.property
    exact mul_inv_cancel₀ (ne_zero_of_avoids (P := p.asIdeal) hp)
  · intro a d he
    by_cases h : b = 0
    · exact ⟨1, by rw [h, pow_one, zero_mul, zero_mul]⟩
    have hm : c.pt ⊥ ∈ c.basic b := c.mem_basic.mpr h
    have e : a = d := Subtype.ext (congrArg
      (fun s : Sec L (c.basic b) => s.val ⟨c.pt ⊥, hm⟩) he)
    exact ⟨0, by rw [e]⟩

end Affine
end
end Char2Atlas
