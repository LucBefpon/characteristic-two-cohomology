import CharTwo.DegreeBasic

/-!
# Degree one and birationality

For an inclusion of domains, it suffices that elements of the larger
ring admit fractions over the smaller one. The formulation specifies
a nonzero denominator for each individual element.
-/
namespace CharTwo.Degree
noncomputable section
open Jacobson
set_option autoImplicit false

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f)

theorem degree_one_iff :
    degree f hf = 1 ↔ ∀ a : S, ∃ b c : R, c ≠ 0 ∧ a * f c = f b := by
  have ne {c : R} (hc : c ≠ 0) : algebraMap S (FractionRing S) (f c) ≠ 0 :=
    fun h => hc (hf (IsFractionRing.to_map_eq_zero_iff.mp h |>.trans (map_zero f).symm))
  rw [degree_one]
  constructor
  · intro hi a
    obtain ⟨x,hx⟩ := hi.surjective (algebraMap S (FractionRing S) a)
    obtain ⟨b,c,hc,rfl⟩ := IsFractionRing.div_surjective R x
    have hp := nonZeroDivisors.ne_zero hc
    refine ⟨b,c,hp,?_⟩
    rw [map_div₀,fieldMap_apply,fieldMap_apply] at hx
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul]
    exact (eq_div_iff (ne hp)).mp hx.symm
  · intro h
    have range (a : S) : ∃ x, fieldMap f hf x = algebraMap S (FractionRing S) a := by
      obtain ⟨b,c,hc,he⟩ := h a
      refine ⟨algebraMap R (FractionRing R) b / algebraMap R (FractionRing R) c,?_⟩
      rw [map_div₀,fieldMap_apply,fieldMap_apply,div_eq_iff (ne hc),← map_mul,he]
    refine ⟨(fieldMap f hf).injective,fun z => ?_⟩
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective S z
    obtain ⟨x,hx⟩ := range a
    obtain ⟨y,hy⟩ := range b
    exact ⟨x/y,by rw [map_div₀,hx,hy]⟩

end
end CharTwo.Degree
