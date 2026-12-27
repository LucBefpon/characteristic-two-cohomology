import CharTwo.StrongModule
import CharTwo.VertexGorensteinLocal

/-!
# Finiteness, splittings and injective dimension under localization

A fraction has a presentation with a q-th power in the denominator.
The same finite list of generators works in every Frobenius module
after localization. This also applies to the generic fiber, whose
residue field need not be perfect.
-/
namespace CharTwo
noncomputable section
open Vertex Vertex.FRegular
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {R S : Type} [CommRing R] [CommRing S]

theorem Push.finite_of_fractions [CharP R 2] [CharP S 2] {ι : R →+* S}
    (h : Fractions ι) (e : ℕ) (hf : Module.Finite R (Push R e)) :
    Module.Finite S (Push S e) := by
  obtain ⟨n,v,hv⟩ := finite_generators.mp hf
  refine finite_generators.mpr ⟨n,fun j => ι (v j),fun y => ?_⟩
  obtain ⟨a,x,ha,hx⟩ := h.power (2^e) (by positivity) y
  obtain ⟨u,hu⟩ := ha.exists_left_inv
  obtain ⟨b,hb⟩ := hv x
  refine ⟨fun j => u*ι (b j),?_⟩
  have ht := congrArg ι hb
  rw [map_sum] at ht
  simp only [mul_pow,mul_assoc,← Finset.mul_sum,← map_pow,← map_mul]
  rw [ht,← hx,← mul_assoc,← mul_pow,hu,one_pow,one_mul]

theorem StronglyFRegular.of_fractions [IsDomain S] (h : StronglyFRegular R)
    {ι : R →+* S} (hι : Fractions ι) : StronglyFRegular S := by
  let := h.domain
  let := h.char
  let := CharP.of_ringHom_of_ne_zero ι 2 (by decide)
  exact .of_strong (h.strong.localization hι) fun e => Push.finite_of_fractions hι e (h.finite e)

theorem Singularities.of_equiv (e : S ≃+* R) (h : Singularities R) : Singularities S := by
  let := h.2.domain
  let := Function.Injective.isDomain e e.injective
  refine ⟨gorenstein_equiv e h.1,h.2.of_fractions (ι := e.symm.toRingHom) ⟨e.symm.injective,?_⟩⟩
  intro y
  exact ⟨1,e y,(map_one e.symm.toRingHom).symm ▸ isUnit_one,by
    rw [map_one,one_mul]; exact (e.symm_apply_apply y).symm⟩

theorem Singularities.localize [Algebra R S] (h : Singularities R)
    (M : Submonoid R) [IsLocalization M S] (hM : M ≤ nonZeroDivisors R) : Singularities S := by
  let := h.2.domain
  let := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  refine ⟨h.1.localization M,h.2.of_fractions (ι := algebraMap R S)
    ⟨IsLocalization.injective S hM,?_⟩⟩
  intro y
  obtain ⟨⟨x,m⟩,he⟩ := IsLocalization.surj M y
  exact ⟨m.val,x,IsLocalization.map_units S m,(mul_comm _ _).trans he⟩

end
end CharTwo
