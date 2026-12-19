import CharTwo.Valuative
import Mathlib.RingTheory.FiniteType

/-!
# A finite image test in a valuation ring

The subalgebra of pairs used below can encode two different descriptions
of the same rational functions, by a polynomial chart and by fractions.
Finiteness over the already bounded functions forces every fraction to
belong to the valuation ring.
-/
namespace CharTwo.Valuative
noncomputable section
set_option autoImplicit false
variable {K L R E : Type} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra K R] [CommRing E] [Algebra K E]

theorem closed (V : Subalgebra K L) (hv : ∀ x : L, x ∈ V ∨ x⁻¹ ∈ V)
    {x : L} (hx : IsIntegral V x) : x ∈ V := by
  by_cases h : x ∈ V
  · exact h
  have hn : x ≠ 0 := fun e => h (e.symm ▸ V.zero_mem)
  have hi := (hv x).resolve_left h
  obtain ⟨f,hf,hz⟩ := hx
  rw [← Polynomial.aeval_def,Polynomial.aeval_eq_sum_range,Finset.sum_range_succ,
    hf.coeff_natDegree,one_smul] at hz
  have he := congrArg (fun z => z * (x * (x⁻¹)^f.natDegree)) hz
  rw [add_mul,zero_mul,Finset.sum_mul,mul_left_comm (x^f.natDegree),← mul_pow,
    mul_inv_cancel₀ hn,one_pow,mul_one] at he
  rw [eq_neg_of_add_eq_zero_right he]
  apply V.neg_mem
  apply V.sum_mem
  intro i hlt
  have hle : i+1 ≤ f.natDegree := Finset.mem_range.mp hlt
  change (f.coeff i).val * x^i * (x * (x⁻¹)^f.natDegree) ∈ V
  rw [mul_assoc,← mul_assoc (x^i),← pow_succ,
    show (x⁻¹)^f.natDegree = (x⁻¹)^(i+1) * (x⁻¹)^(f.natDegree-(i+1)) by
      rw [← pow_add,Nat.add_sub_of_le hle],
    ← mul_assoc (x^(i+1)),← mul_pow,mul_inv_cancel₀ hn,one_pow,one_mul]
  exact V.mul_mem (f.coeff i).property (V.pow_mem hi _)

theorem transfer (f : E →ₐ[K] R) (hf : Function.Injective f)
    (g : E →ₐ[K] L) (V : Subalgebra K L) (hv : ∀ x : L, x ∈ V ∨ x⁻¹ ∈ V)
    (fin : Module.Finite ((V.comap g).map f) R) (x : E) : g x ∈ V := by
  let D := V.comap g
  let u := f.toRingHom.comp (algebraMap D E)
  have hu : u.Finite := (RingHom.finite_algebraMap.mpr fin).comp
    (RingHom.Finite.of_surjective (AlgHom.subalgebraMap D f).toRingHom
      (AlgHom.subalgebraMap_surjective D f))
  let := u.toAlgebra
  let : Module.Finite D R := hu
  have hx : IsIntegral D x := RingHom.IsIntegralElem.of_map (g := f.toRingHom) hf
    (IsIntegral.of_finite D (f x))
  let k : D →ₐ[K] V := (g.comp D.val).codRestrict V (fun z => z.property)
  have he : ((algebraMap V L).comp k.toRingHom).IsIntegralElem (g x) :=
    RingHom.IsIntegralElem.map hx g.toRingHom
  exact closed V hv he.of_comp

end
end CharTwo.Valuative
