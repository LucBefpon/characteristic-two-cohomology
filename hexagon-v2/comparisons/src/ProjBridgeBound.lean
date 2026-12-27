import ProjBridgeCenters
import ProjBridgeComparison

/-! A positive-degree global section which generates at the center of
a valuation controls every homogeneous section. Its degree need not
divide the degree to be controlled. -/
noncomputable section
namespace ProjBridge.Presentation
open Char2Atlas CharTwo Polynomial
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K E Y ι F : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [PreirreducibleSpace Y] {P : GivenSheaf K E Y} {D : LineBundleCover P.stalks ι}
    {M : CartierData P.stalks} {r : ι → E} (h : D.Presentation M r) (y : Y)
    {d n : ℕ} [Field F] [Algebra K F]

def polynomial : SectionAlgebra D →ₐ[K] E[X] :=
  M.sectionRing.val.comp (compare h y)

theorem polynomial_injective : Function.Injective (polynomial h y) :=
  Subtype.val_injective.comp (bijective h y).injective

theorem entry_polynomial (s : Global D n) :
    polynomial h y (entry D n s) = monomial n (coeff h y n s).val :=
  congrArg Subtype.val (compare_of h y s)

omit [PreirreducibleSpace Y] in
theorem cross_power {a z w : E} (e : w * (a ^ d * z) = 1) (u : E) (n : ℕ) :
    monomial n u ^ d =
      C ((a ^ n * u) ^ d * w ^ n) * (monomial d z ^ n) := by
  have he : (a ^ n * u) ^ d * w ^ n * z ^ n = u ^ d := by
    calc
      _ = u ^ d * (w * (a ^ d * z)) ^ n := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm n d, pow_mul]
        simp only [mul_left_comm, mul_comm]
      _ = _ := by rw [e, one_pow, mul_one]
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    mul_pow (C u) (X ^ n), mul_pow (C z) (X ^ d), ← mul_assoc, ← map_pow, ← map_pow, ← map_mul, he,
    ← pow_mul, ← pow_mul, Nat.mul_comm n d]

variable (f : E[X] →ₐ[K] F) (V : Subalgebra K F) (hv : ∀ z : F, z ∈ V ∨ z⁻¹ ∈ V)

include hv in
theorem bounded_at {x : Y} (hx : P.stalks x ≤ V.comap (f.comp CAlgHom))
    (s : Global D d) (hd : 0 < d) (hs : x ∈ nonvanishing s)
    (hb : f (polynomial h y (entry D d s)) ∈ V) (t : Global D n) :
    f (polynomial h y (entry D n t)) ∈ V := by
  obtain ⟨i,hi⟩ := D.cover x
  obtain ⟨w,hw,he⟩ := inverse_at hs i hi
  rw [← local_value h y s i x hi] at he
  have hu : (r i ^ n * (coeff h y n t).val) ∈ P.stalks x := by
    rw [local_value h y t i x hi]
    exact sec_mem (t.val i) ⟨x,trivial,hi⟩
  have he' : f (polynomial h y (entry D n t)) ^ d ∈ V := by
    rw [← map_pow, entry_polynomial, cross_power he, map_mul, map_pow]
    rw [entry_polynomial] at hb
    exact V.mul_mem (hx ((P.stalks x).mul_mem ((P.stalks x).pow_mem hu d)
      ((P.stalks x).pow_mem hw n))) (V.pow_mem hb n)
  apply Valuative.closed V hv
  exact IsIntegral.of_pow hd (isIntegral_algebraMap (R := ↥V) (x := ⟨_,he'⟩))

end ProjBridge.Presentation
end
