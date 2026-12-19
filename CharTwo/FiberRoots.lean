import CharTwo.FiberDescent
import CharTwo.VertexCommonPoint
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Taking roots on a normal affine base

A specified root over a dominant family, constant on geometric fibres,
becomes rational after a Frobenius power. Normality promotes this to a
root on the base. No irreducibility assumption on the family is needed.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [CommRing B]

theorem equation_root [IsDomain A] [IsIntegrallyClosed A] {x a b : A} {m : ℕ}
    (hm : 0 < m) (hb : b ≠ 0) (h : a^m = x * b^m) : ∃ z : A, z^m = x := by
  let j := algebraMap A (FractionRing A)
  have hj := IsFractionRing.injective A (FractionRing A)
  have he : (j a / j b)^m = j x := by
    rw [div_pow,← map_pow,← map_pow,h,map_mul,mul_div_cancel_right₀]
    exact (map_ne_zero_iff j hj).mpr (pow_ne_zero _ hb)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := A)
    (IsIntegral.of_pow hm (he.symm ▸ (isIntegral_algebraMap (A := FractionRing A) (x := x))))
  exact ⟨z,hj ((map_pow j z m).trans ((congrArg (· ^ m) hz).trans he))⟩

variable [Algebra K A] [Algebra K B] [IsAlgClosed K]

theorem scalar_of_integral [IsDomain A] {x : A} (hx : IsIntegral K x) :
    ∃ c : K, algebraMap K A c = x := by
  let S := Algebra.adjoin K ({x} : Set A)
  let : Module.Finite K S := Algebra.finite_adjoin_simple_of_isIntegral hx
  let := Algebra.IsIntegral.of_finite K S
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).surjective
    (⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩ : S)
  exact ⟨c,congrArg Subtype.val hc⟩

theorem scalar_of_powers (K : Type) [Field K] [IsAlgClosed K] [Algebra K A] [IsDomain A]
    {x y : A} {m : ℕ} (hm : 0 < m) (h : x^m = y^m) :
    ∃ c : K, c^m = 1 ∧ x = c • y := by
  by_cases hy : y = 0
  · rw [hy,zero_pow hm.ne'] at h
    exact ⟨1,one_pow _,by rw [hy,smul_zero,eq_zero_of_pow_eq_zero h]⟩
  let L := FractionRing A
  let j := algebraMap A L
  have hj := IsFractionRing.injective A L
  have he : j y ≠ 0 := (map_ne_zero_iff _ hj).mpr hy
  have hp : (j x / j y)^m = algebraMap K L 1 := by
    rw [map_one,div_pow,← map_pow,← map_pow,h,div_self]
    exact (map_ne_zero_iff j hj).mpr (pow_ne_zero _ hy)
  have hint : IsIntegral K (j x / j y) := IsIntegral.of_pow hm (by
    rw [hp]; exact isIntegral_algebraMap)
  obtain ⟨c,hc⟩ := scalar_of_integral hint
  rw [← hc, ← map_pow] at hp
  refine ⟨c,(algebraMap K L).injective hp,hj ?_⟩
  rw [Algebra.smul_def,map_mul,show j (algebraMap K A c) = algebraMap K L c from
    (IsScalarTower.algebraMap_apply K A L _).symm,hc,div_mul_cancel₀ _ he]

namespace Fiber
variable [CharP K 2] [Algebra.FiniteType K B] [IsDomain A] [IsIntegrallyClosed A]

theorem integral_power (f : A →ₐ[K] B) (hf : Function.Injective f) {x : A} {b : B} {m : ℕ}
    (hm : 0 < m) (he : b^m = f x) (hb : Constant f b) :
    ∃ (n : ℕ) (y : A), y^m = x^(2^n : ℕ) := by
  obtain ⟨L,hl,al,p,hp⟩ := Vertex.point_over_zero f hf
  let u := p.rangeRestrict
  let g := u.comp f
  have hg : Function.Injective g := fun _ _ h => hp (congrArg Subtype.val h)
  let : Algebra.FiniteType K p.range := Algebra.FiniteType.of_surjective _ p.rangeRestrict_surjective
  have hc : Constant g (u b) := fun r s hrs => hb (r.comp u) (s.comp u) hrs
  obtain ⟨n,a,c,hn,ha⟩ := descend g _ hg hc
  have h : a^m = x^(2^n : ℕ) * c^m := by
    apply hg
    rw [map_pow,ha,mul_pow,← pow_mul,mul_comm (2^n) m,pow_mul,← map_pow,he,map_mul,map_pow,map_pow]
    rfl
  exact ⟨n,equation_root hm hn h⟩

end Fiber
end
end CharTwo
