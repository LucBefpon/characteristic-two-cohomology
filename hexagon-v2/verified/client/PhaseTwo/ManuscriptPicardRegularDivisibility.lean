import PhaseTwo.ManuscriptPicardRegularSupport

/-!
# Local tests for divisibility on the character fibre

Integral fractions extend over all normal charts. Divisibility after
inverting one element is equivalent to divisibility after multiplying
the numerator by a power of that element.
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
variable {K A R S : Type} [Field K] [CommRing A] [CommRing R] [CommRing S] {c : A}

def Extends (d a : A) : Prop :=
  ∀ (S : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S] (i : A →+* S),
    Function.Injective i → i d ∣ i a

theorem Extends.map {d a : A} (h : Extends d a) (u : A →+* R) (hu : Function.Injective u) :
    Extends (u d) (u a) :=
  fun S _ _ _ i hi => h S (i.comp u) (hi.comp hu)

theorem normal_of_extends [IsDomain A] (h : ∀ d a : A, d ≠ 0 → Extends d a → d ∣ a) :
    IsIntegrallyClosed A := by
  let L := FractionRing A
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  obtain ⟨a,d,hd,ha⟩ := IsFractionRing.div_surjective A x
  have hd' : algebraMap A L d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (nonZeroDivisors.ne_zero hd)
  have he : Extends d a := by
    intro B _ _ _ i hi
    let := i.toAlgebra
    let E := FractionRing B
    have hm : Function.Injective (algebraMap A E) := by
      rw [IsScalarTower.algebraMap_eq A B E]
      exact (IsFractionRing.injective B E).comp hi
    let j : L →ₐ[A] E := IsFractionRing.liftAlgHom
      (show Function.Injective (Algebra.ofId A E) from hm)
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((hx.map j).tower_top (A := B))
    have hh := congrArg j ((div_eq_iff hd').mp ha)
    rw [map_mul,← hy,j.commutes,j.commutes,IsScalarTower.algebraMap_apply A B E,
      IsScalarTower.algebraMap_apply A B E,mul_comm,← map_mul] at hh
    exact ⟨y,IsFractionRing.injective B E hh⟩
  obtain ⟨b,hb⟩ := h d a (nonZeroDivisors.ne_zero hd) he
  refine ⟨b,?_⟩
  apply mul_right_cancel₀ hd'
  rw [← (div_eq_iff hd').mp ha,hb,map_mul,mul_comm]

theorem away_injective [IsDomain A] (hc : c ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away c)) := by
  intro a b hab
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq c hab
  exact mul_left_cancel₀ (pow_ne_zero n hc) hn

theorem clear_zero {x : A} (h : algebraMap A (Localization.Away c) x = 0) :
    ∃ n : ℕ, c ^ n * x = 0 := by
  rw [← map_zero (algebraMap A (Localization.Away c))] at h
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq c h
  exact ⟨n,by rwa [mul_zero] at hn⟩

theorem clear_dvd [IsDomain A] {d a : A} (hc : c ≠ 0)
    (h : algebraMap A (Localization.Away c) d ∣ algebraMap A (Localization.Away c) a) :
    ∃ n : ℕ, d ∣ c ^ n * a := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj c x
  refine ⟨n,b,away_injective hc ?_⟩
  rw [mul_comm,map_mul,hx,map_pow,mul_assoc,hb,map_mul]

theorem local_zero {x : A} (h : ∀ P : Ideal A, P.IsMaximal →
    ∃ c ∉ P, algebraMap A (Localization.Away c) x = 0) : x = 0 := by
  by_contra hx
  have hI : annihilator ⊥ x ≠ ⊤ := by
    intro ht
    have h₁ : 1*x = 0 := show (1:A) ∈ annihilator ⊥ x from ht.symm ▸ Submodule.mem_top
    exact hx (by simpa using h₁)
  obtain ⟨P,hP,hₚ⟩ := Ideal.exists_le_maximal _ hI
  obtain ⟨c,hc,he⟩ := h P hP
  obtain ⟨n,hn⟩ := clear_zero he
  exact hc (hP.isPrime.mem_of_pow_mem n (hₚ hn))

theorem local_dvd [IsDomain A] {d a : A} (h : ∀ P : Ideal A, P.IsMaximal →
    ∃ c ∉ P, algebraMap A (Localization.Away c) d ∣ algebraMap A (Localization.Away c) a) :
    d ∣ a := by
  by_contra hx
  let I := Ideal.span {d}
  have hI : annihilator I a ≠ ⊤ := by
    intro ht
    have h₁ : 1*a ∈ I := show (1:A) ∈ annihilator I a from ht.symm ▸ Submodule.mem_top
    rw [one_mul] at h₁
    exact hx (Ideal.mem_span_singleton.mp h₁)
  obtain ⟨P,hP,hₚ⟩ := Ideal.exists_le_maximal _ hI
  obtain ⟨c,hc,he⟩ := h P hP
  obtain ⟨n,hn⟩ := clear_dvd (c := c) (fun he => hc (he.symm ▸ P.zero_mem)) he
  exact hc (hP.isPrime.mem_of_pow_mem n (hₚ (Ideal.mem_span_singleton.mpr hn)))

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
