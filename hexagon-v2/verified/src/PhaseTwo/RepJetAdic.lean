import CharTwo.IntegralPower
import Mathlib.RingTheory.Filtration
import PhaseTwo.MultiplicityLocal

/-!
# Extraction of square roots in the adic topology

The Artin–Rees lemma applied to finite Frobenius shows that a sufficiently
high-order relation on a fixed power forces any prescribed finite order
on its root. This gives reduced étale charts without using excellence or
forming completions.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]

theorem finite_ideal_order [IsNoetherianRing R] (f : R →+* S) (hf : f.Finite)
    (hi : Function.Injective f) (I : Ideal R) (n : ℕ) :
    ∃ m : ℕ, ∀ a : R, f a ∈ (I.map f)^m → a ∈ I^n := by
  let := f.toAlgebra
  let : Module.Finite R S := hf
  let l := Algebra.linearMap R S
  obtain ⟨k,hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I l.range
  refine ⟨n+k,fun a ha => ?_⟩
  have he : l a ∈ (I^(n+k) • (⊤ : Submodule R S)) := by
    rw [Ideal.smul_top_eq_map,Ideal.map_pow]
    exact ha
  have hmem : l a ∈ I^(n+k) • (⊤ : Submodule R S) ⊓ l.range := ⟨he,a,rfl⟩
  rw [hk (n+k) (by omega),Nat.add_sub_cancel] at hmem
  have hm : l a ∈ I^n • l.range :=
    (smul_mono_right _ inf_le_right : I^n • (I^k • ⊤ ⊓ l.range) ≤ I^n • l.range) hmem
  rw [← Submodule.map_top,← Submodule.map_smul'',Ideal.smul_eq_mul,Ideal.mul_top] at hm
  obtain ⟨b,hb,heq⟩ := hm
  exact hi heq ▸ hb

theorem adic_frobenius (K : Type) [Field K] [IsAlgClosed K]
    [Algebra K R] [Algebra.FiniteType K R] [IsReduced R] [CharP R 2]
    (I : Ideal R) (n e : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∀ a : R, a^(2^e) ∈ I^(m+1) → a ∈ I^n := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let f := iterateFrobenius R 2 e
  obtain ⟨k,hk⟩ := finite_ideal_order f (Normalization.finite_power K e)
    (iterateFrobenius_inj R 2 e) I n
  have hle : I ≤ (I.map f).radical := by
    intro a ha
    exact ⟨2^e,Ideal.mem_map_of_mem f ha⟩
  obtain ⟨q,hq⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Ideal.fg_of_isNoetherianRing I)
  refine ⟨q*k+n,by omega,fun a ha => hk a ?_⟩
  have hm : I^(q*k) ≤ (I.map f)^k := by
    rw [pow_mul]
    exact pow_le_pow_left' hq k
  exact hm (Ideal.pow_le_pow_right (by omega : q*k ≤ q*k+n+1) ha)

theorem adic_power (K : Type) [Field K] [IsAlgClosed K]
    [Algebra K R] [Algebra.FiniteType K R] [IsReduced R] [CharP R 2]
    (I : Ideal R) (n e : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∀ a : R, a^e ∈ I^(m+1) → a ∈ I^n := by
  obtain ⟨m,hm,he⟩ := adic_frobenius K I n e
  refine ⟨m,hm,fun a ha => he a ?_⟩
  have h : e ≤ 2^e := (Nat.lt_two_pow_self).le
  rw [← Nat.sub_add_cancel h,pow_add a]
  exact Ideal.mul_mem_left _ _ ha


end PhaseTwo.Rep
