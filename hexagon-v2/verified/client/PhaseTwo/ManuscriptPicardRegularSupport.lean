import PhaseTwo.ManuscriptPicardRegularLocus

/-!
# Irreducible support and the good locus

We use irreducibility only on the underlying reduced variety.
Reducedness of the character fibre itself will be proved separately.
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

/-- Geometric irreducibility on an affine chart over an algebraically
closed field, expressed by primality of its nilradical. -/
structure OneComponent (A : Type) [CommRing A] : Prop where
  inhabited : Nontrivial A
  prime : ∀ x y : A, x*y = 0 → IsNilpotent x ∨ IsNilpotent y

namespace OneComponent

theorem prime_nilpotent (h : OneComponent A) {x y : A} (hxy : IsNilpotent (x*y)) :
    IsNilpotent x ∨ IsNilpotent y := by
  obtain ⟨n,hn⟩ := hxy
  rw [mul_pow] at hn
  exact (h.prime _ _ hn).imp IsNilpotent.of_pow IsNilpotent.of_pow

theorem idempotent (h : OneComponent A) (e : A) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases h.prime e (1-e) (by rw [mul_sub,mul_one,he.eq,sub_self]) with h₁|h₁
  · exact Or.inl (he.eq_zero_of_isNilpotent h₁)
  · exact Or.inr (sub_eq_zero.mp (he.one_sub.eq_zero_of_isNilpotent h₁)).symm

theorem domain [IsReduced A] (h : OneComponent A) : IsDomain A :=
  (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
    ⟨⟨fun he => (h.prime _ _ he).imp IsNilpotent.eq_zero IsNilpotent.eq_zero⟩, h.inhabited⟩

theorem away (h : OneComponent A) (hc : ¬ IsNilpotent c) :
    OneComponent (Localization.Away c) := by
  let S := Localization.Away c
  let f := algebraMap A S
  have unit : IsUnit (f c) := IsLocalization.Away.algebraMap_isUnit c
  have hl {x : S} {a : A} {n : ℕ} (he : x * f c ^ n = f a) (ha : IsNilpotent a) :
      IsNilpotent x := by
    obtain ⟨m,hm⟩ := ha.map f
    rw [← he,mul_pow] at hm
    exact ⟨m,((unit.pow n).pow m).mul_left_eq_zero.mp hm⟩
  refine ⟨⟨⟨1,0,?_⟩⟩,?_⟩
  · intro he
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq c
      (show f 1 = f 0 by rw [map_one,map_zero]; exact he)
    rw [mul_one,mul_zero] at hn
    exact hc ⟨n,hn⟩
  intro x y hxy
  obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj c x
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj c y
  have he : f (a*b) = f 0 := by
    rw [map_mul,show f a = _ from ha.symm,show f b = _ from hb.symm,
      mul_mul_mul_comm,hxy,zero_mul,map_zero]
  obtain ⟨i,hi⟩ := IsLocalization.Away.exists_of_eq c he
  rw [mul_zero] at hi
  have hn := (h.prime _ _ hi).resolve_left (fun hn => hc hn.of_pow)
  exact (h.prime_nilpotent hn).imp (hl ha) (hl hb)

variable [Algebra K A] [Algebra.FiniteType K A]

theorem smooth (h : OneComponent A) (p : ℕ) [Fact p.Prime] [CharP K p]
    (hs : InfSmooth K A) : IsDomain A ∧ IsIntegrallyClosed A := by
  obtain ⟨C⟩ := open_parts p hs
  let := Algebra.FiniteType.isNoetherianRing K A
  let := h.inhabited
  let hd := C.domain h.idempotent
  exact ⟨hd,C.integrallyClosed⟩

theorem smooth_away (h : OneComponent A) (p : ℕ) [Fact p.Prime] [CharP K p]
    (hc : ¬ IsNilpotent c) (hs : InfSmooth K (Localization.Away c)) :
    IsDomain (Localization.Away c) ∧ IsIntegrallyClosed (Localization.Away c) := by
  let := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A)
    (OrbitOpen.away_finiteType c)
  exact (h.away hc).smooth p hs

end OneComponent

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
