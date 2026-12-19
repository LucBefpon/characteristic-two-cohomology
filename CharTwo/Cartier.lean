import CharTwo.Frobenius
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coordinates for Frobenius

For a polynomial algebra over any characteristic-two field, expand each
coefficient in a basis over the squares and split every exponent by parity.
The result is a family of additive operators with the projection formula
for Frobenius. A finite reconstruction formula survives smooth retracts,
even when the field is imperfect and has infinite degree over its squares.
-/
namespace CharTwo
open MvPolynomial
noncomputable section
set_option autoImplicit false

/-- A family of Cartier operators with a locally finite reconstruction
formula. No independence of the chosen family is required. -/
structure Cartier (A : Type) [CommRing A] where
  Index : Type
  vector : Index → A
  part : Index → A →+ A
  project : ∀ i x y, part i (x ^ 2 * y) = x * part i y
  recover : ∀ a : A, ∃ s : Finset Index, ∀ t : Finset Index, s ⊆ t →
    ∑ i ∈ t, (part i a) ^ 2 * vector i = a

namespace Cartier
variable (K : Type) [Field K] [CharP K 2]

/-- The scalar coordinates use the vector space structure by restriction
along Frobenius. -/
def field : Cartier K := by
  classical
  letI inst : Module K K := Module.compHom K (frobenius K 2)
  let b := Module.Basis.ofVectorSpace K K
  refine ⟨_, b, fun i => (b.coord i).toAddMonoidHom, ?_, ?_⟩
  · intro i x y
    exact @LinearMap.map_smul K K K _ _ _ inst Semiring.toModule (b.coord i) x y
  · intro a
    refine ⟨(b.repr a).support, fun t ht => ?_⟩
    rw [← Finset.sum_subset ht (by
      intro i _ hi
      simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
        Finsupp.notMem_support_iff.mp hi, zero_pow (by decide : 2 ≠ 0), zero_mul])]
    exact b.linearCombination_repr a

variable {K} {ι : Type}

def parity (d : ι →₀ ℕ) : ι →₀ ℕ := Finsupp.mapRange (· % 2) rfl d
def half (d : ι →₀ ℕ) : ι →₀ ℕ := Finsupp.mapRange (· / 2) rfl d

theorem half_parity (d : ι →₀ ℕ) : half d + half d + parity d = d := by
  ext i
  simp only [Finsupp.add_apply, half, parity, Finsupp.mapRange_apply]
  omega

theorem half_add (e d : ι →₀ ℕ) : half (e + e + d) = e + half d := by
  ext i
  simp only [Finsupp.add_apply, half, Finsupp.mapRange_apply]
  omega

theorem parity_add (e d : ι →₀ ℕ) : parity (e + e + d) = parity d := by
  ext i
  simp only [Finsupp.add_apply, parity, Finsupp.mapRange_apply]
  omega

variable (b : Cartier K)

open Classical in
/-- Extract one parity of the exponents and one scalar coordinate. -/
def extract (t : (ι →₀ ℕ) × b.Index) :
    MvPolynomial ι K →+ MvPolynomial ι K :=
  (Finsupp.liftAddHom fun d : ι →₀ ℕ =>
    if parity d = t.1 then (monomial (half d)).toAddMonoidHom.comp (b.part t.2)
    else 0).comp (basisMonomials ι K).repr.toLinearMap.toAddMonoidHom

open Classical in
omit [CharP K 2] in
theorem extract_monomial (t : (ι →₀ ℕ) × b.Index) (d : ι →₀ ℕ) (c : K) :
    b.extract t (monomial d c) =
      if parity d = t.1 then monomial (half d) (b.part t.2 c) else 0 := by
  rw [extract, AddMonoidHom.comp_apply]
  have e : (basisMonomials ι K).repr.toLinearMap.toAddMonoidHom (monomial d c) = Finsupp.single d c := rfl
  rw [e]
  rw [Finsupp.liftAddHom_apply_single]
  split <;> rfl

theorem extract_project (t : (ι →₀ ℕ) × b.Index) (x y : MvPolynomial ι K) :
    b.extract t (x ^ 2 * y) = x * b.extract t y := by
  classical
  induction x using MvPolynomial.induction_on' with
  | add x z hx hz => rw [AffineGroup.add_sq K, add_mul, map_add, hx, hz, add_mul]
  | monomial e a =>
    induction y using MvPolynomial.induction_on' with
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
    | monomial d c =>
      rw [sq, monomial_mul_monomial, monomial_mul_monomial, extract_monomial,
        parity_add, half_add, ← sq, project, extract_monomial]
      split
      · rw [monomial_mul_monomial]
      · rw [mul_zero]

def polyVector (t : (ι →₀ ℕ) × b.Index) : MvPolynomial ι K := monomial t.1 (b.vector t.2)

omit [CharP K 2] in
theorem recover_monomial (d : ι →₀ ℕ) (c : K) :
    ∃ s : Finset ((ι →₀ ℕ) × b.Index), ∀ t, s ⊆ t →
      ∑ i ∈ t, (b.extract i (monomial d c)) ^ 2 * b.polyVector i = monomial d c := by
  classical
  obtain ⟨s, hs⟩ := b.recover c
  let j : b.Index ↪ (ι →₀ ℕ) × b.Index := ⟨fun i => (parity d, i), fun _ _ h => congrArg Prod.snd h⟩
  refine ⟨s.map j, fun t ht => ?_⟩
  let u := t.preimage j j.injective.injOn
  have hu : s ⊆ u := fun i hi => Finset.mem_preimage.mpr (ht (Finset.mem_map_of_mem _ hi))
  have ht' : u.map j ⊆ t := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_preimage.mp hk
  rw [← Finset.sum_subset ht' (by
    rintro ⟨r, i⟩ hi hn
    have h : parity d ≠ r := by
      rintro rfl
      exact hn (Finset.mem_map_of_mem j (Finset.mem_preimage.mpr hi : i ∈ u))
    rw [extract_monomial, ite_eq_right h, sq, zero_mul, zero_mul]), Finset.sum_map]
  conv_rhs => rw [← hs u hu, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change b.extract (parity d, i) _ ^ 2 * monomial (parity d) (b.vector i) = _
  rw [extract_monomial, ite_eq_left rfl, sq, monomial_mul_monomial, monomial_mul_monomial,
    half_parity, sq]

def polynomial (ι : Type) : Cartier (MvPolynomial ι K) where
  Index := (ι →₀ ℕ) × b.Index
  vector := b.polyVector
  part := b.extract
  project := b.extract_project
  recover a := by
    classical
    induction a using MvPolynomial.induction_on' with
    | monomial d c => exact b.recover_monomial d c
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      refine ⟨s ∪ t, fun u hu => ?_⟩
      simp only [map_add, AffineGroup.add_sq K, add_mul, Finset.sum_add_distrib]
      rw [hs u (Finset.subset_union_left.trans hu), ht u (Finset.subset_union_right.trans hu)]

end Cartier
end
end CharTwo
