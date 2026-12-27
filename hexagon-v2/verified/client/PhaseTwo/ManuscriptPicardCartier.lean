import CharTwo.Cartier

/-!
# Frobenius coordinates for the split Springer presentation

The argument of `CharTwo.Cartier` is used at the characteristic of
the ground field in §10.3. The basis over the Frobenius subfield may
be infinite.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open MvPolynomial

structure Parts (p : ℕ) (A : Type) [CommRing A] where
  Index : Type
  vector : Index → A
  part : Index → A →+ A
  project : ∀ i x y, part i (x ^ p * y) = x * part i y
  recover : ∀ a : A, ∃ s : Finset Index, ∀ t : Finset Index, s ⊆ t →
    ∑ i ∈ t, (part i a) ^ p * vector i = a

namespace Parts
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

/-- The scalar coordinates use the vector space structure by restriction
along Frobenius. -/
def field : Parts p K := by
  classical
  letI inst : Module K K := Module.compHom K (frobenius K p)
  let b := Module.Basis.ofVectorSpace K K
  refine ⟨_, b, fun i => (b.coord i).toAddMonoidHom, ?_, ?_⟩
  · intro i x y
    exact @LinearMap.map_smul K K K _ _ _ inst Semiring.toModule (b.coord i) x y
  · intro a
    refine ⟨(b.repr a).support, fun t ht => ?_⟩
    rw [← Finset.sum_subset ht (by
      intro i _ hi
      simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
        Finsupp.notMem_support_iff.mp hi, zero_pow ((Fact.out : p.Prime).ne_zero), zero_mul])]
    exact b.linearCombination_repr a

variable {K} {ι : Type}

def residue (d : ι →₀ ℕ) : ι →₀ ℕ := Finsupp.mapRange (· % p) (Nat.zero_mod _) d
def divide (d : ι →₀ ℕ) : ι →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div _) d

omit [Fact p.Prime] in
theorem split_exp (d : ι →₀ ℕ) : p • divide p d + residue p d = d := by
  ext i
  simp only [Finsupp.add_apply,Finsupp.smul_apply,divide,residue,Finsupp.mapRange_apply,
    smul_eq_mul,Nat.div_add_mod]

theorem divide_add (e d : ι →₀ ℕ) : divide p (p • e + d) = e + divide p d := by
  ext i
  simp only [Finsupp.add_apply,Finsupp.smul_apply,divide,Finsupp.mapRange_apply,smul_eq_mul]
  rw [add_comm,Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos,add_comm]

omit [Fact p.Prime] in
theorem residue_add (e d : ι →₀ ℕ) : residue p (p • e + d) = residue p d := by
  ext i
  simp only [Finsupp.add_apply,Finsupp.smul_apply,residue,Finsupp.mapRange_apply,smul_eq_mul]
  rw [add_comm,Nat.add_mul_mod_self_left]

variable {p}

variable (b : Parts p K)

open Classical in
/-- Extract one residue class of the exponents and one scalar coordinate. -/
def extract (t : (ι →₀ ℕ) × b.Index) :
    MvPolynomial ι K →+ MvPolynomial ι K :=
  (Finsupp.liftAddHom fun d : ι →₀ ℕ =>
    if residue p d = t.1 then (monomial (divide p d)).toAddMonoidHom.comp (b.part t.2)
    else 0).comp (basisMonomials ι K).repr.toLinearMap.toAddMonoidHom

open Classical in
omit [CharP K p] [Fact p.Prime] in
theorem extract_monomial (t : (ι →₀ ℕ) × b.Index) (d : ι →₀ ℕ) (c : K) :
    b.extract t (monomial d c) =
      if residue p d = t.1 then monomial (divide p d) (b.part t.2 c) else 0 := by
  rw [extract, AddMonoidHom.comp_apply]
  have e : (basisMonomials ι K).repr.toLinearMap.toAddMonoidHom (monomial d c) = Finsupp.single d c := rfl
  rw [e]
  rw [Finsupp.liftAddHom_apply_single]
  split <;> rfl

theorem extract_project (t : (ι →₀ ℕ) × b.Index) (x y : MvPolynomial ι K) :
    b.extract t (x ^ p * y) = x * b.extract t y := by
  classical
  induction x using MvPolynomial.induction_on' with
  | add x z hx hz => rw [add_pow_char _ _ p, add_mul, map_add, hx, hz, add_mul]
  | monomial e a =>
    induction y using MvPolynomial.induction_on' with
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
    | monomial d c =>
      rw [monomial_pow,monomial_mul_monomial,extract_monomial,
        residue_add,divide_add,project,extract_monomial]
      split
      · rw [monomial_mul_monomial]
      · rw [mul_zero]

def polyVector (t : (ι →₀ ℕ) × b.Index) : MvPolynomial ι K := monomial t.1 (b.vector t.2)

omit [CharP K p] in
theorem recover_monomial (d : ι →₀ ℕ) (c : K) :
    ∃ s : Finset ((ι →₀ ℕ) × b.Index), ∀ t, s ⊆ t →
      ∑ i ∈ t, (b.extract i (monomial d c)) ^ p * b.polyVector i = monomial d c := by
  classical
  obtain ⟨s, hs⟩ := b.recover c
  let j : b.Index ↪ (ι →₀ ℕ) × b.Index := ⟨fun i => (residue p d, i), fun _ _ h => congrArg Prod.snd h⟩
  refine ⟨s.map j, fun t ht => ?_⟩
  let u := t.preimage j j.injective.injOn
  have hu : s ⊆ u := fun i hi => Finset.mem_preimage.mpr (ht (Finset.mem_map_of_mem _ hi))
  have ht' : u.map j ⊆ t := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_preimage.mp hk
  rw [← Finset.sum_subset ht' (by
    rintro ⟨r, i⟩ hi hn
    have h : residue p d ≠ r := by
      rintro rfl
      exact hn (Finset.mem_map_of_mem j (Finset.mem_preimage.mpr hi : i ∈ u))
    rw [extract_monomial, ite_eq_right h,zero_pow (Fact.out : p.Prime).ne_zero,zero_mul]), Finset.sum_map]
  conv_rhs => rw [← hs u hu, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change b.extract (residue p d, i) _ ^ p * monomial (residue p d) (b.vector i) = _
  rw [extract_monomial, ite_eq_left rfl,monomial_pow,monomial_mul_monomial,split_exp]

def polynomial (ι : Type) : Parts p (MvPolynomial ι K) where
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
      simp only [map_add, add_pow_char _ _ p, add_mul, Finset.sum_add_distrib]
      rw [hs u (Finset.subset_union_left.trans hu), ht u (Finset.subset_union_right.trans hu)]


end Parts
end PhaseTwo.ManuscriptPicard.Unipotent
