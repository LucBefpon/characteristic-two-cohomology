import Frontier.CechChartSolution
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial fractions on the square-coordinate cover

Laurent polynomials have finite support in the integer exponent lattice. In
the chart for a set `s`, only the variables in `s` may have negative
exponents. Every such Laurent polynomial comes from an ordinary polynomial
divided by a power of the product of the squared variables in `s`. This
description includes the empty chart and preserves the integer grading.
-/

noncomputable section

namespace CharTwo.Vertex

open MvPolynomial

set_option autoImplicit false

variable {ι K : Type} [CommRing K]

abbrev Poly (ι K : Type) [CommRing K] := MvPolynomial ι K
abbrev Laurent (ι K : Type) [CommRing K] := (ι → ℤ) →₀ K

/-- Polynomial homogeneity extended by zero to negative indices. -/
def Hom (q : ℤ) (x : Poly ι K) : Prop :=
  ∀ ⦃a : ι →₀ ℕ⦄, x.coeff a ≠ 0 → ((Finsupp.degree a : ℕ) : ℤ) = q

theorem hom_nat {n : ℕ} {x : Poly ι K} :
    Hom (n : ℤ) x ↔ x.IsHomogeneous n := by
  simp only [Hom, Int.natCast_inj, Finsupp.degree_eq_weight_one]
  rfl

theorem hom_zero (q : ℤ) : Hom q (0 : Poly ι K) := fun _ h => (h rfl).elim

theorem Hom.eq_zero {q : ℤ} {x : Poly ι K} (hx : Hom q x) (hq : q < 0) : x = 0 := by
  refine MvPolynomial.ext _ _ (fun a => ?_)
  change x.coeff a = 0
  by_contra h
  have := hx h
  omega

theorem Hom.mul {p q : ℤ} {x y : Poly ι K} (hx : Hom p x) (hy : Hom q y) :
    Hom (p + q) (x * y) := by
  by_cases hp : p < 0
  · rw [hx.eq_zero hp, zero_mul]
    exact hom_zero _
  by_cases hq : q < 0
  · rw [hy.eq_zero hq, mul_zero]
    exact hom_zero _
  have hp' : p = (p.toNat : ℤ) := by omega
  have hq' : q = (q.toNat : ℤ) := by omega
  rw [hp'] at hx
  rw [hq'] at hy
  rw [hp', hq', ← Nat.cast_add]
  exact hom_nat.mpr ((hom_nat.mp hx).mul (hom_nat.mp hy))

/-- The monomial with exponent `2d`. -/
def den (K : Type) [CommRing K] (d : ι →₀ ℕ) : Poly ι K := monomial (d + d) 1

theorem den_square (d : ι →₀ ℕ) :
    den K d = (monomial d (1 : K)) * monomial d 1 := by
  rw [monomial_mul_monomial, one_mul, den]

@[simp] theorem den_zero : den K (0 : ι →₀ ℕ) = 1 := by
  simp [den, monomial_zero']

theorem den_add (d u : ι →₀ ℕ) : den K (d+u) = den K d * den K u := by
  rw [den, den, den, monomial_mul_monomial, one_mul, add_add_add_comm]

theorem den_hom (d : ι →₀ ℕ) :
    Hom ((Finsupp.degree (d+d) : ℕ) : ℤ) (den K d) :=
  hom_nat.mpr (isHomogeneous_monomial _ rfl)

/-- Cleared exponent `a` is sent to the Laurent exponent `a - 2d`. -/
def shift (d : ι →₀ ℕ) : (ι →₀ ℕ) ↪ (ι → ℤ) where
  toFun := fun a i => (a i : ℤ) - ↑((d+d) i)
  inj' := by
    intro a b h
    exact Finsupp.ext fun i => Int.natCast_inj.mp (sub_left_inj.mp (congrFun h i))

theorem shift_apply (a d : ι →₀ ℕ) (i : ι) :
    shift d a i = (a i : ℤ) - ↑((d+d) i) := rfl

theorem shift_add (d u a : ι →₀ ℕ) :
    shift (d+u) (a+(u+u)) = shift d a := by
  funext i
  simp only [shift_apply, Finsupp.add_apply]
  omega

/-- Laurent expansion of `p / X^(2d)`. -/
def frac (d : ι →₀ ℕ) : Poly ι K →+ Laurent ι K :=
  AddMonoidHom.mk' (fun p => p.coeff.embDomain (shift d)) (by
    intro p r
    rw [AddMonoidAlgebra.coeff_add, Finsupp.embDomain_add])

@[simp] theorem frac_shift (d a : ι →₀ ℕ) (p : Poly ι K) :
    frac d p (shift d a) = p.coeff a := by
  change p.coeff.embDomain (shift d) (shift d a) = _
  exact Finsupp.embDomain_apply_self _ _ _

theorem frac_injective (d : ι →₀ ℕ) : Function.Injective (frac d (ι := ι) (K := K)) := by
  intro x y h
  refine MvPolynomial.ext x y fun a => ?_
  rw [← frac_shift d a x, h, frac_shift]

theorem frac_nonzero {d : ι →₀ ℕ} {p : Poly ι K} {e : ι → ℤ}
    (h : frac d p e ≠ 0) : ∃ a, shift d a = e ∧ p.coeff a ≠ 0 := by
  have hm := Finsupp.mem_support_iff.mpr h
  change e ∈ (p.coeff.embDomain (shift d)).support at hm
  rw [Finsupp.support_embDomain] at hm
  obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hm
  exact ⟨a,he,Finsupp.mem_support_iff.mp ha⟩

theorem frac_raise (d u : ι →₀ ℕ) (p : Poly ι K) :
    frac (d+u) (p * den K u) = frac d p := by
  refine Finsupp.ext fun e => ?_
  by_cases he : ∃ a, shift d a = e
  · obtain ⟨a,rfl⟩ := he
    rw [frac_shift d, ← shift_add d u a, frac_shift, den, coeff_mul_monomial, mul_one]
  have hr : frac d p e = 0 := by
    by_contra h
    obtain ⟨a,h',_⟩ := frac_nonzero h
    exact he ⟨a,h'⟩
  rw [hr]
  by_contra h
  obtain ⟨b,hb,hc⟩ := frac_nonzero h
  rw [den, coeff_mul_monomial'] at hc
  by_cases hu : u + u ≤ b
  · apply he
    refine ⟨b - (u+u),?_⟩
    rw [← shift_add d u, tsub_add_cancel_of_le hu, hb]
  simp [hu] at hc

theorem frac_eq {d u : ι →₀ ℕ} {p r : Poly ι K} :
    frac d p = frac u r ↔ p * den K u = r * den K d := by
  rw [← (frac_injective (K := K) (d+u)).eq_iff, frac_raise,
      add_comm d u, frac_raise]

/-- Exponents of `(∏ i ∈ s, X i)^m`. -/
def block (s : Finset ι) (m : ℕ) : ι →₀ ℕ := Finsupp.indicator s fun _ _ => m

theorem block_mem {i : ι} {s : Finset ι} (hi : i ∈ s) (m : ℕ) :
    block s m i = m := Finsupp.indicator_of_mem hi _

theorem block_notMem {i : ι} {s : Finset ι} (hi : i ∉ s) (m : ℕ) :
    block s m i = 0 := Finsupp.indicator_of_notMem hi _

@[simp] theorem block_empty (m : ℕ) : block (∅ : Finset ι) m = 0 :=
  Finsupp.ext fun i => block_notMem (Finset.notMem_empty i) m

@[simp] theorem block_zero (s : Finset ι) : block s 0 = 0 := by
  refine Finsupp.ext fun i => ?_
  by_cases h : i ∈ s
  · exact block_mem h 0
  exact block_notMem h 0

theorem block_add (s : Finset ι) (m n : ℕ) :
    block s (m+n) = block s m + block s n := by
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.add_apply]
  by_cases h : i ∈ s
  · simp only [block_mem h]
  simp only [block_notMem h, add_zero]

theorem den_block_pow (s : Finset ι) (m : ℕ) :
    den K (block s m) = (den K (block s 1)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [block_add, den_add, ih, pow_succ]

theorem den_block_prod (s : Finset ι) :
    den K (block s 1) = ∏ i ∈ s, ((X i : Poly ι K) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hblock : block (insert i s) 1 = Finsupp.single i 1 + block s 1 := by
      refine Finsupp.ext fun j => ?_
      rw [Finsupp.add_apply, Finsupp.single_apply]
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl, block_mem (Finset.mem_insert_self i s), block_notMem hi, add_zero]
      rw [ite_eq_right h, zero_add]
      by_cases hs : j ∈ s
      · rw [block_mem hs, block_mem (Finset.mem_insert_of_mem hs)]
      rw [block_notMem hs, block_notMem (by simp [hs, Ne.symm h])]
    rw [hblock, den_add, ih, Finset.prod_insert hi, den_square, pow_two]
    rfl

variable [Fintype ι]

theorem degree_eq (a : ι →₀ ℕ) : ((Finsupp.degree a : ℕ) : ℤ) = ∑ i, (a i : ℤ) := by
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    simp [Finsupp.notMem_support_iff.mp hi]

theorem degree_shift (d a : ι →₀ ℕ) :
    ∑ i, shift d a i = ((Finsupp.degree a : ℕ) : ℤ) - ((Finsupp.degree (d+d) : ℕ) : ℤ) := by
  simp only [shift_apply, Finset.sum_sub_distrib, degree_eq]

/-- Support condition for a localization, without a grading restriction. -/
def On (s : Finset ι) (x : Laurent ι K) : Prop :=
  ∀ ⦃e : ι → ℤ⦄, x e ≠ 0 → ∀ i, e i < 0 → i ∈ s

/-- Integer grading of a Laurent polynomial. -/
def Pure (q : ℤ) (x : Laurent ι K) : Prop :=
  ∀ ⦃e : ι → ℤ⦄, x e ≠ 0 → ∑ i, e i = q

omit [Fintype ι] in
theorem on_frac (s : Finset ι) (m : ℕ) (p : Poly ι K) :
    On s (frac (block s m) p) := by
  intro e h i hi
  obtain ⟨a,rfl,_⟩ := frac_nonzero h
  by_contra hn
  simp only [shift_apply, Finsupp.add_apply, block_notMem hn] at hi
  omega

theorem pure_frac {d : ι →₀ ℕ} {q : ℤ} {p : Poly ι K} :
    Pure q (frac d p) ↔ Hom (q + ((Finsupp.degree (d+d) : ℕ) : ℤ)) p := by
  constructor
  · intro h a ha
    have hx := h (e := shift d a) (by rwa [frac_shift])
    rw [degree_shift] at hx
    omega
  · intro h e he
    obtain ⟨a,rfl,ha⟩ := frac_nonzero he
    rw [degree_shift, h ha]
    omega

/-- A single power clears all the denominators on a chart. -/
theorem On.presentation {s : Finset ι} {x : Laurent ι K} (h : On s x) :
    ∃ (m : ℕ) (p : Poly ι K), x = frac (block s m) p := by
  let m : ℕ := x.support.sup fun e => s.sup fun i => (-e i).toNat
  let d := block s m
  have hr : (x.support : Set (ι → ℤ)) ⊆ Set.range (shift d) := by
    intro e he
    have hne : x e ≠ 0 := Finsupp.mem_support_iff.mp he
    have bound (i : ι) : 0 ≤ e i + ((d+d) i : ℤ) := by
      by_cases hi : i ∈ s
      · have hm : (-e i).toNat ≤ m :=
          le_trans (Finset.le_sup (f := fun j => (-e j).toNat) hi)
            (Finset.le_sup (f := fun e => s.sup fun j => (-e j).toNat) he)
        simp only [d, Finsupp.add_apply, block_mem hi]
        omega
      have : ¬ e i < 0 := fun hlt => hi (h hne i hlt)
      omega
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i => (e i + ((d+d) i : ℤ)).toNat), ?_⟩
    funext i
    rw [shift_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Int.toNat_of_nonneg (bound i)]
    omega
  exact ⟨m, AddMonoidAlgebra.ofCoeff (x.comapDomain (shift d) (shift d).injective.injOn),
    (Finsupp.embDomain_comapDomain hr).symm⟩

theorem presentation (x : Laurent ι K) : ∃ d p, x = frac d p (K := K) := by
  have h : On Finset.univ x := fun _ _ i _ => Finset.mem_univ i
  obtain ⟨m,p,hp⟩ := h.presentation
  exact ⟨_,p,hp⟩

end CharTwo.Vertex
