import CharTwo.SymbolBiOrderGood

/-! # Shifting a Laurent exponent by the degree of each Cartan label

Only summands with nonnegative translated exponent are used in the
multiplication theorem, so truncation to natural numbers is exact there.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def shiftable (j : ℤ) (x : d.Cartan) : Prop :=
  ∀ i : d.Λ, x.val.coeff i ≠ 0 → 0 ≤ j + d.degree i.val

def cartanShift (j : ℤ) : d.Cartan →ₗ[K] Polynomial d.Cartan :=
  d.cartanFamily.extend (C := Polynomial d.Cartan) fun i =>
    ((Polynomial.monomial (R := d.Cartan) (j + d.degree i.val).toNat).restrictScalars K).comp
      (d.cartanFamily.incl i)

theorem cartanShift_incl (j : ℤ) (i : d.Λ) (x : d.cartanFamily.space i) :
    d.cartanShift j (d.cartanFamily.incl i x) =
      Polynomial.monomial (j + d.degree i.val).toNat (d.cartanFamily.incl i x) := by
  rw [cartanShift,d.cartanFamily.extend_incl]
  rfl

theorem cartanShift_one : d.cartanShift 0 1 = 1 := by
  rw [← d.cartanFamily.incl_unit,d.cartanShift_incl,d.cartanFamily.incl_unit,
    AddSubmonoid.coe_zero,d.degree_zero,zero_add,Int.toNat_zero,Polynomial.monomial_zero_one]

theorem cartanShift_mul {j k : ℤ} {x y : d.Cartan} (hx : d.shiftable j x) (hy : d.shiftable k y) :
    d.cartanShift (j+k) (x*y) = d.cartanShift j x * d.cartanShift k y := by
  rw [← d.cartanFamily.total x,← d.cartanFamily.total y]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
  have hx' := hx a (Finsupp.mem_support_iff.mp ha)
  have hy' := hy b (Finsupp.mem_support_iff.mp hb)
  rw [d.cartanFamily.incl_mul,d.cartanShift_incl,d.cartanShift_incl,
    d.cartanShift_incl,Polynomial.monomial_mul_monomial,d.cartanFamily.incl_mul,
    AddSubmonoid.coe_add,d.degree_add]
  rw [show (j+k + (d.degree a.val + d.degree b.val)).toNat =
    (j+d.degree a.val).toNat + (k+d.degree b.val).toNat by omega]

theorem cartanShift_raw (j : ℤ) (x : d.Cartan) (n : ℕ) (i : d.Λ) :
    ((d.cartanShift j x).coeff n).val.coeff i =
      if n = (j + d.degree i.val).toNat then x.val.coeff i else 0 := by
  induction x using d.cartanFamily.induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,Polynomial.coeff_add,Subalgebra.coe_add,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,hx,hy,Subalgebra.coe_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    split <;> simp
  | hom a x =>
    rw [d.cartanShift_incl,Polynomial.coeff_monomial]
    by_cases hn : n = (j + d.degree a.val).toNat
    · subst n
      rw [Finsupp.single_eq_same]
      by_cases hi : i = a
      · subst i
        rw [ite_eq_left rfl]
      rw [d.cartanFamily.incl_val,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hi]
      simp
    rw [Finsupp.single_eq_of_ne hn]
    by_cases hi : i = a
    · subst i
      rw [ite_eq_right hn]
      rfl
    rw [d.cartanFamily.incl_val,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hi]
    simp

theorem cartanShift_coeff {j : ℤ} {x : d.Cartan} (hx : d.shiftable j x) (n : ℕ) (i : d.Λ) :
    ((d.cartanShift j x).coeff n).val.coeff i =
      if j + d.degree i.val = n then x.val.coeff i else 0 := by
  rw [d.cartanShift_raw]
  by_cases hi : x.val.coeff i = 0
  · simp [hi]
  have := hx i hi
  split <;> split <;> first | rfl | omega

end CharTwo.AffineGroup.Flag.Data
