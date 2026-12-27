import PhaseTwo.ManuscriptDegreesRecurrence

/-! # Generating series for the character recurrence -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

abbrev GroupRing (F : G.Flag) := AddMonoidAlgebra ℤ F.P

theorem finite (I : Ideal B) (q : ℕ) :
    (Function.support (dimension red d I q)).Finite := by
  have h := d.weight_support (G.cupUntwist red.smooth).rep _
    (cup_untwist_finite G q)
  apply h.subset
  intro a ha h0
  have hz : part red d q a = ⊥ := (nat_part red d _ _).trans h0
  exact ha (dimension_zero red d fun x hx => by
    rw [hz,Submodule.mem_bot] at hx
    rw [hx]
    exact I.zero_mem)

def row (I : Ideal B) (q : ℕ) : GroupRing F :=
  .ofCoeff (Finsupp.ofSupportFinite _ (finite red d I q))

def series (I : Ideal B) : Formal.Series (GroupRing F) := Formal.sum (row red d I) id Formal.locallyFinite_id

theorem coefficient (I : Ideal B) (q : ℕ) (a : F.P) :
    (MvPowerSeries.coeff (Finsupp.single () q) (series red d I)).coeff a = dimension red d I q a := by
  rw [series,Formal.coefficient_id]
  rfl

theorem base : series red d ⊥ = Formal.sum (d.cupChar red) id Formal.locallyFinite_id := by
  apply Formal.ext
  intro q
  have hs : MvPowerSeries.coeff (Finsupp.single () q) (Formal.sum (d.cupChar red) id Formal.locallyFinite_id) =
      d.cupChar red q := Formal.coefficient_id _ _
  rw [hs]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  exact (coefficient red d ⊥ q a).trans (dimension_bottom red d q a)

theorem at_zero (I : Ideal B) (h : ∀ i : ℕ, 0 < i → ∀ b, ∀ x ∈ part red d i b, x ∈ I) :
    series red d I = MvPowerSeries.C (row red d I 0) := by
  apply Formal.ext
  intro q
  by_cases hq : q = 0
  · subst q
    rw [series,Formal.coefficient_id,Finsupp.single_zero,MvPowerSeries.coeff_zero_C]
  rw [MvPowerSeries.coeff_C_of_ne_zero (by simpa using hq)]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  exact (coefficient red d I q a).trans (dimension_zero red d (h q (by omega) a))

def expand {R : Type} [CommRing R] : Polynomial R →+* Formal.Series R :=
  Polynomial.eval₂RingHom MvPowerSeries.C (MvPowerSeries.X ())

theorem expand_C {R : Type} [CommRing R] (x : R) :
    expand (Polynomial.C x) = MvPowerSeries.C x := by
  simp [expand]

theorem expand_X {R : Type} [CommRing R] :
    expand (Polynomial.X : Polynomial R) = MvPowerSeries.X () := by
  simp [expand]

def monomial (i : ℕ) (b : F.P) : Polynomial (GroupRing F) :=
  Polynomial.C (AddMonoidAlgebra.single b 1) * Polynomial.X ^ i

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem monomial_constant {i : ℕ} (hi : 0 < i) (b : F.P) :
    (monomial i b).coeff 0 = 0 := by
  rw [monomial,Polynomial.coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem shifted (I : Ideal B) (i : ℕ) (b : F.P) (q : ℕ) (a : F.P) :
    (MvPowerSeries.coeff (Finsupp.single () q) (expand (monomial i b) * series red d I)).coeff a =
      dimension red d I ((q : ℤ)-i) (a-b) := by
  rw [monomial,map_mul expand,expand_C,map_pow expand,expand_X,MvPowerSeries.X_pow_eq,mul_assoc,
    MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_single, ← Finsupp.single_tsub,one_mul]
  split
  · rename_i hi
    have he := AddMonoidAlgebra.coeff_single_mul_add
      (MvPowerSeries.coeff (Finsupp.single () (q-i)) (series red d I)) 1 b (a-b)
    rw [add_sub_cancel,one_mul,coefficient,Nat.cast_sub hi] at he
    exact he
  rename_i hi
  rw [mul_zero]
  symm
  apply dimension_zero
  intro x hx
  rw [zero_below red d (by omega : (q : ℤ)-i < 0),Submodule.mem_bot] at hx
  rw [hx]
  exact I.zero_mem

theorem cut {I : Ideal B} (hI : Stable red d I) {i : ℕ} {b : F.P}
    {x : B} (hx : x ∈ part red d i b) (hne : x ≠ 0) :
    series red d I = series red d (over I x) +
      expand (monomial i b) * series red d (under I x) := by
  apply Formal.ext
  intro q
  rw [map_add]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  exact (coefficient red d I q a).trans ((recurrence red d hI hx hne q a).trans
    (congrArg₂ (· + ·) (coefficient red d (over I x) q a).symm
      (shifted red d (under I x) i b q a).symm))


end Rational

end
end PhaseTwo.ManuscriptDegrees
