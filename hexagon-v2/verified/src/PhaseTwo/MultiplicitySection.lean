import PhaseTwo.MultiplicityColength

/-!
# Growth of a subscheme through a rational point

We allow an arbitrary defining ideal. Subschemes missing the point
give identically zero lengths. Passing to a closed subscheme can only
decrease the growth order.
-/
namespace PhaseTwo.Multiplicity
open CharTwo Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {m I J : Ideal R} {d n : ℕ} {a b : R}

def sectionLengths (K : Type) [Field K] [Algebra K R] (m I : Ideal R) : Sequence :=
  fun q => colength K (I ⊔ m^q)

theorem sectionLengths_bot (K : Type) [Field K] [Algebra K R] (m : Ideal R) :
    sectionLengths K m ⊥ = hilbertSamuel K m := by
  funext q
  rw [sectionLengths,show (⊥ : Ideal R) ⊔ m^q = m^q from sup_eq_right.mpr bot_le]
  rfl

theorem sectionLengths_eq (K : Type) [Field K] [Algebra K R] (m I : Ideal R) :
    sectionLengths K m I = hilbertSamuel K (m.map (Ideal.Quotient.mkₐ K I)) := by
  funext q
  unfold sectionLengths hilbertSamuel colength
  rw [← Ideal.map_pow]
  exact congrArg Int.ofNat (DoubleQuot.quotQuotEquivQuotSupₐ K I (m^q)).toLinearEquiv.finrank_eq.symm

theorem sectionLengths_nonneg (K : Type) [Field K] [Algebra K R] (m I : Ideal R) (n : ℕ) :
    0 ≤ sectionLengths K m I n := Int.natCast_nonneg _

theorem Rational.section_point (h : Rational K m) (I : Ideal R) :
    Rational K (m.map (Ideal.Quotient.mkₐ K I)) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
  obtain ⟨c,hc⟩ := h x
  refine ⟨c,?_⟩
  rw [← (Ideal.Quotient.mkₐ K I).commutes,← map_sub]
  exact Ideal.mem_map_of_mem _ hc

variable [Algebra.FiniteType K R]

theorem Rational.section_finite (h : Rational K m) (I : Ideal R) (q : ℕ) :
    Module.Finite K (R ⧸ I ⊔ m^q) := by
  let := h.finite q
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ K
    (show m^q ≤ I ⊔ m^q from le_sup_right)).toLinearMap
    (Ideal.Quotient.factor_surjective le_sup_right)

theorem Rational.section_numerical (h : Rational K m) (I : Ideal R) :
    Numerical (sectionLengths K m I) := by
  rw [sectionLengths_eq]
  exact (h.section_point I).numerical

theorem Rational.section_anti (h : Rational K m) (hIJ : I ≤ J) (q : ℕ) :
    sectionLengths K m J q ≤ sectionLengths K m I q := by
  let := h.section_finite I q
  exact colength_anti K (sup_le_sup_right hIJ _)

theorem Rational.section_inherit (h : Rational K m) (hIJ : I ≤ J)
    (hI : Reaches (sectionLengths K m I) d 0) :
    Reaches (sectionLengths K m J) d 0 :=
  (h.section_numerical J).bounded hI (sectionLengths_nonneg _ _ _) (h.section_anti hIJ)

theorem Rational.section_cut (h : Rational K m) (I : Ideal R) (a : R) (q : ℕ) :
    sectionLengths K m I q =
      sectionLengths K m (I ⊔ Ideal.span {a}) q + colength K ((I ⊔ m^q).colon {a}) := by
  let := h.section_finite I q
  unfold sectionLengths
  rw [sup_right_comm I (Ideal.span {a})]
  exact colength_cut K _ _

end
end PhaseTwo.Multiplicity
