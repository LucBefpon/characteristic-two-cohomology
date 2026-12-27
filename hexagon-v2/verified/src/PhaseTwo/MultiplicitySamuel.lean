import PhaseTwo.MultiplicityComparison
import Extension.TangentAndRees

/-!
# Hilbert–Samuel functions and multiplicities at rational points

The length of each finite jet at a rational point is its dimension
over the ground field. We use the convention H(q) = length(R/m^q).
Its last nonvanishing forward difference is the multiplicity.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

def Rational (K : Type) [Field K] [Algebra K R] (m : Ideal R) : Prop :=
  ∀ x, ∃ c : K, x - algebraMap K R c ∈ m

def hilbertSamuel (K : Type) [Field K] [Algebra K R] (m : Ideal R) : Sequence :=
  fun q => finrank K (R ⧸ m^q)

def HasMultiplicity (K : Type) [Field K] [Algebra K R] (m : Ideal R) (d e : ℕ) : Prop :=
  0 < e ∧ Reaches (hilbertSamuel K m) d e

def multiplicity (K : Type) [Field K] [Algebra K R] (m : Ideal R) : ℕ := by
  classical
  exact if h : ∃ e d, HasMultiplicity K m d e then h.choose else 0

variable {m : Ideal R} {d e : ℕ}

theorem HasMultiplicity.value (h : HasMultiplicity K m d e) : multiplicity K m = e := by
  classical
  have ht : ∃ a b, HasMultiplicity K m b a := ⟨e,d,h⟩
  rw [multiplicity,dite_eq_left ht]
  obtain ⟨b,hb⟩ := ht.choose_spec
  have hp := h.1
  have hp' := hb.1
  have he := (hb.2.unique h.2 (by omega) (by omega)).2
  exact Int.ofNat_inj.mp he

theorem Rational.finite [Algebra.FiniteType K R] (h : Rational K m) (q : ℕ) :
    Module.Finite K (R ⧸ m^q) := by
  let f := Ideal.Quotient.mkₐ K (m^q)
  refine Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨⟨?_⟩,inferInstance⟩
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (m^q) y
  obtain ⟨c,hc⟩ := h x
  have hz : f (x - algebraMap K R c) ^ (q+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_le_pow_right q.le_succ (Ideal.pow_mem_pow hc (q+1)))
  have hi : IsIntegral K (f (x - algebraMap K R c)) :=
    IsIntegral.of_pow (Nat.zero_lt_succ q) (by rw [hz]; exact isIntegral_zero)
  have hi' := hi.add (isIntegral_algebraMap (R := K) (A := R ⧸ m^q) (x := c))
  rw [map_sub,f.commutes,sub_add_cancel] at hi'
  exact hi'

end
end PhaseTwo.Multiplicity
