import SpinCliffordLinear

/-!
# The dual-number point of the scalar kernel and its specializations
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.Symbol.Jets
open DualTest (epsilon epsilon_square origin_cut slope slope_cut slope_mul)
open Polynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

abbrev DualRing (K : Type) [Field K] := Trunc K 2
abbrev residue (K : Type) [Field K] := DualTest.origin K K

theorem dual_expand (p : DualRing K) :
    p = algebraMap K (DualRing K) (residue K p) + epsilon K * algebraMap K (DualRing K) (slope K K p) := by
  let q := C (residue K p) + X * C (slope K K p)
  have h : p = cut K 2 q := by
    apply Chart.first_ext
    · change residue K _ = residue K _
      rw [residue,DualTest.origin_cut]
      simp [q,residue]
    change slope K K _ = slope K K _
    rw [slope_cut,show q = C _ + X * C _ from rfl,coeff_add,coeff_C,
      ite_eq_right one_ne_zero,zero_add,coeff_X_mul _ 0,coeff_C_zero]
  exact h.trans (by rw [show q = C _ + X * C _ from rfl,map_add,map_mul]; rfl)

def specialize (K : Type) [Field K] [Algebra K R] (r : R) (hr : r^2 = 0) :
    DualRing K →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (aeval r) (by
    intro p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul,map_pow,aeval_X,hr,zero_mul])

theorem specialize_epsilon (r : R) (hr : r^2 = 0) : specialize K r hr (epsilon K) = r :=
  aeval_X r

theorem epsilon_origin (K : Type) [Field K] : residue K (epsilon K) = 0 := by
  change DualTest.origin K K (cut K 2 X) = _
  rw [DualTest.origin_cut,coeff_X_zero]

theorem epsilon_slope (K : Type) [Field K] : slope K K (epsilon K) = 1 := by
  change slope K K (cut K 2 X) = _
  rw [slope_cut,coeff_X_one]

theorem dual_char (K : Type) [Field K] [CharP K 2] : CharP (DualRing K) 2 :=
  let := (residue K).toRingHom.domain_nontrivial
  charP_of_injective_algebraMap (algebraMap K (DualRing K)).injective 2

def unitJet (K : Type) [Field K] : DualRing K := 1 + epsilon K

theorem unitJet_origin (K : Type) [Field K] : residue K (unitJet K) = 1 := by
  rw [unitJet,map_add,map_one,epsilon_origin,add_zero]

theorem unitJet_sq (K : Type) [Field K] [CharP K 2] : (unitJet K)^2 = 1 := by
  let := dual_char K
  rw [unitJet,CharTwo.add_sq,one_pow,sq (epsilon K),epsilon_square,add_zero]

theorem slope_square [CharP K 2] (p : DualRing K) : slope K K (p^2) = 0 := by
  rw [sq p,DualTest.slope_mul,twice K]

theorem nonsquare (K : Type) [Field K] [CharP K 2] (r : DualRing K) : r^2 ≠ unitJet K := by
  intro h
  have he := congrArg (slope K K) h
  rw [slope_square,unitJet,map_add,show slope K K 1 = 0 from Chart.vel_one,epsilon_slope,zero_add] at he
  exact zero_ne_one he

theorem dual_idem [CharP K 2] {a : DualRing K} (h : a^2 = a) (ho : residue K a = 0) : a = 0 := by
  apply Chart.first_ext
  · change residue K _ = residue K _
    rw [ho,map_zero]
  change slope K K _ = slope K K _
  rw [← h,slope_square,map_zero]

theorem deviation (K : Type) [Field K] [Algebra K R] [CharP K 2] {r : R} (hr : r^2 = 1) : (r-1)^2 = 0 := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  rw [sub_eq_add_neg,CharTwo.add_sq,neg_sq,one_pow,hr,twice R]

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
