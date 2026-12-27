import PhaseTwo.ManuscriptEarlySpecialDiagonal

/-! # A regular cocharacter ordering the coordinate weights -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

def chamber (n : ℕ) : Lattice n := fun j => (n : ℤ) - j.val

theorem pair_cast (i : Fin n) (y : Lattice n) : pair (letter i.castSucc) y = y i := by
  simp [Lattice.pair,letter,Torus.chartIndex,Pi.single_apply]

theorem pair_last (y : Lattice n) : pair (letter (Fin.last n)) y = -∑ i, y i := by
  simp [Lattice.pair,letter]

theorem ordered : StrictAnti (fun i : I n => pair (letter i) (chamber n)) := by
  intro i j hij
  change pair (letter j) _ < pair (letter i) _
  cases i using Fin.lastCases with
  | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
  | cast i =>
    rw [pair_cast]
    have hi : 0 < chamber n i := by dsimp [chamber];omega
    cases j using Fin.lastCases with
    | last =>
      rw [pair_last]
      exact lt_of_le_of_lt (neg_nonpos.mpr (Finset.sum_nonneg fun k _ =>
        by dsimp [chamber];omega)) hi
    | cast j =>
      rw [pair_cast]
      have hh : i.val < j.val := hij
      dsimp [chamber]
      omega

theorem letter_injective : Function.Injective (letter (n := n)) := by
  intro i j h
  exact ordered.injective (congrArg (fun b => pair b (chamber n)) h)

theorem regular_difference {i j : I n} (h : i < j) :
    0 < pair (letter i - letter j) (chamber n) := by
  rw [sub_eq_add_neg,add_pair,neg_pair,← sub_eq_add_neg,sub_pos]
  exact ordered h

end
end PhaseTwo.Manuscript.Special
