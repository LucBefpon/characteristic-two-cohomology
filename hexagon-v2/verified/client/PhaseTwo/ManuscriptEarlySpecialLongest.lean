import PhaseTwo.ManuscriptEarlySpecialType

/-! # Opposition on initial sums and on individual letters -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.DegreeTable

variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

theorem longest_first {r : ℕ} (h : r ≤ n+1) :
    (data K n).w₀ (first n r) = - first n (n+1-r) := by
  by_cases hr : r = 0
  · rw [hr,first_zero,Nat.sub_zero,first_full,neg_zero,map_zero]
  by_cases hn : r = n+1
  · rw [hn,first_full,Nat.sub_self,first_zero,neg_zero,map_zero]
  let i : Fin n := ⟨r-1,by omega⟩
  have he := (simply K n).w₀_omega (reductive K n) i
  change (data K n).w₀ (first n (i.val+1)) = -first n (((typeA n).opp i).val+1) at he
  rw [typeA_opp,show i.val+1 = r by dsimp [i];omega,
    show n-1-i.val+1 = n+1-r by dsimp [i];omega] at he
  exact he

theorem longest_letter (i : I n) :
    (data K n).w₀ (letter i) = letter i.rev := by
  have hv : i.val < n+1 := i.isLt
  have ha := first_succ i
  have hb := first_succ i.rev
  have hh : i.rev.val = n+1-(i.val+1) := Fin.val_rev i
  rw [show i.rev.val+1 = n+1-i.val by omega,hh] at hb
  rw [eq_sub_of_add_eq' ha.symm,map_sub,longest_first K hv,longest_first K hv.le,hb]
  abel

end
end PhaseTwo.Manuscript.Special
