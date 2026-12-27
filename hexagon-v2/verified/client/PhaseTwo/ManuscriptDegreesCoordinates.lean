import PhaseTwo.ManuscriptDegreesClassical

/-! # Classical cascade roots and their contributions to the coroot sum -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.DegreeTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

theorem pairD {n : ℕ} (hn : 3 ≤ n) {j : ℕ} (hj : j < n/2) (k : Fin n) :
    vecD n (rootPlusD n (2*j) (2*j+1)) k + vecD n (rootMinusD n (2*j) (2*j+1)) k =
      if k.val = 2*j then 2 else 0 := by
  rw [vecD_rootPlusD hn (by omega) (by omega),vecD_rootMinusD n (by omega) (by omega)]
  split_ifs <;> omega

theorem shortB {n a : ℕ} (ha : a < n) (k : Fin n) :
    covecB n (corootB n (rootOneB n a)) k = if k.val = a then 2 else 0 := by
  have hs : covecB n (corootB n (rootOneB n a)) k = 2*vecB n (rootOneB n a) k := by
    rw [covecB,vecB,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [corootB_rootOneB n ha]
    unfold corootEmbedB rootOneB embedB
    split_ifs <;> omega
  rw [hs,vecB_rootOneB n ha]
  split <;> decide

theorem pairB {n j : ℕ} (hj : j < n/2) (k : Fin n) :
    covecB n (corootB n (rootPlusB n (2*j) (2*j+1))) k +
      covecB n (corootB n (rootMinusB n (2*j) (2*j+1))) k =
        if k.val = 2*j then 2 else 0 := by
  rw [←shortB (by omega : 2*j < n) k,covecB,covecB,covecB,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←add_mul,corootB_rootPlusB n (by omega) (by omega),corootB_rootMinusB n (by omega) (by omega),
    corootB_rootOneB n (by omega)]
  apply congrArg (· * corootEmbedB n i k)
  unfold rootMinusB
  split_ifs <;> omega

theorem lineA {n j : ℕ} (hj : j < (n+1)/2) (k : Fin (n+1)) :
    vecA n (rootA n j (n-1-j)) k =
      (if k.val = j then 1 else 0) - (if k.val = n-j then 1 else 0) := by
  rw [vecA_rootA n (by omega) (by omega),show n-1-j+1=n-j from by omega]

end
end PhaseTwo.ManuscriptDegrees
