import PhaseTwo.ManuscriptEarlySpecialCoroot

/-! # Adjacent coordinate differences are exactly the simple roots -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

def slope (n : ℕ) : Lattice n := fun j => (n : ℤ) - 2 * j.val

theorem pair_slope (i : I n) : Lattice.pair (letter i) (slope n) = (n : ℤ) - 2 * i.val := by
  cases i using Fin.lastCases with
  | cast i => exact pair_cast i _
  | last =>
    let f (j : I n) := (n : ℤ) - 2 * j.val
    have he (j : I n) : f (Fin.revPerm j) = - f j := by
      simp only [f,Fin.revPerm_apply,Fin.val_rev]
      have : j.val < n+1 := j.isLt
      omega
    have hs := Equiv.sum_comp Fin.revPerm f
    simp only [he,Finset.sum_neg_distrib] at hs
    change -(∑ j : I n, f j) = ∑ j : I n, f j at hs
    have h : ∑ j : I n, f j = 0 := by omega
    rw [Fin.sum_univ_castSucc] at h
    rw [pair_last]
    exact neg_eq_of_add_eq_zero_right h

def adjacent (i : Fin n) : Lattice n := letter i.castSucc - letter i.succ

variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]
open CharTwo.AffineGroup.Flag.Data

theorem simple_iff (x : Lattice n) :
    x ∈ simpleRoots (data K n).roots ↔ ∃ i : Fin n, x = adjacent i := by
  rw [mem_simpleRoots]
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨a,b,hab,rfl⟩ := (root_iff K _).mp hx
    change a.val < b.val at hab
    have : b.val < n+1 := b.isLt
    let i : Fin n := ⟨a.val, by omega⟩
    have hi : i.castSucc = a := rfl
    have hj : i.succ = b := by
      by_contra hn
      have h1 : a < i.succ := by simp [i,Fin.lt_def]
      have h2 : i.succ < b := by
        have hh : a.val + 1 ≠ b.val := fun he => hn (Fin.ext he)
        change a.val + 1 < b.val
        omega
      exact hs _ (positive K h1) _ (positive K h2) (by abel)
    exact ⟨i,by rw [adjacent,hi,hj]⟩
  rintro ⟨i,rfl⟩
  refine ⟨positive K (show i.castSucc < i.succ from Fin.castSucc_lt_succ),?_⟩
  intro y hy z hz h
  obtain ⟨a,b,hab,rfl⟩ := (root_iff K _).mp hy
  obtain ⟨c,d,hcd,rfl⟩ := (root_iff K _).mp hz
  change a.val < b.val at hab
  change c.val < d.val at hcd
  have h' := congrArg (fun u => Lattice.pair u (slope n)) h
  simp only [adjacent,add_pair,sub_pair,pair_slope,Fin.val_castSucc,Fin.val_succ] at h'
  omega

end
end PhaseTwo.Manuscript.Special
