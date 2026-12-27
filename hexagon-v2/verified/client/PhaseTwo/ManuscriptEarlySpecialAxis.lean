import PhaseTwo.ManuscriptEarlySpecialRank

/-! # The self-dual axes are sums over the opposition pairs -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

def axis (n r : ℕ) : Lattice n :=
  if 2*r = n+1 then first n r else first n r + first n (n+1-r)

theorem first_dominant (r : ℕ) : (data K n).Dominant (first n r) := by
  intro x hx
  obtain ⟨i,j,h,rfl⟩ := (root_iff K _).mp hx
  rw [coroot_eq K h,pair_first]
  change i.val < j.val at h
  split_ifs <;> omega

theorem axis_mem {r : ℕ} (h : 2*r ≤ n+1) : axis n r ∈ (data K n).Λ := by
  rw [Flag.Data.mem_Λ,axis]
  split
  · rename_i he
    rw [longest_first K (by omega : r ≤ n+1),show n+1-r = r by omega,neg_neg]
    exact ⟨rfl,first_dominant K _⟩
  rw [map_add,longest_first K (by omega : r ≤ n+1),longest_first K (Nat.sub_le _ _),
    show n+1-(n+1-r) = r by omega,neg_add_rev,neg_neg,neg_neg]
  refine ⟨rfl,?_⟩
  intro i hi
  rw [add_pair]
  exact add_nonneg (first_dominant K _ _ hi) (first_dominant K _ _ hi)

def axisLabel {r : ℕ} (h : 2*r ≤ n+1) : (data K n).Λ := ⟨axis n r,axis_mem K h⟩

namespace Label
variable {K} {x : Null (group K n)} (a : Label K x)

theorem acted_twice (v : Lattice n) : a.w (a.w v) = v := by
  induction v using letter_induction with
  | h0 => simp
  | hl i => rw [a.hp,a.hp,a.hs.involutive]
  | ha x y hx hy => rw [map_add,map_add,hx,hy]
  | hc k x h => rw [map_smul,map_smul,h]

theorem moved_first {r : ℕ} (h : r ≤ pairs a.σ) :
    a.w (first n r) = - first n (n+1-r) := by
  have hh := a.hs.bound
  rw [← longest_first K (by omega : r ≤ n+1),first,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := (a.hs.left_iff i).mpr ((mem_initial.mp hi).trans_le h)
  rw [a.hp,a.hs.rev hm.ne',longest_letter]

theorem axis_moved {r : ℕ} (h : r ≤ pairs a.σ) : a.w (axis n r) = -axis n r := by
  rw [axis]
  split
  · rename_i he
    rw [a.moved_first h,show n+1-r = r by omega]
  have hv := a.acted_twice (first n r)
  rw [a.moved_first h,map_neg,neg_eq_iff_eq_neg] at hv
  rw [map_add,a.moved_first h,hv,neg_add_rev]

theorem no_pair {v : Lattice n} (h : a.w v = -v)
    {i j : I n} (hi : a.σ i = i) (hj : a.σ j = j) :
    Lattice.pair v (rootDual i j) = 0 := by
  have e := perm_pair a.hp v i j
  rw [hi,hj,h,neg_pair] at e
  omega

theorem axis_iff {r : ℕ} (hr : 2*r ≤ n+1) :
    a.w (axis n r) = -axis n r ↔ r ≤ rk x := by
  rw [a.rank]
  refine ⟨fun he => ?_,a.axis_moved⟩
  by_contra! h
  let i : I n := ⟨pairs a.σ,by omega⟩
  have hi : i.val = pairs a.σ := rfl
  have hj := Fin.val_rev i
  have hl := (a.hs.fixed_iff i).mpr ⟨by omega,by omega⟩
  have hh := (a.hs.fixed_iff i.rev).mpr ⟨by omega,by rw [Fin.rev_rev]⟩
  have hp := a.no_pair he hl hh
  rw [axis] at hp
  split at hp
  · rw [pair_first] at hp
    split_ifs at hp <;> omega
  rw [add_pair,pair_first,pair_first] at hp
  split_ifs at hp <;> omega

end Label

end
end PhaseTwo.Manuscript.Special
