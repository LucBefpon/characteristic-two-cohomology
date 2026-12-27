import PhaseTwo.ManuscriptEarlySpecialSimple

/-! # Initial coordinate sums and the type A Cartan matrix -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.DegreeTable

def initial (n r : ℕ) : Finset (I n) := Finset.univ.filter fun k => k.val < r

def first (n r : ℕ) : Lattice n := ∑ k ∈ initial n r, letter k

theorem mem_initial {r : ℕ} {i : I n} : i ∈ initial n r ↔ i.val < r := by simp [initial]

theorem first_succ (i : I n) : first n (i.val + 1) = first n i.val + letter i := by
  have he : initial n (i.val + 1) = insert i (initial n i.val) := by
    ext k
    rw [Finset.mem_insert,mem_initial,mem_initial,Fin.ext_iff]
    omega
  rw [first,he,Finset.sum_insert (by simp only [mem_initial,lt_self_iff_false,not_false_eq_true]),add_comm]
  rfl

theorem first_zero : first n 0 = 0 := by simp [first,initial]

theorem first_full : first n (n+1) = 0 := by
  have he : initial n (n+1) = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => mem_initial.mpr i.isLt)
  rw [first,he,Fin.sum_univ_castSucc]
  funext j
  simp [letter,Torus.chartIndex,Pi.single_apply,Finset.sum_apply]

theorem pair_first (i j : I n) (r : ℕ) :
    Lattice.pair (first n r) (rootDual i j) =
      (if i.val < r then 1 else 0) - (if j.val < r then 1 else 0) := by
  simp only [first,sum_pair,pair_letter,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    mem_initial]

def fundamental (i : Fin n) : Lattice n := first n (i.val+1)

theorem fundamental_span : Submodule.span ℤ (Set.range (fundamental (n := n))) = ⊤ := by
  let V := Submodule.span ℤ (Set.range (fundamental (n := n)))
  have hm (i : Fin n) : first n (i.val+1) ∈ V := Submodule.subset_span ⟨i,rfl⟩
  have he (i : Fin n) : Torus.chartIndex i ∈ V := by
    have h : first n i.val ∈ V := by
      by_cases hi : i.val = 0
      · rw [hi,first_zero]; exact V.zero_mem
      let j : Fin n := ⟨i.val-1,by omega⟩
      rw [show i.val = j.val+1 by dsimp [j];omega]
      exact hm j
    have h' := hm i
    have hf : first n (i.val+1) = first n i.val + letter i.castSucc := first_succ i.castSucc
    rw [hf] at h'
    have hc := V.sub_mem h' h
    rw [add_sub_cancel_left,letter,Fin.lastCases_castSucc] at hc
    exact hc
  apply top_unique
  intro x _
  rw [← Torus.chartIndex_sum x]
  exact V.sum_mem (fun i _ => V.smul_mem (x i) (he i))

theorem pair_adjacent (i j : Fin n) : Lattice.pair (adjacent i)
    (rootDual j.castSucc j.succ) = cartanA n i j := by
  simp only [adjacent,sub_pair,pair_letter,cartanA,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> omega

end
end PhaseTwo.Manuscript.Special
