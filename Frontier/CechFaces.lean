import Frontier.CechChartStatement

/-! # The simplex differential and an explicit contraction -/
namespace Frontier.Cech
set_option autoImplicit false
variable {K ι : Type} [CommRing K] [DecidableEq ι]

def cut (a : ι) (f : Finset ι → K) (s : Finset ι) : K :=
  if a ∈ s then 0 else f (insert a s)

theorem insert_value (a : ι) (f : Finset ι → K) {s : Finset ι} (ha : a ∉ s) :
    up f (insert a s) = f s + up (cut a f) s := by
  rw [up, Finset.sum_insert ha, Finset.erase_insert ha, up]
  congr 1
  exact Finset.sum_congr rfl fun b hb => by
    have ne : a ≠ b := by rintro rfl; exact ha hb
    have he : a ∉ s.erase b := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne ne, cut, ite_eq_right he]

theorem cut_at (a : ι) (f : Finset ι → K) {s : Finset ι} (ha : a ∈ s) :
    up (cut a f) s = f s := by
  rw [up, Finset.sum_eq_single a]
  · rw [cut, ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase ha]
  · intro b _ ne
    rw [cut, ite_eq_left (Finset.mem_erase.mpr ⟨ne.symm,ha⟩)]
  · exact fun hh => False.elim (hh ha)

variable [CharP K 2]

theorem contract (a : ι) (f : Finset ι → K) (s : Finset ι) :
    cut a (up f) s + up (cut a f) s = f s := by
  by_cases ha : a ∈ s
  · rw [cut_at a f ha, cut, ite_eq_left ha, zero_add]
  rw [cut, ite_eq_right ha, insert_value a f ha, CharTwo.add_cancel_right]

theorem up_up (f : Finset ι → K) (s : Finset ι) : up (up f) s = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [up]
  | @insert a s ha ih =>
    rw [insert_value a (up f) ha]
    change up f s + (∑ i ∈ s, cut a (up f) (s.erase i)) = 0
    have expand : ∀ i ∈ s, cut a (up f) (s.erase i) =
        f (s.erase i) + up (cut a f) (s.erase i) := by
      intro i _
      have hn : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [cut, ite_eq_right hn, insert_value a f hn]
    rw [Finset.sum_congr rfl expand, Finset.sum_add_distrib]
    change up f s + (up f s + up (up (cut a f)) s) = 0
    rw [ih, add_zero, CharTwo.add_self_eq_zero]

theorem horizontal_square (f : Coeff K ι) :
    horizontal K ι (horizontal K ι f) = 0 := by
  funext e s
  exact up_up (f e) s

end Frontier.Cech
