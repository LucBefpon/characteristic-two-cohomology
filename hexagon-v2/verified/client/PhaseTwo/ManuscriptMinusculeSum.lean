import PhaseTwo.ManuscriptMinusculeLength
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Expansion indexed by subsets of the positive roots
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

open Polynomial Finset
variable (u : ↥d.roots → K) {s t : Finset ↥d.roots} {i : ↥d.roots} {n : ℕ}

omit [Algebra.FiniteType K A]
section
omit [CharP K 2] [IsAlgClosed K]
def selections (d : F.Data) (s : Finset ↥d.roots) (b : F.P) (n : ℕ) :=
  s.powerset.filter fun t => t.card = n ∧ (∑ j ∈ t, j.val) = b

def terms (u : ↥d.roots → K) (s : Finset ↥d.roots) (μ ν : F.P) (n : ℕ) :=
  ∑ t ∈ selections d s (μ-ν) n, ∏ j ∈ t, u j

theorem eq_shift (a b μ ν : F.P) : a+b = μ-ν ↔ b = μ-a-ν := by
  rw [← eq_sub_iff_add_eq',show μ-ν-a = μ-a-ν by abel]

theorem terms_insert (hi : i ∉ s) (μ ν : F.P) (n : ℕ) :
    terms u (insert i s) μ ν (n+1) =
      terms u s μ ν (n+1) + u i * terms u s (μ-i.val) ν n := by
  unfold terms selections
  rw [sum_filter,sum_filter,sum_filter,sum_powerset_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have hn : i ∉ t := notMem_mono (mem_powerset.mp ht) hi
  rw [card_insert_of_notMem hn,sum_insert hn,prod_insert hn,mul_ite,mul_zero]
  simp only [eq_shift,Nat.add_right_cancel_iff]

theorem terms_insert_zero (hi : i ∉ s) (μ ν : F.P) :
    terms u (insert i s) μ ν 0 = terms u s μ ν 0 := by
  unfold terms selections
  rw [sum_filter,sum_filter,sum_powerset_insert hi]
  refine add_eq_left.mpr (sum_eq_zero fun t ht => ?_)
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hi),
    ite_eq_right (fun h => Nat.succ_ne_zero _ h.1)]

theorem terms_empty (μ ν : F.P) (n : ℕ) :
    terms u ∅ μ ν n = (series u ν [] μ).coeff n := by
  unfold terms selections
  rw [sum_filter,powerset_empty,sum_singleton,card_empty,sum_empty,prod_empty,series]
  have he : (0:F.P) = μ-ν ↔ μ = ν := eq_comm.trans sub_eq_zero
  by_cases h : μ = ν
  · simp only [h,sub_self,ite_true,coeff_one,and_true,eq_comm (a := n)]
  simp only [he,h,ite_false,and_false,Polynomial.coeff_zero]

theorem total_toList (t : Finset ↥d.roots) : total t.toList = ∑ j ∈ t, j.val := by
  rw [total,← List.sum_toFinset _ t.nodup_toList,toList_toFinset]

end

theorem terms_drop (hp : Pinned p) (hm : IsMinuscule d lam)
    (hμ : μ ∈ weylOrbit d lam) (hν : ν ∈ weylOrbit d lam)
    (h : Minimum d μ ν (n+1)) (he : pair μ (d.coroot i.val) ≠ 1) :
    terms u s (μ-i.val) ν n = 0 := by
  apply sum_eq_zero
  intro t ht
  have h₀ := (mem_filter.mp ht).2
  have h₁ : Minimum d μ ν (t.toList.length + 1) := by rw [length_toList,h₀.1]; exact h
  exact (he (h₁.head hp hm hμ hν (i := i) (by rw [total_cons,total_toList,eq_shift,h₀.2]))).elim

end
end PhaseTwo.ManuscriptMinuscule
