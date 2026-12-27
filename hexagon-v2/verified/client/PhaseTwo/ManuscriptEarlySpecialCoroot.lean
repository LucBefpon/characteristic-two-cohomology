import PhaseTwo.ManuscriptEarlySpecialRoots
import PhaseTwo.ManuscriptEarlySpecialPerm
import CharTwo.SymbolIndexCoroot

/-! # The coroot of a coordinate difference -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

def rootDual (i j : I n) : Lattice n := fun k =>
  (if k.castSucc = i then 1 else 0) - (if k.castSucc = j then 1 else 0)

theorem pair_letter (i j k : I n) : Lattice.pair (letter k) (rootDual i j) =
    (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  cases k using Fin.lastCases with
  | cast k => exact pair_cast k _
  | last =>
    rw [pair_last]
    have h : ∑ k : I n, ((if k = i then (1:ℤ) else 0) - (if k = j then 1 else 0)) = 0 := by
      simp [Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc] at h
    exact (neg_eq_of_add_eq_zero_right h)

variable {i j : I n}
theorem pair_difference (h : i ≠ j) : Lattice.pair (letter i - letter j) (rootDual i j) = 2 := by
  rw [sub_pair,pair_letter,pair_letter]
  simp [h,h.symm]

variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

omit [CharP K 2] [IsAlgClosed K] [NeZero n] in
theorem swap_value (h : i ≠ j) (k : I n) (t : TorusPoints K n) :
    value (t * (cocharacter (rootDual i j) (character (letter i - letter j) t))⁻¹) k =
      value t (Equiv.swap i j k) := by
  rw [← character_letter,character_mul,character_inv,character_pair,pair_letter,
    sub_eq_add_neg (letter i),character_add,character_neg,character_letter,
    character_letter,character_letter]
  by_cases hi : k = i
  · subst k
    simp [h]
  by_cases hj : k = j
  · subst k
    simp [h.symm]
  simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem coroot_eq (h : i < j) :
    (data K n).coroot (letter i - letter j) = rootDual i j := by
  apply ((data K n).reflection _ (positive K h)).unique
  refine ⟨pair_difference h.ne,permPt K (Equiv.swap i j),fun t => ?_⟩
  apply (points K n K).injective
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  change points K n K ((permPt K (Equiv.swap i j))⁻¹ * (torus K n).τ t * _) a b =
    points K n K ((torus K n).τ _) a b
  rw [permPt_conj_diag,torus_matrix,Equiv.swap_inv,diagonal_apply,diagonal_apply,
    swap_value K h.ne]
  simp only [(Equiv.swap i j).injective.eq_iff]

end
end PhaseTwo.Manuscript.Special
