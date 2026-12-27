import PhaseTwo.ManuscriptEarlySpecialMiddleHighest

/-! # All the extra dominant weights lie one middle weight above the square lattice -/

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

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Spin
open PhaseTwo.Manuscript.Hull
variable {s : ℕ} (h : 2*s = n+1)

open CharTwo.DegreeTable

theorem image_coordinate (b : Lattice n) (i : Fin n) :
    (simply K n).weightEquiv (b - (data K n).w₀ b) i =
    (simply K n).weightEquiv b i + (simply K n).weightEquiv b ((typeA n).opp i) := by
  rw [sub_eq_add_neg,map_add,Pi.add_apply,(simply K n).weightEquiv_apply,
    (simply K n).weightEquiv_apply (- _),(type K n).pair_neg_w₀_simpleCoroot (reductive K n)]
  rfl

include h
theorem paired_coordinate (i : Fin n) :
    (simply K n).weightEquiv (first n s) i = if i.val+1 = s then 1 else 0 := by
  let j : Fin n := ⟨s-1,by omega⟩
  have he : j.val+1 = s := by dsimp [j];omega
  have hf : first n s = (simply K n).omega j :=
    (congrArg (first n) he).symm
  simp only [hf,(simply K n).weightEquiv_omega,unitVec,Fin.ext_iff]
  split_ifs <;> omega

theorem lattice_cases {a : Lattice n} (ha : a ∈ (data K n).Λ) :
    ∃ b : Lattice n, (data K n).Dominant (b - (data K n).w₀ b) ∧
      (a = b - (data K n).w₀ b ∨ a = b - (data K n).w₀ b + first n s) := by
  let e := (simply K n).weightEquiv
  let j : Fin n := ⟨s-1,by omega⟩
  have hj : j.val+1 = s := by dsimp [j];omega
  let c : Fin n → ℤ := fun i => if i < j then e a i else if i = j then e a i / 2 else 0
  let b := e.symm c
  let z := b - (data K n).w₀ b
  have he : e b = c := e.apply_symm_apply _
  have hd : ∀ i, 0 ≤ e a i := ((simply K n).dominant_iff (reductive K n) a).mp ha.2
  have hw : ∀ i, e a ((typeA n).opp i) = e a i :=
    ((simply K n).mem_Γ_iff (reductive K n) a).mp ha.1
  have hz (i : Fin n) : e z i = if i = j then e a i / 2 + e a i / 2 else e a i := by
    change (simply K n).weightEquiv (b - (data K n).w₀ b) i = _
    rw [image_coordinate]
    change e b i + e b ((typeA n).opp i) = _
    rw [he]
    simp only [c,hw,Fin.ext_iff,Fin.lt_def,typeA_opp]
    split_ifs <;> omega
  refine ⟨b,((simply K n).dominant_iff (reductive K n) z).mpr (fun i => ?_),?_⟩
  · change 0 ≤ e z i
    rw [hz]
    specialize hd i
    split <;> omega
  by_cases hi : e a j % 2 = 0
  · left
    apply e.injective
    funext i
    rw [hz]
    split
    · subst i;omega
    rfl
  right
  apply e.injective
  funext i
  rw [map_add,Pi.add_apply,hz]
  change _ = _ + (simply K n).weightEquiv (first n s) i
  rw [paired_coordinate K h]
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl,ite_eq_left hj]
    omega
  rw [ite_eq_right hij,ite_eq_right (show i.val+1 ≠ s from fun h => hij (Fin.ext (by omega))),add_zero]

end
end PhaseTwo.Manuscript.Special
