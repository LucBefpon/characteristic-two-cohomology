import PhaseTwo.ManuscriptEarlySpecialType

/-! # The permutation of diagonal letters induced by a normalizer representative -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n] {i j a b : I n}

variable {g : (group K n).Point K} {w : Lattice n ≃ₗ[ℤ] Lattice n}
  (hw : (flag K n).Implements g w.toLinearMap)
include hw

theorem at_entry {i j : I n} (h : points K n K g i j ≠ 0) : w (letter j) = letter i := by
  by_contra hh
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hh
  obtain ⟨u,he,hc⟩ := hw t
  have hh' : (torus K n).τ t * g = g * (torus K n).τ u := by
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at he
    exact he
  have hm := congrArg (points K n K) hh'
  rw [map_mul,map_mul,torus_matrix,torus_matrix] at hm
  have hv := congrArg (fun z : Mat n K => z i j) hm
  change (Matrix.diagonal (fun k => (value t k).val) * (points K n K g).val) i j =
    ((points K n K g).val * Matrix.diagonal (fun k => (value u k).val)) i j at hv
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (points K n K g i j)] at hv
  have h' : character (w (letter j)) t = character (letter j) u := hc _
  apply ht
  rw [h',character_letter,character_letter]
  exact Units.ext (mul_right_cancel₀ h hv.symm)

theorem normalizer_permutation :
    ∃ σ : Equiv.Perm (I n), (∀ j, w (letter j) = letter (σ j)) ∧
      ∀ i j, i ≠ σ j → points K n K g i j = 0 := by
  have hr (j : I n) : ∃ i : I n, points K n K g i j ≠ 0 := by
    by_contra! hz
    have hh := congrArg (fun z : Mat n K => z j j) (inv_mul_cancel (points K n K g))
    rw [mul_apply] at hh
    change _ = (1 : MatrixN n K) j j at hh
    simp [hz] at hh
  choose σ hσ using hr
  have he (j : I n) := at_entry K hw (hσ j)
  have hi : Function.Injective σ := by
    intro i j h
    exact letter_injective (w.injective (by rw [he,he,h]))
  let P := Equiv.ofBijective σ ((Finite.injective_iff_bijective).mp hi)
  refine ⟨P,he,fun i j h => ?_⟩
  by_contra hn
  exact h (letter_injective ((at_entry K hw hn).symm.trans (he j)))

end
end PhaseTwo.Manuscript.Special
