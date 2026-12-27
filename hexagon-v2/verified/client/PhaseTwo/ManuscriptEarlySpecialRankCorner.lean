import PhaseTwo.ManuscriptEarlySpecialSurvival
import PhaseTwo.ManuscriptEarlySpecialTranslateIso

/-! # Rank strata and the value of the lower left minor -/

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

abbrev Prefix (n r : ℕ) := ↥(initial n r)

abbrev front (n r : ℕ) : Prefix n r → I n := Subtype.val

abbrev back (n r : ℕ) (i : Prefix n r) : I n := i.val.rev

/-- Reversing the rows has sign one in the characteristic of the paper. -/
def lowerLeft (r : ℕ) (Y : MatrixN n R) : R :=
  (Y.submatrix (back n r) (front n r)).det

omit [NeZero n] in
theorem corner_one_add {r : ℕ} (hr : 2*r ≤ n+1) (Y : MatrixN n R) :
    lowerLeft r (1+Y) = lowerLeft r Y := by
  unfold lowerLeft
  congr 1
  ext i j
  have hi := rev_out hr (mem_initial.mp i.property)
  have hj := mem_initial.mp j.property
  have he : back n r i ≠ front n r j :=
    fun e => (lt_irrefl _) ((congrArg Fin.val e).symm ▸ hj.trans_le hi : j.val.val < j.val.val)
  rw [Matrix.submatrix_apply,Matrix.add_apply,Matrix.one_apply_ne he,zero_add]
  rfl

omit [CharP K 2] [IsAlgClosed K] [NeZero n] in
theorem corner_stair {r s : ℕ} (hr : r ≤ s) :
    lowerLeft r (stair K n s) = 1 := by
  unfold lowerLeft
  rw [← Matrix.det_one (R := K) (n := Prefix n r)]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply,stair_entry,Matrix.one_apply]
  have hj : (front n r j).val < s := (mem_initial.mp j.property).trans_le hr
  have he : back n r i = (front n r j).rev ↔ i = j := by
    rw [back,front,Fin.rev_inj,Subtype.val_inj]
  simp only [hj,true_and,he]

omit [CharP K 2] [IsAlgClosed K] [NeZero n] in
theorem corner_vanish {r : ℕ} (hr : r ≤ n+1) (Y : MatrixN n K) (h : Y.rank < r) :
    lowerLeft r Y = 0 := by
  by_contra hn
  have hi := Matrix.rank_submatrix_le Y (back n r) (front n r)
  rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_coe,initial_card hr] at hi
  exact h.not_ge hi

open PhaseTwo.Slice
theorem rank_stratum (x y : Null (group K n)) :
    y.val ∈ PhaseTwo.Span.closure x ↔ rk y ≤ rk x := by
  obtain ⟨a⟩ := label K x
  obtain ⟨b⟩ := label K y
  exact (on_lie_ideal (reductive K n) x y).trans (a.closure b)

theorem corner_pair (x : Null (group K n)) {r : ℕ} (hr : 2*r ≤ n+1) :
    lowerLeft r (points K n K (expPoint (reductive K n) x).val).val =
      lowerLeft r (tangent K n x.val) := by
  rw [matrix_exp,corner_one_add hr]

end
end PhaseTwo.Manuscript.Special
