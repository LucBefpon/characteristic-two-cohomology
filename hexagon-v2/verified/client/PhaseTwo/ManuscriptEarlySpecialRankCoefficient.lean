import PhaseTwo.ManuscriptEarlySpecialBlockCell

/-! # Extremal coefficients with the permutation-matrix normalization -/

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

/-- The lower-left minor as an actual regular function on the group. -/
def coefficient (n r : ℕ) : Coord K n := lowerLeft r (generic K n).val

omit [NeZero n] in
theorem corner_map (r : ℕ) (M : MatrixN n R) (f : R →+* S) :
    f (lowerLeft r M) = lowerLeft r (f.mapMatrix M) :=
  f.map_det _

omit [NeZero n] [IsAlgClosed K] [CharP K 2] in
theorem coefficient_apply (g : (group K n).Point K) (r : ℕ) :
    g.eval (coefficient K n r) = lowerLeft r (points K n K g).val :=
  corner_map r _ g.eval.toRingHom

def reversePt (n : ℕ) : (group K n).Point K := permPt K Fin.revPerm

omit [NeZero n] [IsAlgClosed K] in
theorem reverse_inv : (reversePt K n)⁻¹ = reversePt K n := by
  rw [reversePt,permPt,← map_inv,permMat_inv]
  rfl

omit [NeZero n] [IsAlgClosed K] in
theorem reverse_left (g : (group K n).Point K) (i j : I n) :
    points K n K (reversePt K n * g) i j = points K n K g i.rev j := by
  rw [map_mul,reversePt,permPt,MulEquiv.apply_symm_apply]
  change ∑ k, permMat K Fin.revPerm i k * points K n K g k j = _
  rw [Finset.sum_eq_single i.rev]
  · rw [permMat_apply,ite_eq_left (show i.rev = Fin.revPerm i from rfl),one_mul]
  · intro k _ hk
    rw [permMat_apply,ite_eq_right (show k ≠ Fin.revPerm i from hk),zero_mul]
  · simp

omit [NeZero n] [IsAlgClosed K] in
theorem reverse_right (g : (group K n).Point K) (i j : I n) :
    points K n K (g * reversePt K n) i j = points K n K g i j.rev := by
  rw [map_mul,reversePt,permPt,MulEquiv.apply_symm_apply]
  change ∑ k, points K n K g i k * permMat K Fin.revPerm k j = _
  rw [Finset.sum_eq_single j.rev]
  · rw [permMat_apply,ite_eq_left (show j = Fin.revPerm j.rev from (Fin.rev_rev _).symm),mul_one]
  · intro k _ hk
    rw [permMat_apply,ite_eq_right (show j ≠ Fin.revPerm k from fun h => hk
      (Fin.rev_eq_iff.mp h.symm)),mul_zero]
  · simp

omit [NeZero n] [IsAlgClosed K] in
theorem front_apply (g : (group K n).Point K) (r : ℕ) :
    (reversePt K n * g).eval (coefficient K n r) =
      ((points K n K g).val.submatrix (front n r) (front n r)).det := by
  rw [coefficient_apply,lowerLeft]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply,reverse_left,back,Fin.rev_rev]
  rfl

omit [NeZero n] [IsAlgClosed K] in
theorem back_apply (g : (group K n).Point K) (r : ℕ) :
    (g * reversePt K n).eval (coefficient K n r) =
      ((points K n K g).val.submatrix (back n r) (back n r)).det := by
  rw [coefficient_apply,lowerLeft]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply,reverse_right]
  rfl

end
end PhaseTwo.Manuscript.Special
