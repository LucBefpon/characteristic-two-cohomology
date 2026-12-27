import PhaseTwo.ManuscriptEarlySpecialTangent

/-! # The adjoint action on tangent matrices -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

variable (K) (n : ℕ)

theorem conjugate_pull_entry (g : (group K n).Point K) (i j : I n) :
    (conjugate g).pull (entry K n i j) =
      ∑ r : I n, ∑ s : I n,
        (points K n K g⁻¹ i r * points K n K g s j) • entry K n r s := by
  change ((base (Coord K n) g)⁻¹ * (group K n).generic * base (Coord K n) g).eval (entry K n i j) = _
  rw [← base_inv, ← points_entry, map_mul, map_mul]
  have hb (h : (group K n).Point K) (a b : I n) :
      points K n (Coord K n) (base (Coord K n) h) a b = algebraMap K (Coord K n) (points K n K h a b) := rfl
  have hg : points K n (Coord K n) (group K n).generic = generic K n :=
    Matrix.SpecialLinearGroup.ext _ _ fun _ _ => rfl
  rw [hg]
  change (((points K n (Coord K n) (base (Coord K n) g⁻¹)).val * (generic K n).val) *
    (points K n (Coord K n) (base (Coord K n) g)).val) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hb, hb, generic_entry, Algebra.smul_def (R := K) (A := Coord K n), map_mul]
  ring

theorem lie_conj (g : (group K n).Point K) (x : (group K n).lie) :
    (tangent K n ((conjugate g).tangent x)) =
      (points K n K g⁻¹).val * (tangent K n x) * (points K n K g).val := by
  ext i j
  change x.val.lin ((conjugate g).pull (entry K n i j)) = _
  rw [conjugate_pull_entry, map_sum]
  change ∑ r : I n, x.val.lin (∑ s : I n, _) =
    ∑ s : I n, (∑ r : I n, points K n K g⁻¹ i r * (tangent K n x) r s) * points K n K g s j
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [tangent_apply]
  ring

theorem lie_conj_inv (g : (group K n).Point K) (x : (group K n).lie) :
    (tangent K n ((conjugate g⁻¹).tangent x)) =
      (points K n K g).val * (tangent K n x) * (points K n K g⁻¹).val := by
  rw [lie_conj, inv_inv]

end
end PhaseTwo.Manuscript.Special
