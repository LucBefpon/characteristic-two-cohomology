import PhaseTwo.ManuscriptEarlySpecialCoordinates

/-! # Infinitesimal lifting for determinant-one matrices -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

variable [Algebra K R] [Algebra K S]

theorem lift_matrix (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y, p x = 0 → p y = 0 → x * y = 0) (x : Mat n S) :
    ∃ y : Mat n R, Matrix.SpecialLinearGroup.map p.toRingHom y = x := by
  choose M hM using fun i j : I n => hp (x i j)
  let A : Matrix (I n) (I n) R := Matrix.of M
  have hAp : p.toRingHom.mapMatrix A = x.val := by
    ext i j
    exact hM i j
  let z : R := A.det - 1
  have hz' : p z = 0 := by
    change p (A.det - 1) = 0
    rw [map_sub, map_one, sub_eq_zero]
    exact (RingHom.map_det p.toRingHom A).trans (by rw [hAp, determinant])
  let A' : Matrix (I n) (I n) R := A.updateRow 0 ((1 - z) • A 0)
  have hdet : A'.det = 1 := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hA : A.det = 1 + z := by simp [z]
    rw [hA]
    calc
      (1 - z) * (1 + z) = 1 - z * z := by ring
      _ = 1 := by rw [hz z z hz' hz', sub_zero]
  refine ⟨.mk A' hdet, Matrix.SpecialLinearGroup.ext _ _ ?_⟩
  intro i j
  change p (A' i j) = x i j
  by_cases hi : i = 0
  · subst hi
    change p ((1 - z) * M 0 j) = x 0 j
    rw [map_mul, map_sub, map_one, hz', sub_zero, one_mul, hM]
  · change p (A.updateRow 0 ((1 - z) • A 0) i j) = x i j
    rw [Matrix.updateRow_ne hi]
    exact hM i j

theorem smooth (K : Type) [Field K] (n : ℕ) : (matrices K n).Smooth :=
  fun p hp hz x => lift_matrix p hp hz x

end
end PhaseTwo.Manuscript.Special
