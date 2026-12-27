import PhaseTwo.HeightGradedQuotient

/-! # Homogeneous pieces over the two fields -/

namespace PhaseTwo.HeightGraded
noncomputable section
open CharTwo HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {U : Increasing K R} {V : Increasing L S} {e : R →+* S}

namespace Base
variable (b : Base U V e)

theorem grade (m : ℤ) :
    extendSpace b.extends_theta (U.grade m) = V.grade m := by
  apply le_antisymm
  · apply (extend_le _ _ _).mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(b.theta_term m x).symm⟩
  rintro _ ⟨y,rfl⟩
  exact (mem_extendSpace _ _ _).mpr fun u => ⟨_,(b.part_term u m y).symm⟩

theorem grade_iff (m : ℤ) (x : U.Gr) : b.theta x ∈ V.grade m ↔ x ∈ U.grade m := by
  rw [← b.grade m]
  exact mem_ground_extend _ _ _

def gradeEquiv (m : ℤ) : L ⊗[K] ↥(U.grade m) ≃ₗ[L] V.grade m :=
  restrictSpace b.extends_theta _ _ (b.grade m)

theorem gradeEquiv_tmul (m : ℤ) (c : L) (x : U.grade m) :
    (b.gradeEquiv m (c ⊗ₜ[K] x)).val = c • b.theta x.val :=
  restrictSpace_tmul b.extends_theta _ _ (b.grade m) c x

theorem rees_grade (m : ℤ) :
    extendSpace b.rees_extends (LinearMap.range (U.toIndexedAlgebra.incl m)) =
      LinearMap.range (V.toIndexedAlgebra.incl m) := by
  apply le_antisymm
  · apply (extend_le _ _ _).mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(b.reesMap_incl m x).symm⟩
  rintro _ ⟨y,rfl⟩
  apply b.image_mem m
  intro x
  rw [← b.reesMap_incl]
  exact (mem_ground_extend _ _ _).mpr ⟨_,rfl⟩

theorem rees_grade_iff (m : ℤ) (x : U.rees) :
    b.reesMap x ∈ LinearMap.range (V.toIndexedAlgebra.incl m) ↔
      x ∈ LinearMap.range (U.toIndexedAlgebra.incl m) := by
  rw [← b.rees_grade m]
  exact mem_ground_extend _ _ _

def reesGradeEquiv (m : ℤ) :
    L ⊗[K] ↥(LinearMap.range (U.toIndexedAlgebra.incl m)) ≃ₗ[L]
      LinearMap.range (V.toIndexedAlgebra.incl m) :=
  restrictSpace b.rees_extends _ _ (b.rees_grade m)

theorem reesGradeEquiv_tmul (m : ℤ) (c : L)
    (x : LinearMap.range (U.toIndexedAlgebra.incl m)) :
    (b.reesGradeEquiv m (c ⊗ₜ[K] x)).val = c • b.reesMap x.val :=
  restrictSpace_tmul b.rees_extends _ _ (b.rees_grade m) c x

end Base
end
end PhaseTwo.HeightGraded
