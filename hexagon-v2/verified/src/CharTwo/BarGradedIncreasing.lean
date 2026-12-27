import CharTwo.BarGradedCore
import CharTwo.Increasing

/-!
# The successive quotients of an increasing integer filtration

The canonical inclusion at each index is induced by the Rees monomial. The
direct sum retains all integer indices and products are products of representatives.
-/

noncomputable section

open scoped DirectSum

namespace CharTwo.Increasing

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (J : Increasing K B)

/-- The previous step as a subspace of the current step. -/
def lowerStep (m : ℤ) := (J.space (m-1)).comap (J.space m).subtype

abbrev stepQuotient (m : ℤ) := J.space m ⧸ J.lowerStep m

def stepClass (m : ℤ) : J.space m →ₗ[K] J.stepQuotient m := (J.lowerStep m).mkQ

theorem stepClass_surjective (m : ℤ) : Function.Surjective (J.stepClass m) :=
  Submodule.Quotient.mk_surjective _

theorem stepClass_zero_iff {m : ℤ} (x : J.space m) :
    J.stepClass m x = 0 ↔ x.val ∈ J.space (m-1) :=
  Submodule.Quotient.mk_eq_zero _

def stepInto (m : ℤ) : J.stepQuotient m →ₗ[K] J.Gr :=
  (J.lowerStep m).liftQ (J.term m) (fun x h => (J.term_zero_iff x).mpr h)

theorem stepInto_class (m : ℤ) (x : J.space m) :
    J.stepInto m (J.stepClass m x) = J.term m x := rfl

theorem stepInto_injective (m : ℤ) : Function.Injective (J.stepInto m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨x,rfl⟩ := J.stepClass_surjective m x
  exact (J.stepClass_zero_iff x).mpr ((J.term_zero_iff x).mp hx)

theorem stepInto_range (m : ℤ) : LinearMap.range (J.stepInto m) = J.grade m := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := J.stepClass_surjective m y
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨J.stepClass m y,rfl⟩

def stepEquiv (m : ℤ) : J.stepQuotient m ≃ₗ[K] J.grade m :=
  (LinearEquiv.ofInjective (J.stepInto m) (J.stepInto_injective m)).trans
    (LinearEquiv.ofEq _ _ (J.stepInto_range m))

theorem stepEquiv_class (m : ℤ) (x : J.space m) :
    (J.stepEquiv m (J.stepClass m x)).val = J.term m x := rfl

theorem stepQuotient_trivial_iff (m : ℤ) :
    Subsingleton (J.stepQuotient m) ↔ J.space m = J.space (m-1) := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (J.mono (by omega))
    exact (J.stepClass_zero_iff ⟨x,hx⟩).mp (Subsingleton.elim _ _)
  · intro h
    suffices ∀ x : J.stepQuotient m, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    obtain ⟨x,rfl⟩ := J.stepClass_surjective m x
    apply (J.stepClass_zero_iff x).mpr
    rw [← h]
    exact x.property

theorem stepClass_bijective {m : ℤ} (h : J.space (m-1) = ⊥) :
    Function.Bijective (J.stepClass m) := by
  refine ⟨?_, J.stepClass_surjective m⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have he := (J.stepClass_zero_iff x).mp hx
  rw [h, Submodule.mem_bot] at he
  exact Subtype.ext he

def stepPieces : ExternalPieces K J.Gr J.stepQuotient where
  inc := J.stepInto
  inj := J.stepInto_injective
  proj m := (J.component m).toAddMonoidHom
  proj_same m x := by
    obtain ⟨x,rfl⟩ := J.stepClass_surjective m x
    exact J.component_term m x
  proj_other {m n} h x := by
    obtain ⟨x,rfl⟩ := J.stepClass_surjective n x
    exact J.component_other h x
  unit_mem := ⟨J.stepClass 0 ⟨1, J.one⟩, J.term_one⟩
  mul_mem {m n} x y := by
    obtain ⟨x,rfl⟩ := J.stepClass_surjective m x
    obtain ⟨y,rfl⟩ := J.stepClass_surjective n y
    exact ⟨J.stepClass _ ⟨x.val*y.val,J.mul x.property y.property⟩, (J.term_mul x y).symm⟩
  span P hz ha ht b := J.induction b hz ha (fun i x => ht i (J.stepClass i x))

instance stepRing : DirectSum.GCommRing J.stepQuotient := J.stepPieces.gradedRing

-- The quotient's AddCommMonoid structure is supplied directly by Submodule.Quotient.
instance stepCommSemiring : DirectSum.GCommSemiring J.stepQuotient :=
  J.stepRing.toGCommSemiring

instance stepAlgebra : DirectSum.GAlgebra K J.stepQuotient := J.stepPieces.gradedAlgebra

abbrev StepSum := ⨁ m : ℤ, J.stepQuotient m

instance stepSumRing : CommRing J.StepSum := DirectSum.commRing J.stepQuotient

/-- Expose the standard direct sum algebra even when the ambient algebra is
itself an inverse scalar twist of a quotient. -/
instance stepSumAlgebra : Algebra K J.StepSum := DirectSum.instAlgebra K J.stepQuotient

def stepSumEquiv : J.StepSum ≃ₐ[K] J.Gr := J.stepPieces.equiv

theorem stepSumEquiv_of (m : ℤ) (x : J.stepQuotient m) :
    J.stepSumEquiv (DirectSum.of J.stepQuotient m x) = J.stepInto m x :=
  J.stepPieces.equiv_of m x

def stepTerm (m : ℤ) : J.space m →ₗ[K] J.StepSum :=
  (DirectSum.lof K ℤ J.stepQuotient m).comp (J.stepClass m)

theorem stepSumEquiv_term (m : ℤ) (x : J.space m) :
    J.stepSumEquiv (J.stepTerm m x) = J.term m x :=
  J.stepSumEquiv_of m _

theorem stepTerm_mul {m n : ℤ} (x : J.space m) (y : J.space n) :
    J.stepTerm m x * J.stepTerm n y =
      J.stepTerm (m+n) ⟨x.val*y.val,J.mul x.property y.property⟩ := by
  apply J.stepSumEquiv.injective
  rw [map_mul, J.stepSumEquiv_term, J.stepSumEquiv_term, J.stepSumEquiv_term, J.term_mul]

theorem stepTerm_one : J.stepTerm 0 ⟨1,J.one⟩ = 1 := by
  apply J.stepSumEquiv.injective
  rw [J.stepSumEquiv_term, J.term_one, map_one]

theorem stepTerm_eq_iff {m : ℤ} (x y : J.space m) :
    J.stepTerm m x = J.stepTerm m y ↔ x.val - y.val ∈ J.space (m-1) := by
  rw [← J.stepSumEquiv.injective.eq_iff, J.stepSumEquiv_term, J.stepSumEquiv_term, J.term_eq_iff]

theorem stepSumEquiv_grade (m : ℤ) (z : J.StepSum) :
    J.stepSumEquiv z ∈ J.grade m ↔
      z ∈ LinearMap.range (DirectSum.lof K ℤ J.stepQuotient m) := by
  rw [← J.stepInto_range]
  exact J.stepPieces.equiv_range m z

theorem stepSumEquiv_component (m : ℤ) (z : J.StepSum) :
    J.component m (J.stepSumEquiv z) =
      J.stepInto m (DirectSum.component K ℤ J.stepQuotient m z) :=
  J.stepPieces.equiv_component m z

end CharTwo.Increasing
