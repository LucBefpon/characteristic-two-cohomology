import CharTwo.BarGradedCore
import CharTwo.IndexedAlgebra

/-!
# External direct sum of a family of coefficient spaces

This applies in particular to the sum of induced modules under multiplication
of regular functions. It retains the weight label even when the underlying
spaces have nonzero intersection.
-/

noncomputable section

open scoped DirectSum

namespace CharTwo.IndexedAlgebra

variable {K B ι : Type} [Field K] [CommRing B] [Algebra K B] [AddCommMonoid ι]
    (E : IndexedAlgebra K B ι)

abbrev coefficient (i : ι) := ↥(E.space i)

def indexedPieces : ExternalPieces K E.sums E.coefficient where
  inc := E.incl
  inj i := Function.LeftInverse.injective (f := E.incl i) (g := E.component i)
    (E.component_incl i)
  proj i := ((E.incl i).comp (E.component i)).toAddMonoidHom
  proj_same i x := congrArg (E.incl i) (E.component_incl i x)
  proj_other {i _j} h x := (congrArg (E.incl i) (E.component_other h x)).trans (map_zero _)
  unit_mem := ⟨_, E.incl_unit⟩
  mul_mem x y := ⟨_,(E.incl_mul x y).symm⟩
  span _P hz ha ht b := E.induction b hz ha ht

instance coefficientRing : DirectSum.GCommRing E.coefficient :=
  E.indexedPieces.gradedRing

instance coefficientCommSemiring : DirectSum.GCommSemiring E.coefficient :=
  E.coefficientRing.toGCommSemiring

instance coefficientAlgebra : DirectSum.GAlgebra K E.coefficient :=
  E.indexedPieces.gradedAlgebra

abbrev SectionSum := ⨁ i, E.coefficient i

variable [DecidableEq ι]

instance sectionSumRing : CommRing E.SectionSum := DirectSum.commRing E.coefficient

def sectionSumEquiv : E.SectionSum ≃ₐ[K] E.sums := E.indexedPieces.equiv

theorem sectionSumEquiv_of (i : ι) (x : E.coefficient i) :
    E.sectionSumEquiv (DirectSum.of E.coefficient i x) = E.incl i x :=
  E.indexedPieces.equiv_of i x

theorem sectionSumEquiv_component (i : ι) (x : E.SectionSum) :
    E.component i (E.sectionSumEquiv x) = DirectSum.component K ι E.coefficient i x :=
  E.indexedPieces.inj i (E.indexedPieces.equiv_component i x)

theorem sectionSumEquiv_coeff (i : ι) (x : E.SectionSum) :
    (E.sectionSumEquiv x).val.coeff i = (x i).val :=
  congrArg Subtype.val (E.sectionSumEquiv_component i x)

theorem sectionSumEquiv_grade (i : ι) (x : E.SectionSum) :
    E.sectionSumEquiv x ∈ LinearMap.range (E.incl i) ↔
      x ∈ LinearMap.range (DirectSum.lof K ι E.coefficient i) :=
  E.indexedPieces.equiv_range i x

theorem section_mul {i j : ι} (x : E.coefficient i) (y : E.coefficient j) :
    DirectSum.of E.coefficient i x * DirectSum.of E.coefficient j y =
      DirectSum.of E.coefficient (i+j) ⟨x.val*y.val,E.mul x.property y.property⟩ := by
  apply E.sectionSumEquiv.injective
  rw [map_mul, E.sectionSumEquiv_of, E.sectionSumEquiv_of, E.sectionSumEquiv_of, E.incl_mul]

theorem section_one : DirectSum.of E.coefficient 0 ⟨1,E.one⟩ = 1 := by
  apply E.sectionSumEquiv.injective
  rw [E.sectionSumEquiv_of, E.incl_unit, map_one]

end CharTwo.IndexedAlgebra
