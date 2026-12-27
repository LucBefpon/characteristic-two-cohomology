import CharTwo.DegreeClosure
import CharTwo.DegreeChain
import CharTwo.DegreeFinite

/-!
# Integral closure and the criterion for having only squares

The algebra C is identified with the actual image of orbit restriction.
Its normality comes from the right invariants. Restriction identifies
the base of the integral closure with the squares of regular functions.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Degree
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}

namespace OrbitRow
variable (h : Y.OrbitRow y f F D)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)

/-- The integral closure of the copy of B² in the field of C. -/
def Normalization (h : Y.OrbitRow y f F D) (s : G.Smooth) : Prop :=
  letI := h.domain
  letI := Function.Injective.isDomain (middle f) h.middle_injective
  letI := ((algebraMap C (FractionRing C)).comp (h.lower s)).toAlgebra
  IsIntegralClosure C B (FractionRing C)

variable (red : G.Reductive)
theorem normalization : h.Normalization red.smooth := by
  let := red.domain
  let := red.normal
  let := h.domain
  let := Function.Injective.isDomain (middle f) h.middle_injective
  let := h.bounds.normal red.smooth
  exact Degree.normalized (L := FractionRing C) (h.lower red.smooth) (h.lower_squares red.smooth)

include s in
theorem image_squares_iff :
    (↑(Y.pullOrbit y f).range : Set A) = squareSet (Y.orbitAt y).range ↔
    Function.Surjective (h.lower s) := by
  constructor
  · intro eq a
    have ha : Y.pullOrbit y f a ∈ (↑(Y.pullOrbit y f).range : Set A) := ⟨a,rfl⟩
    rw [eq] at ha
    obtain ⟨_,⟨b,rfl⟩,hb⟩ := ha
    refine ⟨b,h.middle_injective ?_⟩
    rw [h.middle_lower s]
    exact h.locus_embedding ((map_pow _ _ _).trans hb)
  · intro hs
    apply Set.Subset.antisymm _ h.coordinate_squares
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := hs a
    refine ⟨Y.orbitAt y b,⟨b,rfl⟩,?_⟩
    change Y.orbitAt y b ^ 2 = Y.orbitAt y (middle f (h.lower s b))
    rw [h.middle_lower s,map_pow]

variable [Algebra.FiniteType K B] {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D)

include h red hr in
theorem image_squares :
    (↑(Y.pullOrbit y f).range : Set A) = squareSet (Y.orbitAt y).range ↔
      e = 0 ∧ IsIntegrallyClosed B := by
  let := h.domain
  let := red.domain
  let := red.normal
  let := h.bounds.domain
  let := h.bounds.normal red.smooth
  rw [h.image_squares_iff red.smooth,
    Degree.surjective_iff _ (h.lower_injective red.smooth) (h.lower_squares red.smooth),
    h.lower_degree red.smooth hr,Nat.pow_eq_one,or_iff_right (by decide : (2:ℕ) ≠ 1)]

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction

#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.normalization
#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.image_squares
