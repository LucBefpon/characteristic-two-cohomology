import PhaseTwo.OrbitFieldCompatible
import PhaseTwo.OrbitFace
import PhaseTwo.ABDimensionArbitrary
import CharTwo.VertexScalarDescent

/-!
# Restriction and singularities on forms of geometric orbit closures

Over imperfect fields the strong F-regularity assertion uses arbitrary
modules. There is no finiteness assumption on the Frobenius.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hx : FieldTest.Compatible h X Y)
variable {D : Type} [CommRing D] [Algebra L D] {Z : (G.extendField L).AlgebraAction D}
    {I : Ideal B} {π : C →ₐ[L] D}
open CharTwo.FamilyFields PhaseTwo.Clauses
universe u

structure Regular (K R : Type) [Field K] [CommRing R] [Algebra K R] (n : ℕ) : Prop where
  ring : RingConclusion K R
  split : SplittingDomain R
  tight : TightRegular.{u} R
  dimension : ringKrullDim R = ↑n

theorem Krull [Algebra.FiniteType K B] (h : Scalar.Extends K L j) :
    ringKrullDim B = ringKrullDim C :=
  (ABDimension.scalar_dimension K L B).symm.trans h.equiv.toRingEquiv.ringKrullDim

theorem regular_of_base {n : ℕ} (h : Scalar.Extends K L j)
    (r : Orbit.RegularRing.{0} L C n) : Regular.{u} K B n := by
  have hc : RingConclusion L C := ⟨r.finite,r.domain,r.normal,r.gorenstein⟩
  have hb := hc.descend h.equiv
  let := hb.finite
  have s := SplittingDomain.descend_extends h (SplittingDomain.of_stronglyFRegular r.strong)
  exact ⟨hb,s,tightRegular_of_splittingDomain s,(Krull h).trans r.dimension⟩

namespace Presentation
variable (w : Presentation X Y j I Z π)
variable [CharP K 2]

theorem first (hs : Y.firstInvariants.map π = Z.firstInvariants) :
    X.firstInvariants.map (restriction K I) = w.action.firstInvariants := by
  apply le_antisymm
  · rintro _ ⟨b,hb,rfl⟩
    exact Equivariant.on_first w.equivariant hb
  intro x hx
  have hi := scalar_first w.scalar_quotient _ _ w.point hx
  rw [← hs] at hi
  obtain ⟨c,hc,e⟩ := hi
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  refine ⟨w.scalar.part u c,BarFunctor.part_first w.scalar X Y w.compatible u hc,?_⟩
  change π c = w.base x at e
  change restriction K I (w.scalar.part u c) = x
  rw [← w.scalar.part_natural w.scalar_quotient (restriction K I) π (fun _ => rfl),
    e,w.scalar_quotient.part_apply,hu,one_smul]

theorem lie [CharP L 2] [Algebra.FiniteType K A]
    (hs : Y.lieInvariants.map π = Z.lieInvariants) :
    X.lieInvariants.map (restriction K I) = w.action.lieInvariants := by
  rw [← X.first_eq_lie,← w.action.first_eq_lie]
  rw [← Y.first_eq_lie,← Z.first_eq_lie] at hs
  exact w.first hs

theorem regular [Algebra.FiniteType K A] {n : ℕ}
    (r : Orbit.RegularRing.{0} L Z.firstInvariants n) :
    Regular.{u} K w.action.firstInvariants n ∧ Regular.{u} K w.action.lieInvariants n := by
  rw [← w.action.first_eq_lie]
  have h : Regular.{u} K w.action.firstInvariants n := regular_of_base w.invariant_extends r
  exact ⟨h,h⟩

end Presentation
end
end PhaseTwo.OrbitField
