import CharTwo.BarGradedAction
import CharTwo.BarGradedIncreasing
import CharTwo.BarHeightAction

/-!
# Rational action and induced filtration on a sum of increasing quotients
-/

noncomputable section

open scoped DirectSum
open CharTwo.AffineGroup

namespace CharTwo.Increasing

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} (J : Increasing K B)

def stepSummand (m : ℤ) : Submodule K J.StepSum :=
  LinearMap.range (DirectSum.lof K ℤ J.stepQuotient m)

theorem stepTerm_mem (m : ℤ) (x : J.space m) : J.stepTerm m x ∈ J.stepSummand m :=
  ⟨_,rfl⟩

theorem stepTerm_zero_iff (m : ℤ) (x : J.space m) :
    J.stepTerm m x = 0 ↔ x.val ∈ J.space (m-1) := by
  rw [← J.stepSumEquiv.injective.eq_iff, J.stepSumEquiv_term, map_zero, J.term_zero_iff]

@[elab_as_elim] theorem stepSum_induction {P : J.StepSum → Prop} (z : J.StepSum)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hom : ∀ m x, P (J.stepTerm m x)) : P z := by
  induction z using DirectSum.induction_on with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | of m x =>
    obtain ⟨x,rfl⟩ := J.stepClass_surjective m x
    exact hom m x

/-- The homogeneous image of a filtered subspace at one height. -/
def stepImage (P : Submodule K B) (m : ℤ) : Submodule K (J.stepQuotient m) :=
  (P.comap (J.space m).subtype).map (J.stepClass m)

/-- The direct sum of the images at all heights as a subspace of the full sum. -/
def stepPart (P : Submodule K B) : Submodule K J.StepSum :=
  ⨅ m, (J.stepImage P m).comap (DirectSum.component K ℤ J.stepQuotient m)

theorem mem_stepPart (P : Submodule K B) (z : J.StepSum) :
    z ∈ J.stepPart P ↔ ∀ m, ∃ x : J.space m, x.val ∈ P ∧ J.stepClass m x = z m := by
  rw [stepPart,Submodule.mem_iInf]
  rfl

theorem stepPart_rees (P : Submodule K B) (z : J.StepSum) :
    z ∈ J.stepPart P ↔ ∀ m, ∃ x : J.space m, x.val ∈ P ∧
      J.term m x = J.component m (J.stepSumEquiv z) := by
  rw [J.mem_stepPart]
  apply forall_congr'
  intro m
  apply exists_congr
  intro x
  rw [J.stepSumEquiv_component, ← J.stepInto_class, (J.stepInto_injective m).eq_iff]
  rfl

variable (X : G.AlgebraAction B)

def StepInduced (Y : G.AlgebraAction J.StepSum) : Prop :=
  ∀ (m : ℤ) (x : J.space m) (u : G.Dual), ∃ h : X.rep.action u x.val ∈ J.space m,
    Y.rep.action u (J.stepTerm m x) = J.stepTerm m ⟨_,h⟩

variable {J X} {Z : G.AlgebraAction J.Gr} {Y : G.AlgebraAction J.StepSum}

theorem stepInduced_iff (hZ : J.Induced X Z) :
    J.StepInduced X Y ↔ Y.Equivariant Z J.stepSumEquiv.toAlgHom := by
  constructor
  · intro h
    apply AlgebraAction.equivariant_action.mpr
    intro u z
    change Z.rep.action u (J.stepSumEquiv z) = J.stepSumEquiv (Y.rep.action u z)
    induction z using J.stepSum_induction with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,map_add]
    | hom m x =>
      obtain ⟨hu,he⟩ := h m x u
      rw [he, J.stepSumEquiv_term, J.stepSumEquiv_term]
      exact (hZ m x u).choose_spec
  · intro h m x u
    obtain ⟨hu,he⟩ := hZ m x u
    refine ⟨hu,J.stepSumEquiv.injective ?_⟩
    have ht (z : J.StepSum) : Z.rep.action u (J.stepSumEquiv z) =
        J.stepSumEquiv (Y.rep.action u z) := h.on_rep u z
    rw [← ht, J.stepSumEquiv_term, J.stepSumEquiv_term, he]

theorem Induced.steps (hZ : J.Induced X Z) :
    J.StepInduced X (Z.alongEquiv J.stepSumEquiv) :=
  (stepInduced_iff hZ).mpr (Z.alongEquiv_equivariant _)

theorem StepInduced.unique {T : G.AlgebraAction J.StepSum}
    (h : J.StepInduced X Y) (k : J.StepInduced X T) : Y.ρ = T.ρ := by
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  let u := Dual.ofLin G v
  change Y.rep.action u z = T.rep.action u z
  induction z using J.stepSum_induction with
  | zero => rw [map_zero,map_zero]
  | add z w hz hw => rw [map_add,map_add,hz,hw]
  | hom m x => exact (h m x u).choose_spec.trans (k m x u).choose_spec.symm

theorem StepInduced.quotients (h : J.StepInduced X Y) :
    Representation.QuotientAction J.stepQuotient Y.rep X.rep J.space J.stepClass :=
  Representation.quotientAction_of_terms _ _ _ _ _ J.stepClass_surjective h

end CharTwo.Increasing
