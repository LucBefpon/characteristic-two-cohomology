import PhaseTwo.YonedaScalarComodule
import PhaseTwo.ABRegularAllLarge
import CharTwo.BarNerveScalarGeometry

/-! # Yoneda extensions and the regular cochains of the first kernel -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist finiteAug

local notation "E" => G.extendField L
local notation "ε" => G.aug
local notation "θ" => AffineGroup.aug (G.extendField L)
local notation "F" => G.scalarDist L
local notation "κ" => G.barChange_semilinear L
local notation "B" => AffineGroup.Dist (G.extendField L)
variable {n : ℕ}

open CharTwo.FamilyFields
universe u

def regular : G.SmallYoneda ≃ₐ[K] G.FirstRegularH :=
  G.smallYonedaDerived.trans G.regularExt.symm

theorem regular_derived (x : G.SmallYoneda) :
    G.regularExt (regular G x) = G.smallYonedaDerived x :=
  G.regularExt.apply_symm_apply _

theorem regular_grade (x : G.SmallYoneda) :
    regular G x ∈ G.firstDegree n ↔ x ∈ G.smallYonedaGrade n := by
  rw [← G.regularExt_grade, regular_derived, G.smallYonedaDerived_degree]

theorem regular_rational :
    RationalIso G.finiteYonedaAction G.regularAction (regular G) := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  apply G.regularExt.injective
  change G.regularExt (G.regularAction.rep.action u (regular G x)) =
    G.regularExt (regular G (G.finiteYonedaAction.rep.action u x))
  rw [G.regularExt_action, regular_derived, regular_derived]
  exact AlgebraAction.Equivariant.on_rep G.finiteYonedaAction_rational.forward u x

theorem regular_sequence {x : G.FiniteSequence n} {y : (G.extendField L).FiniteSequence n}
    (c : BaseChange G x.toAll y.toAll) :
    G.scalarRegularH L (regular G (G.sequenceClass x)) =
      regular (G.extendField L) ((G.extendField L).sequenceClass y) := by
  rw [← scalar_sequence G L c]
  apply (G.extendField L).regularExt.injective
  rw [G.scalarRegularH_ext L,regular_derived,regular_derived,scalar_derived]

theorem regularity (red : G.Reductive) :
    ABRegular.UniformRegular.{u} G.SmallYoneda ∧
    ABRegular.UniformRegular.{u} G.FirstRegularH :=
  ⟨ABRegular.uniform (SplittingDomain.of_equiv G.smallYonedaDerived.toRingEquiv
    (firstExt_splittingDomain G red)), ABRegular.uniform
    (SplittingDomain.of_equiv G.regularExt.toRingEquiv (firstExt_splittingDomain G red))⟩

end
end PhaseTwo.YonedaScalar
