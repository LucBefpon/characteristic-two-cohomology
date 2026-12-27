import PhaseTwo.YonedaScalarCocycle

/-! # The scalar-extension map on Ext computed by actual Yoneda sequences -/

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

theorem derived {x : Extension ε n} {y : Extension θ n}
    (c : BaseChange G x y) :
    G.scalarExt L (G.yonedaDerived (Total.incl x.project)) =
      (G.extendField L).yonedaDerived (Total.incl y.project) := by
  change G.scalarExt L (G.barExt (G.yonedaBar (Total.incl x.project))) =
    (G.extendField L).barExt ((G.extendField L).yonedaBar (Total.incl y.project))
  rw [G.scalarExt_bar,G.yoneda_incl,(G.extendField L).yoneda_incl]
  exact congrArg (G.extendField L).barExt (value G c)

theorem finite_derived {x : G.FiniteSequence n} {y : (G.extendField L).FiniteSequence n}
    (c : BaseChange G x.toAll y.toAll) :
    G.scalarExt L (G.smallYonedaDerived (G.sequenceClass x)) =
      (G.extendField L).smallYonedaDerived ((G.extendField L).sequenceClass y) := by
  change G.scalarExt L (G.barExt (G.smallYonedaBar (G.sequenceClass x))) =
    (G.extendField L).barExt ((G.extendField L).smallYonedaBar ((G.extendField L).sequenceClass y))
  rw [G.scalarExt_bar,G.smallYonedaBar_sequence,(G.extendField L).smallYonedaBar_sequence]
  exact congrArg (G.extendField L).barExt (value G c)

variable (L)
def scalar : G.SmallYoneda →+* (G.extendField L).SmallYoneda :=
  (G.extendField L).smallYonedaDerived.symm.toAlgHom.toRingHom.comp
    ((G.scalarExt L).comp G.smallYonedaDerived.toAlgHom.toRingHom)

theorem scalar_derived (z : G.SmallYoneda) :
    (G.extendField L).smallYonedaDerived (scalar G L z) =
      G.scalarExt L (G.smallYonedaDerived z) :=
  (G.extendField L).smallYonedaDerived.apply_symm_apply _

theorem scalar_extends : Scalar.Extends K L (scalar G L) := by
  apply (G.scalarExt_extends L).transport G.smallYonedaDerived.symm
    (G.extendField L).smallYonedaDerived.symm
  intro z
  apply (G.extendField L).smallYonedaDerived.injective
  rw [AlgEquiv.apply_symm_apply,scalar_derived,AlgEquiv.apply_symm_apply]

theorem scalar_sequence {x : G.FiniteSequence n} {y : (G.extendField L).FiniteSequence n}
    (c : BaseChange G x.toAll y.toAll) :
    scalar G L (G.sequenceClass x) = (G.extendField L).sequenceClass y := by
  apply (G.extendField L).smallYonedaDerived.injective
  rw [scalar_derived]
  exact finite_derived G c

def extend : L ⊗[K] G.SmallYoneda ≃ₐ[L] (G.extendField L).SmallYoneda :=
  (scalar_extends G L).equiv

theorem extend_sequence (a : L) {x : G.FiniteSequence n} {y : (G.extendField L).FiniteSequence n}
    (c : BaseChange G x.toAll y.toAll) :
    extend G L (a ⊗ₜ[K] G.sequenceClass x) = a • (G.extendField L).sequenceClass y := by
  rw [extend,Scalar.Extends.equiv_tmul,scalar_sequence G L c]

end
end PhaseTwo.YonedaScalar
