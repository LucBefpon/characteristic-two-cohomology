import CharTwo.SymbolBiOrderReesAction
import CharTwo.RationalUntwist

/-! # Coaction on the homology of the family and its comparison isomorphism -/

noncomputable section
namespace CharTwo
open AffineGroup
set_option autoImplicit false

namespace Family.Periodic
variable {K A R P : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  [CommRing P] [Algebra R P] [Algebra K P] [IsScalarTower K R P] {u : R}
  {G : AffineGroup K A} (D : Periodic R P u) (X : G.AlgebraAction P)

abbrev groundRing : CommRing D.H := inferInstance
abbrev groundAlgebra : Algebra K D.H := inferInstance

def Compatible : Prop := X.rep.Intertwines X.rep (D.d.restrictScalars K)

namespace Compatible
variable {D X} (h : D.Compatible X)

include h in
theorem commute (v : G.Dual) (x : P) :
    X.rep.action v (D.d x) = D.d (X.rep.action v x) :=
  (Bar.FiniteGroup.intertwines_all _ _ _).mp h v x

include h in
theorem cycles_exist :
    ∃ Y : G.AlgebraAction D.cycles, Y.Equivariant X (D.cycles.val.restrictScalars K) := by
  apply AlgebraAction.exists_of_injective _ _ (fun _ _ e => Subtype.ext e)
  intro v x
  have hx : X.rep.action v x.val ∈ D.cycles := by
    rw [D.mem_cycles,← h.commute,D.d_cycle,map_zero]
  exact ⟨⟨_,hx⟩,rfl⟩

def cyclesAction := h.cycles_exist.choose

theorem cycles_equivariant :
    h.cyclesAction.Equivariant X (D.cycles.val.restrictScalars K) :=
  h.cycles_exist.choose_spec

theorem cycles_val (v : G.Dual) (z : D.cycles) :
    (h.cyclesAction.rep.action v z).val = X.rep.action v z.val :=
  (AlgebraAction.Equivariant.on_rep h.cycles_equivariant v z).symm

theorem homology_exists :
    ∃ Y : G.AlgebraAction D.H, h.cyclesAction.Equivariant Y (D.cls.restrictScalars K) := by
  apply AlgebraAction.exists_of_surjective _ _ D.onto
  intro v x hx
  obtain ⟨y,hy⟩ := D.zero_iff.mp hx
  exact D.zero_iff.mpr ⟨X.rep.action v y,by rw [h.cycles_val,← hy,h.commute]⟩

def homologyAction := h.homology_exists.choose

theorem homology_equivariant :
    h.cyclesAction.Equivariant h.homologyAction (D.cls.restrictScalars K) :=
  h.homology_exists.choose_spec

theorem homology_cls (v : G.Dual) (z : D.cycles) :
    h.homologyAction.rep.action v (D.cls z) = D.cls (h.cyclesAction.rep.action v z) :=
  AlgebraAction.Equivariant.on_rep h.homology_equivariant v z

end Compatible
end Family.Periodic

namespace AffineGroup
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A) (s : G.Smooth)

theorem relative_compatible : G.relativeComplex.Compatible (G.adicReesAction s) :=
  G.relative_intertwines s

abbrev relativeCyclesAction := (G.relative_compatible s).cyclesAction
local instance relativeRing : CommRing G.relativeComplex.H :=
  G.relativeComplex.groundRing
local instance relativeAlgebra : Algebra K G.relativeComplex.H :=
  G.relativeComplex.groundAlgebra

abbrev relativeAction := (G.relative_compatible s).homologyAction

theorem cycleCoefficient_action (v : G.Dual) (z : G.relativeComplex.cycles) (i : ℤ) :
    G.cycleCoefficient ((G.relativeCyclesAction s).rep.action v z) i =
      G.fixedAction.rep.action v (G.cycleCoefficient z i) := by
  apply Subtype.ext
  rw [G.cycleCoefficient_val,G.fixed_action_val,G.cycleCoefficient_val]
  erw [(G.relative_compatible s).cycles_val,G.adicRees_coeff]

namespace Reductive
variable {G} (h : G.Reductive)

theorem relativeComparison_action (v : G.Dual) (x : G.relativeComplex.H) :
    (G.tateReesAction h.smooth).rep.action v (h.relativeComparison x) =
      h.relativeComparison ((G.relativeAction h.smooth).rep.action v x) := by
  obtain ⟨z,rfl⟩ := G.relativeComplex.onto x
  erw [(G.relative_compatible h.smooth).homology_cls]
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [G.tateRees_coeff,h.relativeComparison_class,h.relativeComparison_class,G.tate_action_cls]
  exact congrArg (Symbol.cls _) (G.cycleCoefficient_action h.smooth v z i).symm

theorem relativeComparison_rational :
    RationalIso (G.relativeAction h.smooth) (G.tateReesAction h.smooth)
      (h.relativeComparison.restrictScalars K) :=
  rationalIso_of_equivariant
    (AlgebraAction.equivariant_action.mpr (h.relativeComparison_action))

theorem relativeComparison_test :
    Representation.TestMap (G.relativeAction h.smooth).rep (G.tateReesAction h.smooth).rep
      (h.relativeComparison.restrictScalars K).toLinearMap ∧
    Representation.TestMap (G.tateReesAction h.smooth).rep (G.relativeAction h.smooth).rep
      (h.relativeComparison.restrictScalars K).symm.toLinearMap :=
  AlgebraAction.Equivariant.testBoth h.relativeComparison_rational.forward

end Reductive
end AffineGroup
end CharTwo
