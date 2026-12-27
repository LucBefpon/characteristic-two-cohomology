import CharTwo.BaseInvariants

/-!
# The three comparison diagrams over any extension of fields

The left-hand objects after base change are tensor products over the
ground field. The right-hand objects are computed for the extended
group using its own Lie basis, invariants and filtrations.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup Symbol Frontier.Tate

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {J : AffineGroup K B}

open scoped TensorProduct
open Algebra.TensorProduct

variable {L : Type} [Field L] [Algebra K L]


namespace AffineGroup
variable [CharP K 2] [Algebra.FiniteType K A] (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem SymbolIso.base_change {s : G.Smooth} (e : G.SymbolIso s)
    (f : (G.extendField L).SymbolIso (s.extendField L)) (x : G.GrT) :
    f.equiv (G.scalarGrT L x) = G.scalarH L s (e.equiv x) := by
  induction x using gr_induction G.F with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,(G.scalarH L s).map_add]
  | hom q z hz =>
    obtain ⟨a,ha,rfl⟩ := mem_F.mp hz
    rw [G.scalarGrT_term L a ha,f.formula q _ (G.extend_mem L ha),e.formula q a ha,
      G.scalarH_initialClass L s a ha]

theorem SymbolIso.tensor {s : G.Smooth} (e : G.SymbolIso s)
    (f : (G.extendField L).SymbolIso (s.extendField L)) :
    f.equiv.toAlgHom.comp (G.extendGrT L).toAlgHom =
      (G.extendH L s).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id L L) e.equiv.toAlgHom) :=
  (G.scalarGrT_extends L).square (G.scalarH_extends L s) _ _ (e.base_change L f)

namespace Reductive
variable (h : G.Reductive)

theorem tensor_cup :
    ((G.extendField L).evalHFirst (h.extendField L).smooth).comp (G.extendH L h.smooth).toAlgHom =
      (h.coneFirst_extends L).equiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) (G.evalHFirst h.smooth)) :=
  (G.scalarH_extends L h.smooth).square (h.coneFirst_extends L) _ _ (h.scalarConeFirst_eval L)

theorem tensor_tate :
    ((G.extendField L).evalTFirst (h.extendField L).smooth).comp (G.extendT L).toAlgHom =
      (h.involutionFirst_extends L).equiv.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L) (G.evalTFirst h.smooth)) :=
  (G.scalarT_extends L).square (h.involutionFirst_extends L) _ _ (h.scalarIFirst_eval L)

theorem tensor_cone_inclusion :
    ((G.extendField L).coneAction (h.extendField L).smooth).firstInvariants.val.comp
      (h.coneFirst_extends L).equiv.toAlgHom =
    (h.cone_extends L).equiv.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id L L) (G.coneAction h.smooth).firstInvariants.val) :=
  (h.coneFirst_extends L).square (h.cone_extends L) _ _ (h.scalarConeFirst_val L)

theorem tensor_involution_inclusion :
    ((G.extendField L).involutionAction (h.extendField L).smooth).firstInvariants.val.comp
      (h.involutionFirst_extends L).equiv.toAlgHom =
    (h.involutions_extend L).equiv.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id L L) (G.involutionAction h.smooth).firstInvariants.val) :=
  (h.involutionFirst_extends L).square (h.involutions_extend L) _ _ (h.scalarIFirst_val L)

end Reductive
end AffineGroup
end
end CharTwo

#print axioms CharTwo.Geometric.reductions
#print axioms CharTwo.AffineGroup.SymbolIso.tensor
#print axioms CharTwo.AffineGroup.Reductive.tensor_cup
#print axioms CharTwo.AffineGroup.Reductive.tensor_tate
