import CharTwo.ActionPullback
import CharTwo.FunctorLaws

/-!
# Rational pullbacks for all group morphisms

The pullback maps intertwine conjugation after restriction along the
acting group morphism. This is independent of evaluating on either
reduced scheme. No density of field points is used.
-/
namespace CharTwo.AffineGroup.Hom
noncomputable section
set_option autoImplicit false
open Symbol Frontier.Tate
open AlgebraAction
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (f : G.Hom H)

theorem conjugation_over : G.conjugation.Over H.conjugation f f.pull := by
  intro R _ _ p g
  rw [conjugation_point,conjugation_point]
  change (f.point (g⁻¹ * ⟨p⟩ * g)).eval = _
  rw [map_mul,map_mul,map_inv]
  rfl

theorem tate_over : G.tateAction.Over H.tateAction f f.pullT := by
  apply over_action.mpr
  intro u x
  obtain ⟨a,rfl⟩ := Symbol.cls_surjective _ x
  rw [H.tate_action_cls]
  change G.tateAction.rep.action u (Symbol.cls _ (mapFixed f.pull.toRingHom f.inv a)) =
    Symbol.cls _ (mapFixed f.pull.toRingHom f.inv _)
  rw [G.tate_action_cls]
  apply congrArg (Symbol.cls _)
  apply Subtype.ext
  rw [G.fixed_action_val]
  change G.conjugation.rep.action u (f.pull a.val) =
    f.pull (H.fixedAction.rep.action (f.dual u) a).val
  rw [H.fixed_action_val]
  exact over_action.mp f.conjugation_over u a.val

theorem graded_over {X : G.AlgebraAction G.GrT} {Y : H.AlgebraAction H.GrT}
    (hx : G.InducedGrAction X) (hy : H.InducedGrAction Y) : X.Over Y f f.pullGrT := by
  apply over_action.mpr
  intro u z
  induction z using gr_induction H.F with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]
  | hom q x h =>
    obtain ⟨hm,he⟩ := hy q x h (f.dual u)
    obtain ⟨hn,ht⟩ := hx q (f.pullT x) (f.pullT_mem h) u
    rw [f.pullGrT_term,he,ht,f.pullGrT_term]
    exact term_congr _ (over_action.mp f.tate_over u x)

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

def pullCycles : H.polyD.cycles →ₐ[K] G.polyD.cycles :=
  H.polyD.mapCycles G.polyD f.pullQ f.pullQ_d

theorem pullCycles_val (z : H.polyD.cycles) : (f.pullCycles z).val = f.pullQ z.val := rfl

theorem pullH_cupClass (z : H.polyD.cycles) :
    f.pullH (H.cupClass z) = G.cupClass (f.pullCycles z) := by
  apply G.comparison.injective
  rw [f.comparison_natural,H.cupClass_compare,G.cupClass_compare]
  rfl

theorem cycles_over : G.cycleAction.Over H.cycleAction f f.pullCycles := by
  apply over_action.mpr
  intro u z
  apply Subtype.ext
  rw [G.cycle_action_val,pullCycles_val,pullCycles_val,H.cycle_action_val]
  exact over_action.mp f.adjoint_over u z.val

theorem cup_over : G.cupAction.Over H.cupAction f f.pullH := by
  apply over_action.mpr
  intro u x
  obtain ⟨z,rfl⟩ := H.cupClass_surjective x
  rw [f.pullH_cupClass,H.cup_action_cls,G.cup_action_cls,f.pullH_cupClass]
  exact congrArg G.cupClass (over_action.mp f.cycles_over u z)

theorem ext_over : G.extAction.Over H.extAction f f.pullExt := by
  apply over_action.mpr
  intro u x
  obtain ⟨a,rfl⟩ := H.barExt.surjective x
  rw [f.pullExt_barExt,H.ext_action,G.ext_action,f.pullExt_barExt]
  exact congrArg G.barExt (over_action.mp f.cup_over u a)

end
end CharTwo.AffineGroup.Hom

#print axioms CharTwo.AffineGroup.Hom.tate_over
#print axioms CharTwo.AffineGroup.Hom.graded_over
#print axioms CharTwo.AffineGroup.Hom.cup_over
#print axioms CharTwo.AffineGroup.Hom.ext_over

