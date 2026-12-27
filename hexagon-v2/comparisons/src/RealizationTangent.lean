import RealizationMatrixGroup
import RealizationAdjointExp
import CharTwo.VertexRightFields

/-! # Commutators, inverses, and faithful tangent matrices -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}

theorem primitive_scalar (v : H.lie) (c : L) : v.val.lin (algebraMap L B c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,(mem_lie _|>.mp v.property).one,smul_zero]

theorem inverse_tangent (v : H.lie) (a : B) : v.val.lin (H.σ a) = -v.val.lin a := by
  let i := AlgHom.id L B
  let e := (Algebra.ofId L B).comp H.ε
  have he (t : B ⊗[L] B) : v.val.lin (productMap H.σ i t) =
      v.val.lin (H.σ (productMap i e t)) + v.val.lin (productMap e i t) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add,ht,hu];abel
    | tmul b c =>
      change v.val.lin (H.σ b * c) = v.val.lin (H.σ (b * algebraMap L B (H.ε c))) +
        v.val.lin (algebraMap L B (H.ε b) * c)
      rw [map_mul H.σ,H.σ.commutes,v.property,v.property,v.property,
        H.counit_inv,primitive_scalar,primitive_scalar,H.ε.commutes,H.ε.commutes,
        Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,mul_zero,mul_zero,
        add_zero,zero_add,add_comm]
  have hp := he (H.Δ a)
  unfold i e at hp
  rw [H.antipode,H.counit_right,H.counit_left,primitive_scalar] at hp
  exact eq_neg_iff_add_eq_zero.mpr hp.symm

def comm (v w : H.lie) : H.lie := by
  refine ⟨v.val*w.val-w.val*v.val,?_⟩
  intro a b
  rw [Dual.lin_sub,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.sub_apply,
    Dual.mul_via_op,Dual.mul_via_op,(mem_lie _|>.mp v.property).op_product,
    (mem_lie _|>.mp w.property).op_product,map_add,map_add,v.property,v.property,w.property,
    w.property,Dual.op_counit,Dual.op_counit,Dual.op_counit,Dual.op_counit]
  simp only [Dual.mul_via_op]
  ring

theorem subgroup_comm {P : Subgroup (H.Point L)} {v w : H.lie}
    (hv : v ∈ subgroupLie P) (hw : w ∈ subgroupLie P) : comm v w ∈ subgroupLie P := by
  intro a ha
  have he (g : H.Point L) (hg : g ∈ P) (z : H.lie) (hz : z ∈ subgroupLie P) :
      g.eval (z.val.op a) = 0 := by
    rw [← H.pointDual_apply,← Dual.mul_via_op,H.dual_right]
    apply hz
    intro x hx
    rw [← H.pointDual_apply,← H.dual_right,← map_mul,H.pointDual_apply]
    exact ha _ (P.mul_mem hg hx)
  change (v.val*w.val-w.val*v.val).lin a = 0
  rw [Dual.lin_sub,LinearMap.sub_apply,Dual.mul_via_op,Dual.mul_via_op,
    hv _ (fun g hg => he g hg w hw),hw _ (fun g hg => he g hg v hv),sub_self]

namespace MatrixHull
variable {M : Type} [AddCommGroup M] [Module L M] [Module.Finite L M]
  (U : Subgroup (Module.End L M)ˣ)

theorem faithful : Function.Injective (onPoints U) := by
  intro g h e
  apply Point.ext
  apply AlgHom.ext
  intro a
  induction a using entry_induction U with
  | gen s f =>
    cases s with
    | false => rw [entry_inv,entry_inv,e]
    | true => rw [entry_eval,entry_eval,e]
  | scalar c => rw [AlgHom.commutes,AlgHom.commutes]
  | add _ _ x y => rw [map_add,map_add,x,y]
  | mul _ _ x y => rw [map_mul,map_mul,x,y]

theorem tangent_false (v : (group U).lie) (f : Module.Dual L (Module.End L M)) :
    v.val.lin (entry U false f) = -f (tangent U v) := by
  rw [tangent_apply]
  exact inverse_tangent v (entry U true f)

theorem tangent_injective : Function.Injective (tangent U) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  have he := LinearMap.mem_ker.mp hv
  apply Subtype.ext
  apply Dual.ext
  intro a
  change v.val.lin a = 0
  induction a using entry_induction U with
  | gen s f =>
    cases s with
    | false => rw [tangent_false,he,map_zero,neg_zero]
    | true => rw [← tangent_apply,he,map_zero]
  | scalar c => exact primitive_scalar _ _
  | add _ _ x y => rw [map_add,x,y,zero_add]
  | mul _ _ x y => rw [v.property,x,y,mul_zero,mul_zero,zero_add]

theorem tangent_comm (v w : (group U).lie) :
    tangent U (comm v w) = br (tangent U v) (tangent U w) := by
  change mat U (v.val*w.val-w.val*v.val) = _
  rw [map_sub,mat_mul,mat_mul]
  rfl

theorem tangent_ad (g : (group U).Point L) (v : (group U).lie) :
    tangent U (localAd g v) = conj (onPoints U g) (tangent U v) := by
  change mat U (localAd g v).val = _
  rw [localAd_dual,mat_mul,mat_mul,conj_apply,← map_inv]
  rfl

#print axioms subgroup_comm
#print axioms faithful
#print axioms tangent_injective
#print axioms tangent_comm
#print axioms tangent_ad
end MatrixHull
end PhaseTwo.Manuscript.Forms.Construction
