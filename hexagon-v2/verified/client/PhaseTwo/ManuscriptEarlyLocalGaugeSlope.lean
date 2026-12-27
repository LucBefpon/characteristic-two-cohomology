import PhaseTwo.ManuscriptEarlyLocalGauge
import CharTwo.LocalGroup

/-! # Specialization and first variation of the gauge change -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Gauge
open CharTwo.AffineGroup
open scoped TensorProduct

variable {S : Type} [CommRing S] [Algebra K S]
    {G : AffineGroup K A} (D : Differential K B) (g : G.Point B) (s : A →ₗ[K] B)

open CharTwo.AffineGroup.OrbitRank
variable (q : B →ₐ[K] K) (hq : ∀ b, q (D.d b) = 0)
    (hg : q.toLinearMap.comp g.eval.toLinearMap = (1 : G.Point K).eval.toLinearMap)

def tangentD (hq : ∀ b, q (D.d b) = 0) (v : tangentSpace q) : tangentSpace q :=
  ⟨v.val.comp D.d.toLinearMap,fun a b => by
    change v.val (D.d (a*b)) = q a * v.val (D.d b) + q b * v.val (D.d a)
    rw [D.product,map_add,v.property,v.property,hq,hq,zero_mul,zero_mul,add_zero,add_zero]⟩

include hq hg in
theorem at_point :
    q.toLinearMap.comp (field D g s) = q.toLinearMap.comp s := by
  have h := congrArg q.toLinearMap.comp (field_mul D g s)
  have hd : q.toLinearMap.comp (D.d.toLinearMap.comp g.eval.toLinearMap) = 0 :=
    LinearMap.ext fun _ => hq _
  rw [G.conv_extend,LinearMap.comp_add,hd,add_zero,G.conv_extend,hg,
    G.conv_one,G.one_conv] at h
  exact h

include hq hg in
theorem variation [CharP K 2] [Algebra.FiniteType K A]
    (v : tangentSpace q) (x y : G.lie)
    (hx : v.val.comp g.eval.toLinearMap = x.val.lin) (hy : q.toLinearMap.comp s = y.val.lin) :
    v.val.comp (field D g s) = (G.model.ad y x).val.lin + v.val.comp s +
      (tangentD D q hq v).val.comp g.eval.toLinearMap := by
  have h := congrArg v.val.comp (field_mul D g s)
  rw [conv_deriv G q v.val v.property,LinearMap.comp_add,conv_deriv G q v.val v.property,
    hg,G.conv_one,G.one_conv,at_point D g s q hq hg,hx,hy] at h
  have c : G.conv y.val.lin x.val.lin + G.conv y.val.lin x.val.lin = 0 := twice K _
  have k := congrArg (fun t => t + G.conv y.val.lin x.val.lin) h
  rw [add_assoc (v.val.comp (field D g s)),c,add_zero] at k
  rw [k,G.model_ad,Dual.lin_add,Dual.lin_mul,Dual.lin_mul]
  change _ + _ + v.val.comp (D.d.toLinearMap.comp g.eval.toLinearMap) + _ =
      _ + _ + v.val.comp (D.d.toLinearMap.comp g.eval.toLinearMap)
  abel

end Gauge

end
end PhaseTwo.Manuscript.Local
