import PhaseTwo.ChartDual
import CharTwo.LocalAd

/-!
# First-order products in an affine group
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}


abbrev step (v : G.lie) := DualTest.point (G.lie_derives v)

theorem step_injective : Function.Injective (step (G := G)) := by
  intro v w h
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [← dual_slope,← dual_slope]
  exact congrArg (fun x : G.Point (Trunc K 2) => vel K (x.eval a)) h

theorem step_res (v : G.lie) : Point.extend (res K) (step v) = 1 := point_origin _

theorem res_base (x : G.Point K) : Point.extend (res K) (base (Trunc K 2) x) = x := by
  rw [extend_base]
  rfl

theorem step_surjective (x : G.Point (Trunc K 2)) (hx : Point.extend (res K) x = 1) :
    ∃ v : G.lie, step v = x := by
  have h := slope_derives x
  rw [show Point.extend (DualTest.origin K K) x = 1 from hx] at h
  let v : G.lie := ⟨Dual.ofLin G ((vel K).comp x.eval.toLinearMap),h⟩
  refine ⟨v,Point.ext (AlgHom.ext fun a => first_ext ?_ ?_)⟩
  · exact congrArg (fun y : G.Point K => y.eval a) ((step_res v).trans hx.symm)
  · exact dual_slope v a

theorem mul_vel (x y : G.Point (Trunc K 2)) (hx : Point.extend (res K) x = 1)
    (hy : Point.extend (res K) y = 1) (a : A) :
    vel K ((x*y).eval a) = vel K (x.eval a) + vel K (y.eval a) := by
  have hx' (b : A) : DualTest.origin K K (x.eval b) = G.ε b :=
    congrArg (fun z : G.Point K => z.eval b) hx
  have hy' (b : A) : DualTest.origin K K (y.eval b) = G.ε b :=
    congrArg (fun z : G.Point K => z.eval b) hy
  suffices h : vel K ((x*y).eval a) =
      vel K ((x*1).eval a) + vel K (((1 : G.Point (Trunc K 2))*y).eval a) by
    rwa [mul_one,one_mul] at h
  rw [Point.mul_eval,Point.mul_eval,Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add,hu,hv]
    abel
  | tmul b c =>
    simp only [Algebra.TensorProduct.productMap_apply_tmul,Point.one_eval,vel,DualTest.slope_mul,hx',hy',
      show ∀ z : K, DualTest.slope K K (algebraMap K (Trunc K 2) z) = 0 from scalar_vel,
      AlgHom.commutes,Algebra.algebraMap_self_apply,mul_zero,zero_add,add_zero]
    exact add_comm _ _

theorem step_add (v w : G.lie) : step (v+w) = step v * step w := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply first_ext
  · exact congrArg (fun z : G.Point K => z.eval a) (show
      Point.extend (res K) (step (v+w)) = Point.extend (res K) (step v * step w) by
        rw [map_mul,step_res,step_res,step_res,one_mul])
  · rw [mul_vel _ _ (step_res _) (step_res _)]
    simp only [vel,step,dual_slope]
    rfl

theorem step_neg (v : G.lie) : step (-v) = (step v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← step_add,neg_add_cancel]
  exact dual_zero G

theorem step_ad (x : G.Point K) (v : G.lie) :
    step (localAd x v) = base (Trunc K 2) x * step v * (base (Trunc K 2) x)⁻¹ := by
  change step ((conjugate x⁻¹).tangent v) = _
  rw [step,← dual_map,conjugate_point,base_inv,inv_inv]

theorem translated (x : G.Point (Trunc K 2)) (n : G.Point K)
    (h : Point.extend (res K) x = n) :
    ∃ v : G.lie, step v * base (Trunc K 2) n = x := by
  obtain ⟨v,hv⟩ := step_surjective (x * (base (Trunc K 2) n)⁻¹)
    (by rw [map_mul,map_inv,h,res_base,mul_inv_cancel])
  exact ⟨v,by rw [hv,inv_mul_cancel_right]⟩

end
end PhaseTwo.Chart
