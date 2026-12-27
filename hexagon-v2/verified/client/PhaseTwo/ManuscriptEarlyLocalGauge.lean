import CharTwo.Adjoint
import CharTwo.VertexOrbitRankTangent

/-! # The Maurer–Cartan gauge change in the convolution algebra -/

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

theorem conv_deriv (G : AffineGroup K A) (q : B →ₐ[K] S) (δ : B →ₗ[K] S)
    (h : ∀ a b, δ (a*b) = q a * δ b + q b * δ a) (u v : A →ₗ[K] B) :
    δ.comp (G.conv u v) =
      G.conv (δ.comp u) (q.toLinearMap.comp v) +
      G.conv (q.toLinearMap.comp u) (δ.comp v) := by
  ext a
  rw [LinearMap.comp_apply,LinearMap.add_apply,conv_apply,conv_apply,conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add,ht,hs,add_add_add_comm]
  | tmul a b =>
    rw [pair_tmul,pair_tmul,pair_tmul,h]
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    ring

theorem conv_d (G : AffineGroup K A) (u v : A →ₗ[K] B) :
    D.d.toLinearMap.comp (G.conv u v) =
      G.conv (D.d.toLinearMap.comp u) v + G.conv u (D.d.toLinearMap.comp v) :=
  conv_deriv G (AlgHom.id K B) D.d.toLinearMap D.product u v

def field : A →ₗ[K] B :=
  G.conv (G.conv g.eval.toLinearMap s + D.d.toLinearMap.comp g.eval.toLinearMap)
    (g⁻¹).eval.toLinearMap

theorem field_mul :
    G.conv (field D g s) g.eval.toLinearMap =
      G.conv g.eval.toLinearMap s + D.d.toLinearMap.comp g.eval.toLinearMap := by
  rw [field,G.conv_assoc,← Point.mul_lin,inv_mul_cancel,G.conv_one]

theorem field_derives (hs : DerivesAt (1 : G.Point B) s) :
    DerivesAt (1 : G.Point B) (field D g s) := by
  have hd : DerivesAt g (D.d.toLinearMap.comp g.eval.toLinearMap) := by
    intro a b
    change D.d (g.eval (a*b)) = _
    rw [map_mul,D.product]; rfl
  have h := hs.left g
  rw [mul_one] at h
  have h' : DerivesAt g (G.conv g.eval.toLinearMap s + D.d.toLinearMap.comp g.eval.toLinearMap) := by
    intro a b
    rw [LinearMap.add_apply,h,hd,LinearMap.add_apply,LinearMap.add_apply,mul_add,mul_add]
    abel
  have hh := h'.right g⁻¹
  rw [mul_inv_cancel] at hh
  exact hh

theorem mul_cancel {u v : A →ₗ[K] B} (h : G.conv u g.eval.toLinearMap =
    G.conv v g.eval.toLinearMap) : u = v := by
  have he := congrArg (fun w => G.conv w (g⁻¹).eval.toLinearMap) h
  rwa [G.conv_assoc,G.conv_assoc,← Point.mul_lin,mul_inv_cancel,G.conv_one,G.conv_one] at he

theorem field_square [CharP K 2] (hs : D.d.toLinearMap.comp s = G.conv s s) :
    D.d.toLinearMap.comp (field D g s) = G.conv (field D g s) (field D g s) := by
  have h := congrArg (D.d.toLinearMap.comp) (field_mul D g s)
  have hzero : D.d.toLinearMap.comp (D.d.toLinearMap.comp g.eval.toLinearMap) = 0 :=
    LinearMap.ext fun a => D.sq _
  rw [conv_d,LinearMap.comp_add,conv_d,hzero,add_zero,hs] at h
  apply mul_cancel g
  rw [G.conv_assoc,field_mul,conv_add_right,← G.conv_assoc,field_mul,
    conv_add_left,G.conv_assoc,add_comm (G.conv g.eval.toLinearMap (G.conv s s)),← h,
    add_assoc,CharTwo.twice K,add_zero]

end Gauge

end
end PhaseTwo.Manuscript.Local
