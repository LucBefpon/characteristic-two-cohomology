import PhaseTwo.ManuscriptBoundRootArtin

/-! # Corollary 10.3, conjugation in pointed test algebras -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

open Algebra.TensorProduct
open scoped TensorProduct

variable {R : Type} [CommRing R] [Algebra K R]
  {e : R →ₐ[K] K} {L : R →ₗ[K] K} {x y : G.Point R} {v w : G.lie}

structure Derives (e : R →ₐ[K] K) (L : R →ₗ[K] K) (x : G.Point R) (v : G.lie) : Prop where
  center : Point.extend e x = 1
  value : ∀ a, L (x.eval a) = v.val.lin a

theorem at_identity (hx : Point.extend e x = 1) (a : A) : e (x.eval a) = G.ε a := by
  rw [← Point.extend_eval,hx,Point.one_eval,Algebra.algebraMap_self_apply]

theorem LeibnizAt.derives (h : LeibnizAt e L) (hx : Point.extend e x = 1) :
    ∃ v, Derives e L x v := by
  refine ⟨⟨Dual.ofLin G (L.comp x.eval.toLinearMap),?_⟩,hx,fun _ => rfl⟩
  intro a b
  change L (x.eval (a*b)) = G.ε a * L (x.eval b) + G.ε b * L (x.eval a)
  rw [map_mul,h _ _,at_identity hx,at_identity hx]

namespace Derives
variable (hx : Derives e L x v)
include hx

theorem inside (hm : InSubgroup H x) : v ∈ subgroupLie H := by
  intro a ha
  rw [← hx.value,hm _ ha,map_zero]

theorem mul (h : LeibnizAt e L) (hy : Derives e L y w) : Derives e L (x*y) (v+w) := by
  refine ⟨by rw [map_mul,hx.center,hy.center,one_mul],fun a => ?_⟩
  have ht (t : A ⊗[K] A) : L (productMap x.eval y.eval t) =
      pair (1 : G.Dual).lin w.val.lin t + pair v.val.lin (1 : G.Dual).lin t := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => rw [map_add,map_add,ht,hs,map_add,map_add,add_add_add_comm]
    | tmul a b =>
      rw [productMap_apply_tmul,h _ _,at_identity hx.center,at_identity hy.center,hx.value,
        hy.value,pair_tmul,pair_tmul,mul_comm (G.ε b)]
      rfl
  rw [Point.mul_eval,ht,← Dual.mul_apply,← Dual.mul_apply,one_mul,mul_one,add_comm]
  rfl

theorem inv (h : LeibnizAt e L) : Derives e L x⁻¹ (-v) := by
  obtain ⟨w,hw⟩ := h.derives (show Point.extend e x⁻¹ = 1 by rw [map_inv,hx.center,inv_one])
  have he : w + v = 0 := by
    have hu := hw.mul h hx
    rw [inv_mul_cancel] at hu
    apply Subtype.ext
    apply Dual.ext
    intro a
    rw [← hu.value,Point.one_eval,← x.eval.commutes,hx.value]
    exact LinearMap.congr_fun (G.jetCovector_scalar _) v
  rwa [← eq_neg_of_add_eq_zero_left he]

theorem conjugate_by (g : G.Point K) :
    Derives e L (base R g * x * (base R g)⁻¹) (localAd g v) := by
  have he : base R g * x * (base R g)⁻¹ = (conjugate g⁻¹).point x := by
    rw [conjugate_point,base_inv,inv_inv]
  refine ⟨by rw [map_mul,map_mul,map_inv,hx.center,mul_one,mul_inv_cancel],fun a => ?_⟩
  rw [he,Hom.point_eval,hx.value]
  rfl

theorem zero (hf : ∀ a, L (x.eval a) = 0) : v = 0 :=
  Subtype.ext (Dual.ext fun a => (hx.value a).symm.trans (hf a))

theorem zero_of_surjective (hf : Function.Surjective x.eval) (hv : v = 0) : L = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨u,rfl⟩ := hf a
  rw [hx.value,hv]
  rfl

end Derives

end
end PhaseTwo.ManuscriptBound
