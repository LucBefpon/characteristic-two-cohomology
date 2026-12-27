import CharTwo.TangentPoints

/-! # Adjoint action on test-algebra valued tangent vectors -/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

namespace DerivesAt
variable {p : G.Point R} {v : A →ₗ[K] R} (h : DerivesAt p v) (x : G.Point R)
include h

theorem left : DerivesAt (x*p) (G.conv x.eval.toLinearMap v) := by
  have e (s t : A ⊗[K] A) :
      pair x.eval.toLinearMap v (s*t) =
        productMap x.eval p.eval s * pair x.eval.toLinearMap v t +
        productMap x.eval p.eval t * pair x.eval.toLinearMap v s := by
    induction s using TensorProduct.inductionOn with
    | add s u hs hu =>
      rw [add_mul, map_add, hs, hu, map_add, map_add, add_mul, mul_add, add_add_add_comm]
    | tmul a b =>
      induction t using TensorProduct.inductionOn with
      | add s u hs hu =>
        rw [mul_add, map_add, hs, hu, map_add, map_add, add_mul, mul_add, add_add_add_comm]
      | tmul c d =>
        simp only [tmul_mul_tmul, pair_tmul, AlgHom.toLinearMap_apply, map_mul,
          h b d, productMap_apply_tmul]
        ring
  intro a b
  rw [conv_apply, map_mul, e]
  rfl

theorem right : DerivesAt (p*x) (G.conv v x.eval.toLinearMap) := by
  have e (s t : A ⊗[K] A) :
      pair v x.eval.toLinearMap (s*t) =
        productMap p.eval x.eval s * pair v x.eval.toLinearMap t +
        productMap p.eval x.eval t * pair v x.eval.toLinearMap s := by
    induction s using TensorProduct.inductionOn with
    | add s u hs hu =>
      rw [add_mul, map_add, hs, hu, map_add, map_add, add_mul, mul_add, add_add_add_comm]
    | tmul a b =>
      induction t using TensorProduct.inductionOn with
      | add s u hs hu =>
        rw [mul_add, map_add, hs, hu, map_add, map_add, add_mul, mul_add, add_add_add_comm]
      | tmul c d =>
        simp only [tmul_mul_tmul, pair_tmul, AlgHom.toLinearMap_apply, map_mul,
          h a c, productMap_apply_tmul]
        ring
  intro a b
  rw [conv_apply, map_mul, e]
  rfl

end DerivesAt

variable (G)

/-- Precomposition of a tangent vector by the pullback of x ↦ g⁻¹ x g. -/
def adj (g : G.Point R) (v : A →ₗ[K] R) : A →ₗ[K] R :=
  G.conv (G.conv (g⁻¹).eval.toLinearMap v) g.eval.toLinearMap

theorem adj_derives (g : G.Point R) {v : A →ₗ[K] R} (h : DerivesAt (1 : G.Point R) v) :
    DerivesAt (1 : G.Point R) (G.adj g v) := by
  have h' := DerivesAt.right (DerivesAt.left h g⁻¹) g
  rw [mul_one, inv_mul_cancel] at h'
  exact h'

theorem adj_one (v : A →ₗ[K] R) : G.adj 1 v = v := by
  rw [adj, inv_one, one_conv, conv_one]

theorem adj_mul (g h : G.Point R) (v : A →ₗ[K] R) :
    G.adj (g*h) v = G.adj h (G.adj g v) := by
  simp only [adj, mul_inv_rev, Point.mul_lin, conv_assoc]

theorem adj_product (g : G.Point R) (u v : A →ₗ[K] R) :
    G.conv (G.adj g u) (G.adj g v) = G.adj g (G.conv u v) := by
  simp only [adj, conv_assoc]
  rw [← G.conv_assoc g.eval.toLinearMap, ← Point.mul_lin, mul_inv_cancel, one_conv]

theorem adj_zero (g : G.Point R) : G.adj g 0 = 0 := by rw [adj, conv_zero_right, conv_zero_left]

theorem adj_extend (g : G.Point R) (v : A →ₗ[K] R) (f : R →ₐ[K] S) :
    f.toLinearMap.comp (G.adj g v) = G.adj (Point.extend f g) (f.toLinearMap.comp v) := by
  rw [adj, conv_extend, conv_extend, adj, ← map_inv]
  rfl

theorem Hom.adj_pull {G : AffineGroup K A} {H : AffineGroup K B} (f : G.Hom H) (g : G.Point R)
    (v : A →ₗ[K] R) :
    (G.adj g v).comp f.pull.toLinearMap = H.adj (f.point g) (v.comp f.pull.toLinearMap) := by
  have e (u w : A →ₗ[K] R) :
      (G.conv u w).comp f.pull.toLinearMap =
        H.conv (u.comp f.pull.toLinearMap) (w.comp f.pull.toLinearMap) := by
    ext a
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, conv_apply, f.comul, pair_map]
    rfl
  rw [adj, e, e, adj, ← map_inv]
  rfl

/-- Acting by a constant point is exactly functorial pullback by the
conjugation morphism. The formula holds for linear distributions too. -/
theorem adj_base (g : G.Point K) (v : A →ₗ[K] R) :
    G.adj (base R g) v = v.comp (conjugate g).pull.toLinearMap := by
  let x := base A g
  let y := base R g
  have e (p : G.Point A) (a : A) :
      v ((p*x).eval a) = G.conv (v.comp p.eval.toLinearMap) y.eval.toLinearMap a := by
    rw [Point.mul_eval, conv_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul b c =>
      rw [productMap_apply_tmul, pair_tmul]
      change v (p.eval b * algebraMap K A (g.eval c)) =
        v (p.eval b) * algebraMap K R (g.eval c)
      rw [mul_comm, mul_comm (v _), ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  have d : v.comp (x⁻¹ * G.generic).eval.toLinearMap = G.conv (y⁻¹).eval.toLinearMap v := by
    ext a
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Point.mul_eval, conv_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul b c =>
      rw [productMap_apply_tmul, pair_tmul]
      change v (algebraMap K A (g.eval (G.σ b)) * c) = algebraMap K R (g.eval (G.σ b)) * v c
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  ext a
  change _ = v ((x⁻¹ * G.generic * x).eval a)
  rw [e, d]
  rfl

end
end CharTwo.AffineGroup
