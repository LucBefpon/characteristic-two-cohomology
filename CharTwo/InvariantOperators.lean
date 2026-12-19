import CharTwo.Distribution
import CharTwo.Evaluation
import Mathlib.Tactic.Ring

/-!
# Invariant operators, the tangent space and the restricted square

A functional on the coordinate algebra operates by right translation in
the second variable of the coproduct. This realizes convolution as
composition. Its primitive elements are precisely derivations at the
identity. For them the operators are invariant vector fields.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {H : AffineGroup K B}

namespace Dual

def scalar (u : G.Dual) : A →ₗ[K] A := (Algebra.ofId K A).toLinearMap.comp u.lin

theorem scalar_apply (u : G.Dual) (x : A) : u.scalar x = algebraMap K A (u.lin x) := rfl

def op (u : G.Dual) : A →ₗ[K] A := G.conv LinearMap.id u.scalar

theorem op_apply (u : G.Dual) (x : A) : u.op x = pair LinearMap.id u.scalar (G.Δ x) := rfl

@[simp] theorem op_counit (u : G.Dual) (x : A) : G.ε (u.op x) = u.lin x := by
  rw [op_apply]
  conv_rhs => rw [← G.counit_left x]
  generalize G.Δ x = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [pair_tmul, productMap_apply_tmul, LinearMap.id_apply, scalar_apply, map_mul,
      G.ε.commutes, Algebra.algebraMap_self_apply]
    change G.ε a * u.lin b = u.lin (algebraMap K A (G.ε a) * b)
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem scalar_mul (u v : G.Dual) : (u * v).scalar = G.conv u.scalar v.scalar := by
  apply LinearMap.ext
  intro x
  rw [scalar_apply, mul_apply, conv_apply]
  generalize G.Δ x = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rw [pair_tmul, map_mul, pair_tmul, scalar_apply, scalar_apply]

theorem op_mul (u v : G.Dual) (x : A) : (u * v).op x = u.op (v.op x) := by
  rw [op, scalar_mul, ← conv_assoc, conv_apply, op_apply v]
  generalize G.Δ x = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [pair_tmul, pair_tmul, LinearMap.id_apply, scalar_apply,
      mul_comm (G.conv LinearMap.id u.scalar a), mul_comm a, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    rfl

@[simp] theorem op_one (x : A) : (1 : G.Dual).op x = x :=
  LinearMap.congr_fun (G.conv_mul_one (LinearMap.id : A →ₗ[K] A)) x

theorem mul_via_op (u v : G.Dual) (x : A) : (u * v).lin x = u.lin (v.op x) := by
  rw [← op_counit (u * v), op_mul, op_counit]

/-- A primitive functional is a derivation at the identity. -/
def Primitive (u : G.Dual) : Prop :=
  ∀ x y, u.lin (x * y) = G.ε x * u.lin y + G.ε y * u.lin x

theorem Primitive.one {u : G.Dual} (h : u.Primitive) : u.lin 1 = 0 := by
  have h' := h 1 1
  rw [one_mul, map_one G.ε, one_mul] at h'
  exact add_left_cancel (h'.symm.trans (add_zero _).symm)

theorem Primitive.op_product {u : G.Dual} (h : u.Primitive) (x y : A) :
    u.op (x * y) = x * u.op y + y * u.op x := by
  have h' (t s : A ⊗[K] A) :
      pair LinearMap.id u.scalar (t * s) =
        productMap (AlgHom.id K A) ((Algebra.ofId K A).comp G.ε) t *
          pair LinearMap.id u.scalar s +
        productMap (AlgHom.id K A) ((Algebra.ofId K A).comp G.ε) s *
          pair LinearMap.id u.scalar t := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul, mul_add, add_add_add_comm]
    | tmul a b =>
      induction s using TensorProduct.inductionOn with
      | add c d hc hd =>
        rw [mul_add, map_add, hc, hd, map_add, map_add, mul_add, add_mul, add_add_add_comm]
      | tmul c d =>
        simp only [tmul_mul_tmul, pair_tmul, LinearMap.id_apply, scalar_apply, h b d, map_add, map_mul,
          productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
        ring
  rw [op_apply, map_mul, h', G.counit_right, G.counit_right, op_apply, op_apply]

theorem Primitive.square [CharP K 2] {u : G.Dual} (h : u.Primitive) : (u * u).Primitive := by
  intro x y
  rw [mul_via_op, h.op_product, map_add, h x, h y, op_counit, op_counit,
    mul_via_op, mul_via_op, add_add_add_comm, mul_comm (u.lin y) (u.lin x),
    CharTwo.add_self_eq_zero, add_zero]

end Dual

variable (G)

/-- Lie algebra as the space of tangent vectors at the identity in the dual. -/
def lie : Submodule K G.Dual where
  carrier := {u | u.Primitive}
  zero_mem' := by
    intro x y
    simp
  add_mem' := by
    intro u v hu hv x y
    simp only [Dual.lin_add, LinearMap.add_apply, hu x y, hv x y, mul_add]
    rw [add_add_add_comm]
  smul_mem' := by
    intro c u hu x y
    simp only [Dual.lin_smul, LinearMap.smul_apply, hu x y, smul_eq_mul]
    ring

variable {G}

theorem mem_lie (u : G.Dual) : u ∈ G.lie ↔ u.Primitive := Iff.rfl

theorem lie_square [CharP K 2] {u : G.Dual} (h : u ∈ G.lie) : u * u ∈ G.lie :=
  ((mem_lie _).mp h).square

theorem lie_bracket [CharP K 2] {u v : G.Dual} (hu : u ∈ G.lie) (hv : v ∈ G.lie) :
    u * v + v * u ∈ G.lie := by
  have h := G.lie.sub_mem (lie_square (G.lie.add_mem hu hv))
    (G.lie.add_mem (lie_square hu) (lie_square hv))
  rw [add_mul, mul_add, mul_add, add_comm (v * u), add_add_add_comm,
    add_sub_cancel_left] at h
  exact h

theorem Hom.dual_lie (f : G.Hom H) {u : G.Dual} (hu : u ∈ G.lie) : f.dual u ∈ H.lie := by
  intro a b
  rw [Hom.dual_lin, map_mul, (mem_lie u).mp hu _ _, f.counit, f.counit, Hom.dual_lin, Hom.dual_lin]

/-- Differential of a group homomorphism. -/
def Hom.tangent (f : G.Hom H) : G.lie →ₗ[K] H.lie :=
  f.dual.toLinearMap.restrict fun _ => f.dual_lie

@[simp] theorem Hom.tangent_apply (f : G.Hom H) (u : G.lie) (b : B) :
    (f.tangent u).val.lin b = u.val.lin (f.pull b) := rfl

theorem Hom.tangent_sq [CharP K 2] (f : G.Hom H) (u : G.lie) :
    f.tangent ⟨u.val * u.val, lie_square u.property⟩ =
      ⟨(f.tangent u).val * (f.tangent u).val, lie_square (f.tangent u).property⟩ :=
  Subtype.ext (map_mul f.dual _ _)

end
end CharTwo.AffineGroup
