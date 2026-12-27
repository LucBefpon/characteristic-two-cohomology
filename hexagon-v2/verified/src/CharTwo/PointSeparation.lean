import CharTwo.ActionLaws
import CharTwo.VertexCharacters

/-!
# Recovering generic coefficient identities from point identities

The density condition is explicit. It holds for every reduced affine
group of finite type over an algebraically closed field. In particular,
the arguments below never extend this method to arbitrary ground fields
without checking density.
-/
namespace CharTwo
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]

theorem slice_exchange (u : M →ₗ[K] K) (v : A →ₗ[K] K) (t : M ⊗[K] A) :
    u (Bar.FiniteGroup.slice v t) = v (slice u t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul m a =>
    rw [Bar.FiniteGroup.slice_simple, slice_tmul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm]

namespace AffineGroup
variable (G : AffineGroup K A)

def separating : Prop := ∀ ⦃a b : A⦄, (∀ g : G.Point K, g.eval a = g.eval b) → a = b

theorem separating_of_reduced [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced A] :
    G.separating := by
  intro a b h
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical K ⊥ (a-b)).mp
  intro f _
  rw [map_sub]
  exact sub_eq_zero.mpr (h ⟨f⟩)

theorem separating_of_smooth [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth) :
    G.separating := by
  let := s.reduced
  exact G.separating_of_reduced

def pointDual : G.Point K →* G.Dual where
  toFun g := Dual.ofLin G g.eval.toLinearMap
  map_one' := Dual.ext fun a => by
    change (1 : G.Point K).eval a = G.ε a
    rw [Point.one_eval]
    rfl
  map_mul' g h := Dual.ext fun a => LinearMap.congr_fun (Point.mul_lin g h) a

theorem pointDual_apply (g : G.Point K) (a : A) : (G.pointDual g).lin a = g.eval a := rfl

theorem dual_left (u v : G.Dual) (a : A) :
    (u*v).lin a = u.lin (Bar.FiniteGroup.slice v.lin (G.Δ a)) := by
  rw [Dual.mul_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [pair_tmul, Bar.FiniteGroup.slice_simple, map_smul, smul_eq_mul, mul_comm]

theorem dual_right (u v : G.Dual) (a : A) :
    (u*v).lin a = v.lin (slice u.lin (G.Δ a)) :=
  (G.dual_left u v a).trans (slice_exchange _ _ _)

variable {G}

theorem separating.tensor {s t : M ⊗[K] A} (h : G.separating)
    (test : ∀ g : G.Point K,
      Bar.FiniteGroup.slice g.eval.toLinearMap s = Bar.FiniteGroup.slice g.eval.toLinearMap t) :
    s = t := by
  apply slice_ext
  intro u
  apply h
  intro g
  exact (slice_exchange u g.eval.toLinearMap s).symm.trans
    ((congrArg u (test g)).trans (slice_exchange _ _ _))

/-- Evaluate only the group variable of a tensor. -/
def specialize (B : Type) [CommRing B] [Algebra K B] (g : G.Point K) : B ⊗[K] A →ₐ[K] B :=
  productMap (AlgHom.id K B) (base B g).eval

theorem specialize_apply (g : G.Point K) (t : B ⊗[K] A) :
    specialize B g t = Bar.FiniteGroup.slice g.eval.toLinearMap t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | tmul b a =>
    rw [specialize, productMap_apply_tmul, Bar.FiniteGroup.slice_simple, Algebra.smul_def, mul_comm]
    rfl

theorem specialize_simple (g : G.Point K) (b : B) (a : A) :
    specialize B g (b ⊗ₜ[K] a) = g.eval a • b := by
  rw [specialize_apply, Bar.FiniteGroup.slice_simple]
  rfl

theorem separating.specialize_ext {s t : B ⊗[K] A} (h : G.separating)
    (test : ∀ g : G.Point K, specialize B g s = specialize B g t) : s = t :=
  h.tensor fun g => by rw [← specialize_apply g, ← specialize_apply g]; exact test g

namespace AlgebraAction
variable (G) (ρ : B →ₐ[K] B ⊗[K] A)

theorem operator_eval (u : G.Dual) (b : B) (f : B →ₗ[K] K) :
    f (operator G ρ u b) = u.lin (slice f (ρ b)) := slice_exchange f _ _

theorem operator_point (g : G.Point K) (b : B) :
    operator G ρ (G.pointDual g) b = specialize B g (ρ b) :=
  (specialize_apply _ _).symm

/-- Extend both variables of the action law separately. -/
theorem operator_mul_of_points (hd : G.separating)
    (h : ∀ (g j : G.Point K) b, specialize B (g*j) (ρ b) =
      specialize B g (ρ (specialize B j (ρ b)))) (u v : G.Dual) (b : B) :
    operator G ρ (u*v) b = operator G ρ u (operator G ρ v b) := by
  have step (j : G.Point K) :
      operator G ρ (u * G.pointDual j) b = operator G ρ u (operator G ρ (G.pointDual j) b) := by
    apply Representation.dual_ext (K := K)
    intro f
    rw [operator_eval, operator_eval, dual_left]
    apply congrArg u.lin
    apply hd
    intro g
    change (G.pointDual g).lin _ = (G.pointDual g).lin _
    rw [← dual_left, ← operator_eval, ← operator_eval, ← map_mul, operator_point, operator_point,
      operator_point, h]
  apply Representation.dual_ext (K := K)
  intro f
  change _ = (f.comp (operator G ρ u)) (operator G ρ v b)
  rw [operator_eval, operator_eval, dual_right]
  apply congrArg v.lin
  apply hd
  intro j
  change (G.pointDual j).lin _ = (G.pointDual j).lin _
  rw [← dual_right, ← operator_eval, ← operator_eval, step]
  rfl

end AlgebraAction
end AffineGroup
end
end CharTwo
