import CharTwo.PointSeparation
import CharTwo.OperatorProducts
import CharTwo.SymbolWeights

/-! # Algebra actions from regular actions on rational points -/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A}

/-- Restriction of a rational representation to the group of points. -/
def Representation.onPoints (V : G.Representation M) : Symbol.Action K (G.Point K) M :=
  V.action.toMonoidHom.comp G.pointDual

namespace AlgebraAction

def onPoints (X : G.AlgebraAction B) : G.Point K →* (B →ₐ[K] B) where
  toFun g := X.act g
  map_one' := X.act_one
  map_mul' := X.act_mul

theorem act_rep (X : G.AlgebraAction B) (g : G.Point K) (b : B) :
    Representation.onPoints X.rep g b = X.act g b := (X.act_apply g b).symm

theorem ext_points {X Y : G.AlgebraAction B} (hd : G.separating)
    (h : ∀ g, X.act g = Y.act g) : X.ρ = Y.ρ := by
  exact AlgHom.ext fun b => hd.specialize_ext fun g => DFunLike.congr_fun (h g) b

/-- Regularity of a point action, allowing infinite-dimensional algebras. -/
def Regular (π : G.Point K →* (B →ₐ[K] B)) : Prop :=
  ∀ b, ∃ t : B ⊗[K] A, ∀ g : G.Point K, specialize B g t = π g b

theorem of_regular (hd : G.separating) (π : G.Point K →* (B →ₐ[K] B)) (h : Regular π) :
    ∃ X : G.AlgebraAction B, ∀ g, X.act g = π g := by
  choose ρ eq using h
  let ψ : B →ₐ[K] B ⊗[K] A := {
    toFun := ρ
    map_zero' := hd.specialize_ext fun g => by rw [eq, map_zero, map_zero]
    map_one' := hd.specialize_ext fun g => by rw [eq, map_one, map_one]
    map_add' := fun a b => hd.specialize_ext fun g => by rw [map_add, eq, eq, eq, map_add]
    map_mul' := fun a b => hd.specialize_ext fun g => by rw [map_mul, eq, eq, eq, map_mul]
    commutes' := fun c => hd.specialize_ext fun g => by rw [eq, AlgHom.commutes, AlgHom.commutes] }
  have h₁ (b : B) : operator G ψ 1 b = b := by
    rw [← map_one G.pointDual, operator_point]
    change specialize B 1 (ρ b) = _
    rw [eq, map_one, AlgHom.one_apply]
  have hm (u v : G.Dual) (b : B) :
      operator G ψ (u*v) b = operator G ψ u (operator G ψ v b) := by
    apply operator_mul_of_points G ψ hd
    intro g j y
    change specialize B (g*j) (ρ y) = specialize B g (ρ (specialize B j (ρ y)))
    rw [eq, eq, eq, map_mul, AlgHom.mul_apply]
  exact ⟨ofOperator G ψ h₁ hm, fun g => AlgHom.ext fun b => eq b g⟩

variable (X : G.AlgebraAction B)

/-- An expansion in a fixed (possibly infinite) basis, using exactly
the matrix coefficients in the factorization criterion. -/
theorem act_coordinates {ι : Type} (e : Module.Basis ι K B) (b : B) :
    ∃ S : Finset ι, ∀ g : G.Point K, X.act g b =
      ∑ i ∈ S, g.eval (Representation.coeff X.rep (e.coord i) b) • e i := by
  have swap (f : B →ₗ[K] K) (t : B ⊗[K] A) :
      Bar.FiniteGroup.slice f (TensorProduct.comm K B A t) = slice f t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
    | tmul x a => rw [TensorProduct.comm_tmul, Bar.FiniteGroup.slice_simple, slice_tmul]
  obtain ⟨S, hs⟩ := Bar.FiniteGroup.slices_finite e (TensorProduct.comm K B A (X.ρ b))
  have eq := congrArg (TensorProduct.comm K A B) (hs S (Finset.Subset.refl _))
  simp only [map_sum, TensorProduct.comm_tmul, swap, TensorProduct.comm_comm] at eq
  refine ⟨S, fun g => ?_⟩
  change specialize B g (X.ρ b) = _
  rw [← eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ => specialize_simple _ _ _

end AlgebraAction

end
end CharTwo.AffineGroup
