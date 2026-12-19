import CharTwo.SymbolRelativeDensity
import CharTwo.SymbolFieldSmooth

/-!
# Test-algebra points of a subgroup given on field points

The ideal of functions vanishing on a subgroup of rational points
cuts out a subgroup over every test algebra. Tensor coefficients
give the product law directly from the pointwise product.
-/
namespace CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A R D : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {B : Subgroup (G.Point K)}

def InSubgroup (B : Subgroup (G.Point K)) (x : G.Point R) : Prop :=
  ∀ a ∈ vanishIdeal (B : Set (G.Point K)), x.eval a = 0

namespace InSubgroup
variable {x y : G.Point R}

theorem one (B : Subgroup (G.Point K)) (R : Type) [CommRing R] [Algebra K R] :
    InSubgroup B (1 : G.Point R) := by
  intro a ha
  rw [Point.one_eval,(G.mem_m _).mp (vanishIdeal_le B ha),map_zero]

theorem extend (hx : InSubgroup B x) (f : R →ₐ[K] D) : InSubgroup B (Point.extend f x) :=
  fun a ha => by rw [Point.extend_eval,hx a ha,map_zero]

theorem inv (hx : InSubgroup B x) : InSubgroup B x⁻¹ := by
  intro a ha
  rw [Point.inv_eval]
  apply hx
  intro g hg
  rw [← Point.inv_eval]
  exact ha _ (B.inv_mem hg)

theorem mul (hx : InSubgroup B x) (hy : InSubgroup B y) : InSubgroup B (x*y) := by
  intro a ha
  let f := TensorProduct.map x.eval.toLinearMap y.eval.toLinearMap
  have he (t : A ⊗[K] A) :
      productMap x.eval y.eval t = productMap (AlgHom.id K R) (AlgHom.id K R) (f t) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => rw [map_add,map_add,map_add,ht,hs]
    | tmul a b =>
      rw [productMap_apply_tmul,show f = _ from rfl,TensorProduct.map_tmul,productMap_apply_tmul]
      rfl
  rw [Point.mul_eval,he]
  suffices f (G.Δ a) = 0 by rw [this,map_zero]
  apply slice_ext
  intro u
  rw [map_zero]
  have he₁ (t : A ⊗[K] A) : slice u (f t) = y.eval (slice (u.comp x.eval.toLinearMap) t) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => rw [map_add,map_add,map_add,map_add,ht,hs]
    | tmul a b =>
      rw [show f = _ from rfl,TensorProduct.map_tmul,slice_tmul,slice_tmul,map_smul]
      rfl
  rw [he₁]
  apply hy
  intro g hg
  have he₂ (t : A ⊗[K] A) : g.eval (slice (u.comp x.eval.toLinearMap) t) =
      u (x.eval (productMap (AlgHom.id K A) (base A g).eval t)) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => rw [map_add,map_add,map_add,map_add,map_add,ht,hs]
    | tmul a b =>
      rw [slice_tmul,map_smul,productMap_apply_tmul,AlgHom.id_apply]
      change u (x.eval a) • g.eval b = u (x.eval (a * algebraMap K A (g.eval b)))
      rw [mul_comm a,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [he₂,hx, map_zero]
  intro t ht
  change t.eval (G.regularR g a) = 0
  exact (G.regular_right a g t).trans (ha _ (B.mul_mem ht hg))

end InSubgroup
end
end CharTwo.AffineGroup
