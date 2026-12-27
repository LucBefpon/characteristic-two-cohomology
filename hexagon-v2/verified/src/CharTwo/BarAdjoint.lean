import CharTwo.AdicLinearAction
import CharTwo.BarRelativeDiagonal

/-!
# The universal adjoint matrix of the first-kernel distribution algebra

For an augmentation distribution x, slicing the argument of the
conjugation coaction by x produces an A-valued distribution. This is
the generic conjugate of x. It acts on the first kernel, not just on
its tangent space, and preserves distribution products.
-/

namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    (G : AffineGroup K A)

/-- Evaluate an augmentation distribution on a regular function. -/
def barLin (x : G.Aug) : A →ₗ[K] K := x.val.lin.comp G.π.toLinearMap

theorem barLin_apply (x : G.Aug) (a : A) : G.barLin x a = G.evalAug a x := rfl

theorem barLin_mul (x y : G.Aug) :
    G.barLin (x*y) = G.conv (G.barLin x) (G.barLin y) :=
  congrArg Dual.lin (map_mul G.firstInclusion.dual x.val y.val)

/-- The conjugate of the given distribution by the universal point. -/
def barAdj (x : G.Aug) : A →ₗ[K] A :=
  (CharTwo.slice (G.barLin x)).comp G.conjugation.ρ.toLinearMap

theorem barAdj_eq (x : G.Aug) :
    G.barAdj x = G.adj G.generic ((Algebra.ofId K A).toLinearMap.comp (G.barLin x)) := by
  let f := (Algebra.TensorProduct.lid K A).toAlgHom
  have h : G.conjugation.ρ.toLinearMap =
      G.adj (G.input A) (G.leftPoint (AlgHom.id K A)).eval.toLinearMap := by
    unfold conjugation conjugationMap
    rw [Point.mul_lin, Point.mul_lin]
    rfl
  have hi : Point.extend f (G.input K) = G.generic := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change Algebra.TensorProduct.lid K A ((1 : K) ⊗ₜ[K] a) = a
    rw [lid_tmul, one_smul]
  have he : f.toLinearMap.comp
      (((G.barLin x).rTensor A).comp (G.leftPoint (AlgHom.id K A)).eval.toLinearMap) =
      (Algebra.ofId K A).toLinearMap.comp (G.barLin x) := by
    apply LinearMap.ext
    intro a
    change Algebra.TensorProduct.lid K A ((G.barLin x).rTensor A (a ⊗ₜ[K] (1:A))) =
      algebraMap K A (G.barLin x a)
    rw [LinearMap.rTensor_tmul, lid_tmul, Algebra.smul_def, mul_one]
  change f.toLinearMap.comp (((G.barLin x).rTensor A).comp G.conjugation.ρ.toLinearMap) = _
  rw [h, G.rTensor_adj, G.adj_extend, hi, he]

theorem barAdj_mul (x y : G.Aug) :
    G.barAdj (x*y) = G.conv (G.barAdj x) (G.barAdj y) := by
  rw [barAdj_eq, barAdj_eq, barAdj_eq, barLin_mul, conv_extend, adj_product]

theorem barAdj_add (x y : G.Aug) :
    G.barAdj (x+y) = G.barAdj x + G.barAdj y := by
  apply LinearMap.ext
  intro a
  change CharTwo.slice (G.barLin x + G.barLin y) (G.conjugation.ρ a) =
    CharTwo.slice (G.barLin x) (G.conjugation.ρ a) + CharTwo.slice (G.barLin y) (G.conjugation.ρ a)
  generalize G.conjugation.ρ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht, add_add_add_comm]
  | tmul a b => rw [slice_tmul, slice_tmul, slice_tmul, LinearMap.add_apply, add_smul]

theorem barAdj_smul (c : K) (x : G.Aug) :
    G.barAdj (c • x) = c • G.barAdj x := by
  apply LinearMap.ext
  intro a
  change CharTwo.slice (c • G.barLin x) (G.conjugation.ρ a) =
    c • CharTwo.slice (G.barLin x) (G.conjugation.ρ a)
  generalize G.conjugation.ρ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, hs, ht, map_add, smul_add]
  | tmul a b => rw [slice_tmul, slice_tmul, LinearMap.smul_apply, smul_eq_mul, mul_smul]

/-- Universal conjugation preserves the first-kernel equations. -/
theorem bar_first :
    G.firstIdeal ≤ RingHom.ker
      ((Algebra.TensorProduct.map G.π (AlgHom.id K A)).comp G.conjugation.ρ) := by
  let B := G.First ⊗[K] A
  let x : G.Point B := G.leftPoint G.π
  let g : G.Point B := G.input G.First
  have hx : G.InFirst x := by
    apply (G.inFirst_iff _).mpr
    intro a ha
    change (includeLeft : G.First →ₐ[K] B) (G.π a) = 0
    rw [(G.π_eq_zero a).mpr ha, map_zero]
  have he : g⁻¹ * x * g ∈ G.firstSubgroup B := by
    simpa only [inv_inv] using
      (Subgroup.Normal.conj_mem (H := G.firstSubgroup B) x hx g⁻¹)
  have hp : (Algebra.TensorProduct.map G.π (AlgHom.id K A)).comp G.conjugation.ρ =
      (g⁻¹ * x * g).eval := by
    rw [← G.conjugation_point x.eval g]
    apply AlgHom.ext
    intro a
    rw [AlgHom.comp_apply, AlgebraAction.point_def]
    generalize G.conjugation.ρ a = t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add, hs, ht, map_add]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, productMap_apply_tmul]
      change G.π a ⊗ₜ[K] b = (G.π a ⊗ₜ[K] (1:A)) * ((1:G.First) ⊗ₜ[K] b)
      rw [tmul_mul_tmul, mul_one, one_mul]
  rw [hp]
  exact (G.inFirst_iff _).mp he

def barFirstMap : G.First →ₐ[K] G.First ⊗[K] A :=
  Ideal.Quotient.liftₐ G.firstIdeal
    ((Algebra.TensorProduct.map G.π (AlgHom.id K A)).comp G.conjugation.ρ) G.bar_first

theorem barFirstMap_π (a : A) :
    G.barFirstMap (G.π a) = G.π.toLinearMap.rTensor A (G.conjugation.ρ a) := rfl

theorem barAdj_slice (u : A →ₗ[K] K) (x : G.Aug) :
    ∃ y : G.Aug, ∀ a, u (G.barAdj x a) = G.evalAug a y := by
  let L := u.comp ((CharTwo.slice x.val.lin).comp G.barFirstMap.toLinearMap)
  have hz : L 1 = 0 := by
    change u (CharTwo.slice x.val.lin (G.barFirstMap 1)) = 0
    rw [map_one]
    change u (CharTwo.slice x.val.lin ((1:G.First) ⊗ₜ[K] (1:A))) = 0
    rw [slice_tmul, show x.val.lin 1 = 0 from x.property, zero_smul, map_zero]
  refine ⟨⟨Dual.ofLin G.firstGroup L, hz⟩, ?_⟩
  intro a
  change u (CharTwo.slice (G.barLin x) (G.conjugation.ρ a)) =
    u (CharTwo.slice x.val.lin (G.barFirstMap (G.π a)))
  rw [barFirstMap_π, CharTwo.slice_map]
  rfl

end
end CharTwo.AffineGroup
