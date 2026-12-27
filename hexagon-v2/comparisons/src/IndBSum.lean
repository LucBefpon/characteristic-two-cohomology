import IndBGraded
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
The algebra isomorphism from the actual section sum in Theorem B.
The same map works over all K-algebras, on the entire external sum.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
open scoped DirectSum TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A S : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)
  (R : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def sumLinear : (R ⊗[K] d.SectionSum) ≃ₗ[R] SectionAlgebra d red R :=
  (TensorProduct.directSumRight K R R d.cartanFamily.coefficient).trans
    (DirectSum.congrLinearEquiv (N := fun i => R ⊗[K] d.cartanFamily.coefficient i)
      (P := Piece d red R) (fun i => over d red i.val R))

theorem sum_entry (i : d.Λ) (r : R) (x : d.nabla i.val) :
    sumLinear d red R (r ⊗ₜ[K] (d.sectionEntry i x)) =
      entry d red R i (over d red i.val R (r ⊗ₜ[K] x)) := by
  unfold sumLinear Flag.Data.sectionEntry
  erw [LinearEquiv.trans_apply,TensorProduct.directSumRight_tmul_lof,
    DirectSum.coe_congrLinearEquiv,DirectSum.lmap_lof]
  rfl

theorem sum_one : sumLinear d red R 1 = 1 := by
  change sumLinear d red R ((1:R) ⊗ₜ[K] (1 : d.SectionSum)) = _
  rw [←d.section_one,sum_entry,←entry_one]
  apply congrArg (entry d red R 0)
  apply H0.ext
  intro S _ _ f g
  change (over d red 0 R ((1:R) ⊗ₜ[K] _)).value f g = _
  rw [←extend_ground,ground_unit,H0.restrict_value,unit_value,unit_value]

private theorem sum_basic_mul (i j : d.Λ) (r s : R) (x : d.nabla i.val) (y : d.nabla j.val) :
    sumLinear d red R ((r ⊗ₜ[K] d.sectionEntry i x) * (s ⊗ₜ[K] d.sectionEntry j y)) =
      sumLinear d red R (r ⊗ₜ[K] d.sectionEntry i x) *
        sumLinear d red R (s ⊗ₜ[K] d.sectionEntry j y) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul,d.section_mul,sum_entry,sum_entry,sum_entry,entry_mul]
  exact congrArg (entry d red R (i+j)) (over_product_tmul d red i.val j.val r s x y)

private theorem sum_pure_mul (r s : R) (x y : d.SectionSum) :
    sumLinear d red R ((r ⊗ₜ[K] x) * (s ⊗ₜ[K] y)) =
      sumLinear d red R (r ⊗ₜ[K] x) * sumLinear d red R (s ⊗ₜ[K] y) := by
  induction x using DirectSum.induction_on with
  | zero => rw [TensorProduct.tmul_zero,zero_mul,map_zero,zero_mul]
  | add a b ha hb => rw [TensorProduct.tmul_add,add_mul,map_add,map_add,add_mul,ha,hb]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero,mul_zero,map_zero,mul_zero]
    | add c e hc he => rw [TensorProduct.tmul_add,mul_add,map_add,map_add,mul_add,hc,he]
    | of j b => exact sum_basic_mul d red R i j r s a b

theorem sum_mul (x y : R ⊗[K] d.SectionSum) :
    sumLinear d red R (x*y) = sumLinear d red R x * sumLinear d red R y := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul,map_add,map_add,add_mul,hx,hy]
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [mul_add,map_add,map_add,mul_add,hy,hz]
    | tmul s y => exact sum_pure_mul d red R r s x y

def overSum : (R ⊗[K] d.SectionSum) ≃ₐ[R] SectionAlgebra d red R :=
  AlgEquiv.ofLinearEquiv (sumLinear d red R) (sum_one d red R) (sum_mul d red R)

theorem overSum_tmul (r : R) (x : d.SectionSum) (i : d.Λ) :
    overSum d red R (r ⊗ₜ[K] x) i = over d red i.val R (r ⊗ₜ[K] x i) := by
  change over d red i.val R (TensorProduct.directSumRight K R R d.cartanFamily.coefficient
    (r ⊗ₜ[K] x) i) = _
  rw [TensorProduct.directSumRight_tmul]
  rfl

theorem overSum_apply (x : R ⊗[K] d.SectionSum) (i : d.Λ) :
    overSum d red R x i = over d red i.val R
      ((DirectSum.component K d.Λ d.cartanFamily.coefficient i).baseChange R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [overSum_tmul,LinearMap.baseChange_tmul]
    rfl
  | add x y hx hy =>
    erw [map_add,map_add,map_add,←hx,←hy]
    rfl

omit [IsAlgClosed K] [CharP K 2] in
theorem change_component {M V : Type} [AddCommGroup M] [AddCommGroup V]
    [Module K M] [Module K V] (l : M →ₗ[K] V) (f : R →ₐ[K] S) (x : R ⊗[K] M) :
    TensorProduct.map f.toLinearMap LinearMap.id (l.baseChange R x) =
      l.baseChange S (TensorProduct.map f.toLinearMap LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rw [LinearMap.baseChange_tmul,TensorProduct.map_tmul,
      TensorProduct.map_tmul,LinearMap.baseChange_tmul]; rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem overSum_natural (f : R →ₐ[K] S) (x : R ⊗[K] d.SectionSum) (i : d.Λ) :
    (overSum d red R x i).restrict f =
      overSum d red S (TensorProduct.map f.toLinearMap LinearMap.id x) i := by
  rw [overSum_apply,overSum_apply]
  let c : d.SectionSum →ₗ[K] d.nabla i.val :=
    DirectSum.component K d.Λ d.cartanFamily.coefficient i
  exact (over_natural d red i.val f (c.baseChange R x)).trans
    (congrArg (over d red i.val S) (change_component R c f x))

def groundSum : d.SectionSum ≃ₐ[K] SectionAlgebra d red K :=
  (Algebra.TensorProduct.lid K d.SectionSum).symm.trans (overSum d red K)

theorem groundSum_apply (x : d.SectionSum) (i : d.Λ) :
    groundSum d red x i = ground d red i.val (x i) :=
  overSum_tmul d red K 1 x i

theorem groundSum_entry (i : d.Λ) (x : d.nabla i.val) :
    groundSum d red (d.sectionEntry i x) = entry d red K i (ground d red i.val x) :=
  sum_entry d red K i 1 x

theorem groundSum_inverse_entry (i : d.Λ) (x : Piece d red K i) :
    (groundSum d red).symm (entry d red K i x) =
      d.sectionEntry i ((ground d red i.val).symm x) := by
  apply (groundSum d red).injective
  rw [AlgEquiv.apply_symm_apply,groundSum_entry,LinearEquiv.apply_symm_apply]

#print axioms overSum
#print axioms overSum_apply
#print axioms overSum_natural
#print axioms groundSum
end IndB.Borel
