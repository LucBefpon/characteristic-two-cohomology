import CharTwo.ScalarTensor

/-!
# Extending the Hopf operations

On a coordinate from A, the new coproduct is the old coproduct
followed by the two scalar-extension inclusions. Coassociativity
and the three remaining identities may therefore be checked on
the original algebra.
-/
namespace CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  (L : Type) [Field L] [Algebra K L]

local notation "ExtA" => (L ⊗[K] A)
local notation "amap" => Algebra.TensorProduct.map
local notation "aassoc" => Algebra.TensorProduct.assoc

def extendComul : ExtA →ₐ[L] ExtA ⊗[L] ExtA :=
  Scalar.extend L ((Scalar.tensor K L A A).comp G.Δ)

def extendCounit : ExtA →ₐ[L] L :=
  Scalar.extend L ((Algebra.ofId K L).comp G.ε)

def extendInv : ExtA →ₐ[L] ExtA :=
  Scalar.extend L (includeRight.comp G.σ)

theorem extendComul_one (a : A) :
    G.extendComul L ((1 : L) ⊗ₜ[K] a) = Scalar.tensor K L A A (G.Δ a) :=
  Scalar.extend_one L _ _

theorem extendCounit_one (a : A) :
    G.extendCounit L ((1 : L) ⊗ₜ[K] a) = algebraMap K L (G.ε a) :=
  Scalar.extend_one L _ _

theorem extendInv_one (a : A) :
    G.extendInv L ((1 : L) ⊗ₜ[K] a) = (1 : L) ⊗ₜ[K] G.σ a :=
  Scalar.extend_one L _ _

theorem extend_coassoc (x : ExtA) :
    aassoc L L L ExtA ExtA ExtA (amap (G.extendComul L) (AlgHom.id L ExtA) (G.extendComul L x)) =
      amap (AlgHom.id L ExtA) (G.extendComul L) (G.extendComul L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c a =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (c • ·)
    rw [G.extendComul_one]
    let F := Scalar.tmap L (includeRight (R := K) (A := L) (B := A)) (Scalar.tensor K L A A)
    calc
      _ = F (aassoc K K K A A A (amap G.Δ (AlgHom.id K A) (G.Δ a))) := by
        generalize G.Δ a = t
        induction t using TensorProduct.inductionOn with
        | add t u ht hu => simp only [map_add,ht,hu]
        | tmul x y =>
          rw [Scalar.tensor_tmul,map_tmul,map_tmul,G.extendComul_one,
            AlgHom.id_apply,AlgHom.id_apply]
          generalize G.Δ x = t
          induction t using TensorProduct.inductionOn with
          | add t u ht hu => simp only [map_add,TensorProduct.add_tmul,ht,hu]
          | tmul u v =>
            simp only [F,Scalar.tensor_tmul,assoc_tmul,Scalar.tmap_tmul,includeRight_apply]
      _ = F (amap (AlgHom.id K A) G.Δ (G.Δ a)) := by rw [G.coassoc]
      _ = _ := by
        generalize G.Δ a = t
        induction t using TensorProduct.inductionOn with
        | add t u ht hu => simp only [map_add,ht,hu]
        | tmul x y =>
          simp only [F,Scalar.tensor_tmul,Scalar.tmap_tmul,includeRight_apply,
            map_tmul,AlgHom.id_apply,G.extendComul_one]

theorem extend_scalar (k : K) :
    algebraMap L ExtA (algebraMap K L k) = (1 : L) ⊗ₜ[K] algebraMap K A k := by
  rw [← IsScalarTower.algebraMap_apply]
  exact (includeRight (R := K) (A := L) (B := A)).commutes k |>.symm

theorem extend_left (x : ExtA) :
    productMap ((Algebra.ofId L ExtA).comp (G.extendCounit L)) (AlgHom.id L ExtA)
      (G.extendComul L x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c a =>
    rw [← Scalar.smul_one,map_smul,map_smul]
    apply congrArg (c • ·)
    rw [G.extendComul_one]
    conv_rhs => rw [← G.counit_left a]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul x y =>
      rw [Scalar.tensor_tmul,productMap_apply_tmul,productMap_apply_tmul,
        AlgHom.comp_apply,G.extendCounit_one,AlgHom.comp_apply]
      change algebraMap L ExtA (algebraMap K L (G.ε x)) * ((1 : L) ⊗ₜ[K] y) =
        (1 : L) ⊗ₜ[K] (algebraMap K A (G.ε x) * y)
      rw [extend_scalar,tmul_mul_tmul,one_mul]

theorem extend_right (x : ExtA) :
    productMap (AlgHom.id L ExtA) ((Algebra.ofId L ExtA).comp (G.extendCounit L))
      (G.extendComul L x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c a =>
    rw [← Scalar.smul_one,map_smul,map_smul]
    apply congrArg (c • ·)
    rw [G.extendComul_one]
    conv_rhs => rw [← G.counit_right a]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul x y =>
      rw [Scalar.tensor_tmul,productMap_apply_tmul,productMap_apply_tmul,
        AlgHom.comp_apply,G.extendCounit_one,AlgHom.comp_apply]
      change ((1 : L) ⊗ₜ[K] x) * algebraMap L ExtA (algebraMap K L (G.ε y)) =
        (1 : L) ⊗ₜ[K] (x * algebraMap K A (G.ε y))
      rw [extend_scalar,tmul_mul_tmul,one_mul]

theorem extend_antipode (x : ExtA) :
    productMap (G.extendInv L) (AlgHom.id L ExtA) (G.extendComul L x) =
      (Algebra.ofId L ExtA) (G.extendCounit L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c a =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (c • ·)
    rw [G.extendComul_one,G.extendCounit_one]
    change _ = algebraMap L ExtA (algebraMap K L (G.ε a))
    rw [extend_scalar,← G.antipode]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul x y =>
      rw [Scalar.tensor_tmul,productMap_apply_tmul,productMap_apply_tmul,
        G.extendInv_one,AlgHom.id_apply,AlgHom.id_apply,tmul_mul_tmul,one_mul]

def extendField : AffineGroup L ExtA where
  Δ := G.extendComul L
  ε := G.extendCounit L
  σ := G.extendInv L
  coassoc := G.extend_coassoc L
  counit_left := G.extend_left L
  counit_right := G.extend_right L
  antipode := G.extend_antipode L

end
end CharTwo.AffineGroup
