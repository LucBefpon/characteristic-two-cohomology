import CharTwo.ScalarHopf
import CharTwo.Reductive

/-!
# The group of points after extension of the field

Restriction to the original coordinates is a multiplicative
equivalence over every test algebra, natural in that algebra.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L]

theorem extendField_Δ (a : A) :
    (G.extendField L).Δ ((1 : L) ⊗ₜ[K] a) = Scalar.tensor K L A A (G.Δ a) :=
  G.extendComul_one L a

theorem extendField_ε (a : A) :
    (G.extendField L).ε ((1 : L) ⊗ₜ[K] a) = algebraMap K L (G.ε a) :=
  G.extendCounit_one L a

theorem extendField_σ (a : A) :
    (G.extendField L).σ ((1 : L) ⊗ₜ[K] a) = (1 : L) ⊗ₜ[K] G.σ a :=
  G.extendInv_one L a

theorem extendField_ε_tmul (c : L) (a : A) :
    (G.extendField L).ε (c ⊗ₜ[K] a) = c * algebraMap K L (G.ε a) := by
  rw [← Scalar.smul_one,map_smul,G.extendField_ε,smul_eq_mul]

theorem extendField_σ_tmul (c : L) (a : A) :
    (G.extendField L).σ (c ⊗ₜ[K] a) = c ⊗ₜ[K] G.σ a := by
  rw [← Scalar.smul_one,map_smul,G.extendField_σ,Scalar.smul_one]

variable (R : Type) [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]

def restrictPoint : (G.extendField L).Point R ≃* G.Point R where
  toFun x := ⟨Scalar.restrict L x.eval⟩
  invFun x := ⟨Scalar.extend L x.eval⟩
  left_inv x := Point.ext ((Scalar.along L).apply_symm_apply x.eval)
  right_inv x := Point.ext ((Scalar.along L).symm_apply_apply x.eval)
  map_mul' x y := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change (x*y).eval ((1 : L) ⊗ₜ[K] a) =
      Algebra.TensorProduct.productMap (Scalar.restrict L x.eval) (Scalar.restrict L y.eval) (G.Δ a)
    rw [Point.mul_eval,G.extendField_Δ,Scalar.tensor_product]

theorem restrictPoint_eval (x : (G.extendField L).Point R) (a : A) :
    (G.restrictPoint L R x).eval a = x.eval ((1 : L) ⊗ₜ[K] a) := rfl

theorem restrictPoint_symm_eval (x : G.Point R) (c : L) (a : A) :
    ((G.restrictPoint L R).symm x).eval (c ⊗ₜ[K] a) = algebraMap L R c * x.eval a :=
  Scalar.extend_tmul L _ _ _

theorem restrictPoint_symm_one (x : G.Point R) (a : A) :
    ((G.restrictPoint L R).symm x).eval ((1 : L) ⊗ₜ[K] a) = x.eval a :=
  Scalar.extend_one L _ _

variable {R} {S : Type} [CommRing S] [Algebra L S] [Algebra K S] [IsScalarTower K L S]

theorem restrictPoint_natural (f : R →ₐ[L] S) (x : (G.extendField L).Point R) :
    G.restrictPoint L S (Point.extend f x) =
      Point.extend (f.restrictScalars K) (G.restrictPoint L R x) := rfl

end
end CharTwo.AffineGroup
