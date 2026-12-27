import Char2AtlasProductField

/-! Tensor coordinates of the generic test of the action in the
specific fraction field used by the atlas. -/
namespace TargetBridge.TensorTest
open CharTwo CharTwo.AffineGroup Char2Atlas Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R A E : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [Field E] [Algebra K E] [IsDomain (E ⊗[K] A)] {G : AffineGroup K A}

local notation "L" => FractionRing (E ⊗[K] A)

def left (K E A : Type) [Field K] [Field E] [Algebra K E] [CommRing A] [Algebra K A] :
    E →ₐ[K] FractionRing (E ⊗[K] A) :=
  (IsScalarTower.toAlgHom K (E ⊗[K] A) _).comp includeLeft

def right (E : Type) [Field E] [Algebra K E] (G : AffineGroup K A) :
    G.Point (FractionRing (E ⊗[K] A)) :=
  ⟨(IsScalarTower.toAlgHom K (E ⊗[K] A) _).comp includeRight⟩

omit [IsDomain (E ⊗[K] A)] in
theorem eval (G : AffineGroup K A) (l : R →ₐ[K] E) (t : R ⊗[K] A) :
    productMap ((left K E A).comp l) (right E G).eval t =
      algebraMap (E ⊗[K] A) L (Algebra.TensorProduct.map l (AlgHom.id K A) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul r a =>
    rw [productMap_apply_tmul, map_tmul, AlgHom.id_apply]
    change algebraMap (E ⊗[K] A) L (includeLeft (S := K) (l r)) *
      algebraMap (E ⊗[K] A) L (includeRight a) = _
    rw [←map_mul,includeLeft_apply,includeRight_apply,tmul_mul_tmul,mul_one,one_mul]

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

def rational (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain (E ⊗[K] A)] :
    E →ₐ[K] FractionRing (E ⊗[K] A) where
  toRingHom := Product.rational X E
  commutes' k := by
    change Product.rational X E (algebraMap K E k) = _
    rw [IsScalarTower.algebraMap_apply K R E,Product.rational_base,AlgHom.commutes]
    exact (IsScalarTower.toAlgHom K (E ⊗[K] A) (FractionRing (E ⊗[K] A))).commutes k

theorem point (X : G.AlgebraAction R) :
    X.point ((left K E A).comp (IsScalarTower.toAlgHom K R E)) (right E G) =
      (rational X E).comp (IsScalarTower.toAlgHom K R E) := by
  apply AlgHom.ext
  intro r
  exact (eval G (IsScalarTower.toAlgHom K R E) (X.ρ r)).trans
    (Product.rational_base (X := X) (E := E) r).symm

#print axioms eval
#print axioms rational
#print axioms point

end
end TargetBridge.TensorTest
