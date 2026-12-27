import CharTwo.SymbolAdjunctionMaps

/-!
# Characters and contragredient matrix coefficients on all test rings

The inverse in the argument of a matrix coefficient gives equivariance
for left translation. Right translation by the inverse then uses the
character itself, with no negation of the weight.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B M S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {D : AffineGroup K B}

theorem NaturalCharacter.line_test (χ : D.NaturalCharacter) (b : D.Point S)
    (x : S ⊗[K] K) :
    TensorProduct.rid K S (χ.line.onTest S b x) =
      (χ.hom S b : S) * TensorProduct.rid K S x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add]
  | tmul s c =>
    rw [Representation.onTest_tmul,χ.evaluate]
    change TensorProduct.rid K S (s • (b.eval χ.coordinate ⊗ₜ[K] c)) = _
    rw [TensorProduct.smul_tmul',TensorProduct.rid_tmul,TensorProduct.rid_tmul,
      smul_eq_mul,mul_comm s,mul_smul_comm]

namespace Representation

def scalar (S : Type) [CommRing S] [Algebra K S] (l : M →ₗ[K] K) :
    S ⊗[K] M →ₗ[S] S := LinearMap.liftBaseChange S ((Algebra.linearMap K S).comp l)

theorem scalar_tmul (l : M →ₗ[K] K) (s : S) (x : M) :
    scalar S l (s ⊗ₜ[K] x) = l x • s := by
  rw [scalar,LinearMap.liftBaseChange_tmul,LinearMap.comp_apply,Algebra.linearMap_apply,
    smul_eq_mul,mul_comm,Algebra.smul_def]

theorem scalar_rid (l : M →ₗ[K] K) (x : S ⊗[K] M) :
    TensorProduct.rid K S (l.baseChange S x) = scalar S l x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul s x => rw [LinearMap.baseChange_tmul,TensorProduct.rid_tmul,scalar_tmul]

variable (V : G.Representation M) (j : D.Hom G) (χ : D.NaturalCharacter)

theorem line_iff (l : M →ₗ[K] K) :
    l ∈ (V.pullAlong j).homSpace χ.line ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (b : D.Point S) (x : S ⊗[K] M),
      scalar S l (V.onTest S (j.point b) x) = (χ.hom S b : S) * scalar S l x := by
  rw [homSpace_test]
  constructor
  · intro h S _ _ b x
    rw [←V.pull_test j b,←scalar_rid,←h S,χ.line_test,scalar_rid]
  intro h S _ _ b x
  apply (TensorProduct.rid K S).injective
  rw [χ.line_test,scalar_rid,scalar_rid,V.pull_test,h S]

theorem coeff_test (l : M →ₗ[K] K) (g : G.Point S) (x : M) :
    g.eval (V.coeff l x) = scalar S l (V.onTest S g (1 ⊗ₜ[K] x)) := by
  rw [onTest_tmul,one_smul,coeff,LinearMap.comp_apply]
  generalize V.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => rw [map_add,map_add,map_add,map_add,ht,hu]
  | tmul m a => rw [slice_tmul,map_smul,specialize_tmul,scalar_tmul]; rfl

def inverseCoeff (l : M →ₗ[K] K) : M →ₗ[K] A := G.σ.toLinearMap.comp (V.coeff l)

theorem inverseCoeff_test (l : M →ₗ[K] K) (g : G.Point S) (x : S ⊗[K] M) :
    LinearMap.liftBaseChange S g.eval.toLinearMap ((V.inverseCoeff l).baseChange S x) =
      scalar S l (V.onTest S g⁻¹ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul s x =>
    rw [LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul]
    change s • g.eval (G.σ (V.coeff l x)) = _
    rw [←Point.inv_eval,coeff_test,onTest_tmul,onTest_tmul,one_smul,map_smul]

theorem inverseCoeff_ground (l : M →ₗ[K] K) (g : G.Point K) (x : M) :
    g.eval (V.inverseCoeff l x) = l (V.onPoints g⁻¹ x) := by
  change g.eval (G.σ (V.coeff l x)) = _
  rw [←Point.inv_eval]
  exact V.coeff_eval l (G.pointDual g⁻¹) x

theorem inverseCoeff_right (l : (V.pullAlong j).homSpace χ.line) (x : M)
    (g : G.Point S) (b : D.Point S) :
    (g*(j.point b)⁻¹).eval (V.inverseCoeff l.val x) =
      (χ.hom S b : S) * g.eval (V.inverseCoeff l.val x) := by
  change (g*(j.point b)⁻¹).eval (G.σ (V.coeff l.val x)) =
    _ * g.eval (G.σ (V.coeff l.val x))
  rw [←Point.inv_eval,←Point.inv_eval,coeff_test,coeff_test,mul_inv_rev,inv_inv,
    map_mul,mul_apply_eq_comp,(V.line_iff j χ _).mp l.property S]

end Representation
end
end CharTwo.AffineGroup
