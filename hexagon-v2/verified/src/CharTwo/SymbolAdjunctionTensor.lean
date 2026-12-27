import CharTwo.SymbolAdjunctionMaps

/-!
# Tensor products of rational modules for the Cartan pairing

The coaction multiplies the two coefficient functions. Density is used
only to check coassociativity by evaluating the two group variables
independently. There is no dimension restriction on either module.
-/
namespace CharTwo.AffineGroup.Representation
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false
variable {K A M N P Q : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    {G : AffineGroup K A}

def pairTensor : ((M ⊗[K] A) ⊗[K] (N ⊗[K] A)) →ₗ[K] (M ⊗[K] N) ⊗[K] A :=
  (TensorProduct.map LinearMap.id (LinearMap.mul' K A)).comp
    (TensorProduct.tensorTensorTensorComm K M A N A).toLinearMap

theorem pairTensor_slice (g : G.Point K) (s : M ⊗[K] A) (t : N ⊗[K] A) :
    Bar.FiniteGroup.slice g.eval.toLinearMap (pairTensor (s ⊗ₜ[K] t)) =
      Bar.FiniteGroup.slice g.eval.toLinearMap s ⊗ₜ[K] Bar.FiniteGroup.slice g.eval.toLinearMap t := by
  induction s using TensorProduct.inductionOn with
  | add s u hs hu => simp only [TensorProduct.add_tmul,map_add,hs,hu]
  | tmul m a =>
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [TensorProduct.tmul_add,map_add,ht,hu]
    | tmul n b =>
      change Bar.FiniteGroup.slice g.eval.toLinearMap ((m ⊗ₜ[K] n) ⊗ₜ[K] (a*b)) = _
      rw [slice_simple,slice_simple,slice_simple,AlgHom.toLinearMap_apply,map_mul,
        ←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]
      rfl

variable (V : G.Representation M) (W : G.Representation N)

def tensorCoact : M ⊗[K] N →ₗ[K] (M ⊗[K] N) ⊗[K] A :=
  pairTensor.comp (TensorProduct.map V.coact W.coact)

theorem tensorCoact_slice (g : G.Point K) (x : M) (y : N) :
    Bar.FiniteGroup.slice g.eval.toLinearMap (V.tensorCoact W (x ⊗ₜ[K] y)) =
      V.onPoints g x ⊗ₜ[K] W.onPoints g y := by
  rw [tensorCoact,LinearMap.comp_apply,TensorProduct.map_tmul,pairTensor_slice]
  rfl

variable (hd : G.separating)

def tensor : G.Representation (M ⊗[K] N) where
  coact := V.tensorCoact W
  counit := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul x y =>
      change Bar.FiniteGroup.slice (1 : G.Point K).eval.toLinearMap _ = _
      rw [tensorCoact_slice,map_one,map_one,one_apply_eq_self,one_apply_eq_self]
  coassoc := by
    intro z
    apply hd.tensor
    intro h
    apply hd.tensor
    intro g
    rw [Bar.FiniteGroup.slice_map]
    refine Eq.trans ?_ (slice_coproduct G (G.pointDual g) (G.pointDual h)
      (V.tensorCoact W z)).symm
    rw [←map_mul]
    change _ = Bar.FiniteGroup.slice (g*h).eval.toLinearMap (V.tensorCoact W z)
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [tensorCoact_slice,tensorCoact_slice,tensorCoact_slice,map_mul,map_mul,
        mul_apply_eq_comp,mul_apply_eq_comp]

theorem tensor_points (g : G.Point K) (x : M) (y : N) :
    (V.tensor W hd).onPoints g (x ⊗ₜ[K] y) = V.onPoints g x ⊗ₜ[K] W.onPoints g y :=
  V.tensorCoact_slice W g x y

namespace HomSpace

variable {V W} {Y : G.Representation P} {Z : G.Representation Q}

def tensor (f : V.homSpace Y) (k : W.homSpace Z) :
    (V.tensor W hd).homSpace (Y.tensor Z hd) := by
  refine ⟨TensorProduct.map f.val k.val,(intertwines_points hd _ _ _).mpr ?_⟩
  intro g x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [TensorProduct.map_tmul,tensor_points,tensor_points,TensorProduct.map_tmul,
      (intertwines_points hd _ _ _).mp f.property,(intertwines_points hd _ _ _).mp k.property]

end HomSpace

end
end CharTwo.AffineGroup.Representation
