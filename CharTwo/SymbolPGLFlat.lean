import CharTwo.SymbolPGLProjective

/-!
# Faithful flatness on modules

Direct tensor criterion for a split, finite projective cover. The argument
uses every module homomorphism over the base, with no finiteness assumption.
-/
namespace CharTwo.PGL2
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace Frame
variable {R U M N : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def extract (d : U →ₗ[R] R) : U ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp (d.rTensor M)

theorem extract_tmul (d : U →ₗ[R] R) (z : U) (m : M) :
    extract d (z ⊗ₜ[R] m) = d z • m := by
  rw [extract,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_coe,TensorProduct.lid_tmul]

theorem extract_natural (d : U →ₗ[R] R) (f : M →ₗ[R] N) (z : U ⊗[R] M) :
    f (extract d z) = extract d (f.lTensor U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul z m => rw [extract_tmul,map_smul,LinearMap.lTensor_tmul,extract_tmul]
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,map_add]

theorem split_injective {u : U} {d : U →ₗ[R] R} (h : d u = 1) :
    Function.Injective (fun m : M => u ⊗ₜ[R] m) := by
  intro x y he
  have e := congrArg (extract d) he
  rwa [extract_tmul,extract_tmul,h,one_smul,one_smul] at e

variable {ι : Type} [Fintype ι] (v : ι → U) (d : ι → U →ₗ[R] R)
    (h : ∀ z, ∑ i, d i z • v i = z)

include h in
theorem expansion (z : U ⊗[R] M) : ∑ i, v i ⊗ₜ[R] extract (d i) z = z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,hz,hw]
  | tmul z m =>
    simp only [extract_tmul,←TensorProduct.smul_tmul,←TensorProduct.sum_tmul,h]

include h in
theorem flat (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective (f.lTensor U) := by
  intro z w e
  have he (i : ι) : extract (d i) z = extract (d i) w := by
    apply hf
    rw [extract_natural,extract_natural,e]
  exact (expansion v d h z).symm.trans
    ((Finset.sum_congr rfl fun i _ => congrArg (fun y => v i ⊗ₜ[R] y) (he i)).trans
      (expansion v d h w))

include h in
theorem faithful {u : U} {p : U →ₗ[R] R} (hp : p u = 1) (f : M →ₗ[R] N) :
    Function.Injective (f.lTensor U) ↔ Function.Injective f := by
  refine ⟨fun hf x y he => split_injective hp (hf ?_),flat v d h _⟩
  rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,he]

end Frame

variable (K : Type) [Field K] [CharP K 2]

/-- Tensoring by the coordinate algebra of SL₂ preserves and reflects
monomorphisms, i.e. the central morphism is faithfully flat. -/
theorem faithfully_flat {M N : Type} [AddCommGroup M] [Module (B K) M]
    [AddCommGroup N] [Module (B K) N] (f : M →ₗ[B K] N) :
    Function.Injective (f.lTensor (A K)) ↔ Function.Injective f :=
  Frame.faithful (elt K) (coeff K) (dual_frame K) (project_one K) f

end
end CharTwo.PGL2
