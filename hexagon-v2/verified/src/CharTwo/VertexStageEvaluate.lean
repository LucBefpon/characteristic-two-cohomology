import CharTwo.VertexStageRegular

/-!
# Scalar extension of a finite-dimensional dual

An element of S ⊗ V* is exactly an S-valued linear functional on V.
The comparison commutes with every pullback of linear functionals.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open scoped TensorProduct
set_option autoImplicit false
universe v
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {S : Type v} [CommRing S] [Algebra K S]

def extend (S : Type v) [CommRing S] [Algebra K S] :
    S ⊗[K] Module.Dual K M →ₗ[S] (M →ₗ[K] S) :=
  LinearMap.liftBaseChange S {
    toFun f := (Algebra.ofId K S).toLinearMap.comp f
    map_add' f g := LinearMap.ext fun x => map_add (algebraMap K S) (f x) (g x)
    map_smul' c f := LinearMap.ext fun x => map_smul (Algebra.ofId K S).toLinearMap c (f x) }

theorem extend_tmul (s : S) (f : Module.Dual K M) (x : M) :
    extend S (s ⊗ₜ[K] f) x = f x • s := by
  rw [extend,LinearMap.liftBaseChange_tmul,LinearMap.smul_apply,smul_eq_mul,
    Algebra.smul_def,mul_comm]
  rfl

theorem extend_pull (f : M →ₗ[K] N) (u : S ⊗[K] Module.Dual K N) (x : M) :
    extend S (f.dualMap.baseChange S u) x = extend S u (f x) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul s w => rw [LinearMap.baseChange_tmul,extend_tmul,extend_tmul,LinearMap.dualMap_apply]

variable [Module.Finite K M]

theorem extend_bijective (S : Type v) [CommRing S] [Algebra K S] :
    Function.Bijective (extend (K := K) (M := M) S) := by
  let b := Module.finBasis K M
  let t (f : M →ₗ[K] S) : S ⊗[K] Module.Dual K M := ∑ i, f (b i) ⊗ₜ[K] b.coord i
  have hr (f : M →ₗ[K] S) : extend S (t f) = f := by
    apply LinearMap.ext
    intro x
    have he := congrArg f (b.sum_repr x)
    simp only [map_sum,map_smul] at he
    simpa only [t,map_sum,LinearMap.sum_apply,extend_tmul,Module.Basis.coord_apply] using he
  have hl (u : S ⊗[K] Module.Dual K M) : t (extend S u) = u := by
    induction u using TensorProduct.inductionOn with
    | add a c ha hc =>
      simp only [t,map_add,LinearMap.add_apply,TensorProduct.add_tmul,Finset.sum_add_distrib] at *
      rw [ha,hc]
    | tmul s f =>
      have hf : ∑ i, f (b i) • b.coord i = f := by
        apply LinearMap.ext
        intro x
        have e := congrArg f (b.sum_repr x)
        rw [LinearMap.sum_apply]
        simp only [map_sum,map_smul,smul_eq_mul] at e
        refine (Finset.sum_congr rfl fun i _ => ?_).trans e
        rw [LinearMap.smul_apply,Module.Basis.coord_apply,smul_eq_mul,mul_comm]
      simp only [t,extend_tmul,TensorProduct.smul_tmul,←TensorProduct.tmul_sum,hf]
  exact ⟨Function.LeftInverse.injective hl,Function.RightInverse.surjective hr⟩

end
end CharTwo.Canonical.Stage
