import IndBDescent
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
The cover test in the release is exactly faithful flatness in the sense
of preservation and reflection of exact sequences, plus finite presentation.
-/
noncomputable section
namespace IndB
open CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {R S M N L : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup L] [Module R M] [Module R N] [Module R L]

def ExactTest (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Module R M] [Module R N] [Module R L] (f : M →ₗ[R] N) (g : N →ₗ[R] L),
      Function.Exact f g ↔ Function.Exact (f.lTensor S) (g.lTensor S)

theorem preserve (h : Flat R S) {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (he : Function.Exact f g) : Function.Exact (f.lTensor S) (g.lTensor S) := by
  have h' : Function.Exact f g.rangeRestrict := by
    intro x
    rw [←he x]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  have hh := lTensor_exact S h' (fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩)
  have hi := h g.range.subtype g.range.subtype_injective
  have hc : g = g.range.subtype.comp g.rangeRestrict := rfl
  conv_rhs => rw [hc,LinearMap.lTensor_comp]
  exact hh.comp_injective _ hi (map_zero _)

theorem reflect (h : Pure R S) {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (he : Function.Exact (f.lTensor S) (g.lTensor S)) : Function.Exact f g := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (he ((1:S) ⊗ₜ[R] x)).mp (by
      rw [LinearMap.lTensor_tmul,hx,TensorProduct.tmul_zero])
    have hq := congrArg (f.range.mkQ.lTensor S) hy
    rw [←LinearMap.comp_apply,←LinearMap.lTensor_comp,
      (LinearMap.exact_map_mkQ_range f).linearMap_comp_eq_zero,
      LinearMap.lTensor_zero,LinearMap.zero_apply,LinearMap.lTensor_tmul] at hq
    exact (Submodule.Quotient.mk_eq_zero f.range).mp (h (N ⧸ f.range)
      (hq.symm.trans (TensorProduct.tmul_zero _ _).symm))
  rintro ⟨y,rfl⟩
  have hy := he.apply_apply_eq_zero ((1:S) ⊗ₜ[R] y)
  rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul] at hy
  exact h L (hy.trans (TensorProduct.tmul_zero _ _).symm)

theorem ExactTest.injective (h : ExactTest R S) (f : M →ₗ[R] N) :
    Function.Injective f ↔ Function.Injective (f.lTensor S) := by
  have hi := h (0 : R →ₗ[R] M) f
  rwa [LinearMap.lTensor_zero,LinearMap.exact_zero_iff_injective,
    LinearMap.exact_zero_iff_injective] at hi

theorem faithful_iff : Faithful R S ↔ ExactTest R S := by
  refine ⟨fun h _ _ _ _ _ _ _ _ _ f g => ⟨preserve h.flat,reflect h.pure⟩,?_⟩
  intro h
  refine ⟨fun f => (h.injective f).mp,?_⟩
  intro M _ _
  apply (h.injective _).mpr
  let q := (LinearMap.id : (S ⊗[R] M) →ₗ[R] (S ⊗[R] M)).liftBaseChange S
  have hq (x : S ⊗[R] M) :
      q ((TensorProduct.mk R S M 1).lTensor S x) = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul s m =>
      rw [LinearMap.lTensor_tmul,TensorProduct.mk_apply,LinearMap.liftBaseChange_tmul,
        LinearMap.id_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  exact fun x y he => (hq x).symm.trans ((congrArg q he).trans (hq y))

omit [Algebra R S] in
theorem cover_iff {K : Type} [Field K] [Algebra K R] [Algebra K S] (i : R →ₐ[K] S) :
    Cover i ↔ (letI := i.toAlgebra; ExactTest R S) ∧ i.toRingHom.FinitePresentation := by
  let := i.toAlgebra
  exact ⟨fun h => ⟨faithful_iff.mp h.ff,h.presentation⟩,
    fun h => ⟨faithful_iff.mpr h.1,h.2⟩⟩

#print axioms faithful_iff
#print axioms cover_iff
end IndB
