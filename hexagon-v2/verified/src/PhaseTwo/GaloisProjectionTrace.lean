import PhaseTwo.GaloisProjectionSubmodule
import Mathlib.RingTheory.Trace.Basic

/-! # Effective descent of arbitrary Galois-stable subspaces via the trace pairing -/

namespace PhaseTwo.GaloisProjection
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K E M N : Type} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable [FiniteDimensional K E] [IsGalois K E]


/-- The original vectors whose scalar extensions belong to U. -/
def underlying (U : Submodule E (E ⊗[K] M)) : Submodule K M :=
  (U.restrictScalars K).comap (TensorProduct.mk K E M (1:E))

omit [FiniteDimensional K E] [IsGalois K E] in
theorem mem_underlying (U : Submodule E (E ⊗[K] M)) (x : M) :
    x ∈ underlying U ↔ (1:E) ⊗ₜ[K] x ∈ U := Iff.rfl

omit [FiniteDimensional K E] [IsGalois K E] in
theorem underlying_base (E : Type) [Field E] [Algebra K E] (P : Submodule K M) :
    underlying (P.baseChange E) = P :=
  Submodule.ext fun x => one_mem E P x

theorem trace_vector (x : E ⊗[K] M) :
    (1:E) ⊗ₜ[K] CharTwo.slice (Algebra.trace K E) x =
      ∑ σ : E ≃ₐ[K] E, σ.toLinearMap.rTensor M x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,TensorProduct.tmul_add,hx,hy]
    simp only [map_add,Finset.sum_add_distrib]
  | tmul c y =>
    rw [slice_tmul,← TensorProduct.smul_tmul,← Algebra.algebraMap_eq_smul_one,
      trace_eq_sum_automorphisms,TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun σ _ => by rw [LinearMap.rTensor_tmul]; rfl

theorem slice_trace (u : E →ₗ[K] K) :
    ∃ a : E, ∀ x : E ⊗[K] M,
      CharTwo.slice u x = CharTwo.slice (Algebra.trace K E) (a • x) := by
  obtain ⟨a,ha⟩ := ((Algebra.traceForm K E).toDual
    (traceForm_nondegenerate K E)).surjective u
  have hu (c : E) : u c = Algebra.trace K E (a*c) :=
    (LinearMap.congr_fun ha c).symm
  refine ⟨a,fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,smul_add,map_add,hx,hy]
  | tmul c y => rw [TensorProduct.smul_tmul',smul_eq_mul,slice_tmul,slice_tmul,hu]

theorem stable_base (U : Submodule E (E ⊗[K] M))
    (h : ∀ (σ : E ≃ₐ[K] E) x, x ∈ U → σ.toLinearMap.rTensor M x ∈ U) :
    (underlying U).baseChange E = U := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨s,hs⟩ := expansion x
    rw [← hs]
    refine Submodule.sum_mem _ fun j _ => ?_
    let b := Module.Basis.ofVectorSpace K E
    have hb := (mem_underlying U _).mp ((submodule_iff _ _).mp hx (b.coord j))
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using U.smul_mem (b j) hb
  intro x hx
  apply (submodule_iff _ _).mpr
  intro u
  obtain ⟨a,ha⟩ := slice_trace (M := M) u
  rw [mem_underlying,ha,trace_vector]
  exact Submodule.sum_mem _ fun σ _ => h _ _ (U.smul_mem _ hx)
end
end PhaseTwo.GaloisProjection
