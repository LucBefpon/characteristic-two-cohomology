import PhaseTwo.GaloisVectorExtend
import PhaseTwo.GaloisProjectionTrace

/-! # Trace recovery of all coordinates over the label field -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction
variable [FiniteDimensional K E] [IsGalois K E]

theorem trace_coordinate (i : I) (u : E →ₗ[s.field i] s.field i) :
    ∃ a : E, ∀ x : E ⊗[s.field i] s.fixedSpace i,
      (CharTwo.slice u x).val =
        ∑ τ : E ≃ₐ[s.field i] E, permute (τ.restrictScalars K) (a • s.extendFixed i x) := by
  obtain ⟨a,ha⟩ := GaloisProjection.slice_trace (M := ↥(s.fixedSpace i)) u
  refine ⟨a,fun x => ?_⟩
  have he := congrArg (s.extendFixed i) (GaloisProjection.trace_vector (a • x))
  rw [s.extendFixed_tmul,one_smul,map_sum] at he
  rw [ha,he]
  exact Finset.sum_congr rfl fun τ _ => by rw [s.extendFixed_permute,map_smul]

theorem extendFixed_injective (i : I) : Function.Injective (s.extendFixed i) := by
  intro x y h
  apply CharTwo.slice_ext
  intro u
  obtain ⟨a,ha⟩ := s.trace_coordinate i u
  exact Subtype.ext (by rw [ha,ha,h])

/-- Effective descent over the intermediate field, without finiteness on the summand. -/
def extendEquiv (i : I) :
    E ⊗[s.field i] s.fixedSpace i ≃ₗ[E] LinearMap.range (s.pr i) :=
  (LinearEquiv.ofInjective _ (s.extendFixed_injective i)).trans
    (LinearEquiv.ofEq _ _ (s.extendFixed_range i))

theorem extendEquiv_tmul (i : I) (c : E) (x : s.fixedSpace i) :
    (s.extendEquiv i (c ⊗ₜ[s.field i] x)).val = c • x.val := rfl

theorem fixedSpace_rank (i : I) :
    Module.rank (s.field i) (s.fixedSpace i) = Module.rank E (LinearMap.range (s.pr i)) := by
  have he := (s.extendEquiv i).rank_eq
  rwa [Module.rank_baseChange,Cardinal.lift_id] at he

theorem fixedSpace_finrank (i : I) :
    Module.finrank (s.field i) (s.fixedSpace i) = Module.finrank E (LinearMap.range (s.pr i)) :=
  ABDimension.finrank_scalar (s.extendEquiv i)

theorem fixedSpace_finite (i : I) [Module.Finite E (LinearMap.range (s.pr i))] :
    Module.Finite (s.field i) (s.fixedSpace i) :=
  ABDimension.descend_finite (s.extendEquiv i)

end System
end
end PhaseTwo.GaloisBlock
