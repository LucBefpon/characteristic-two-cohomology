import PhaseTwo.GaloisCommutantIdempotents

/-! # The orbit projectors are exactly the minimal nonzero idempotents -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

/-- An idempotent of C which is nonzero and admits no proper nonzero
sub-idempotent in C. -/
def Minimal (C : Subalgebra K (Module.End K R)) (T : Module.End K R) : Prop :=
  T ∈ C ∧ T.comp T = T ∧ T ≠ 0 ∧
    ∀ U : Module.End K R, U ∈ C → U.comp U = U → U.comp T = U → U = 0 ∨ U = T

variable [FiniteDimensional K E]
variable [IsGalois K E] {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
include hC

theorem projection_minimal (a : s.Index) : Minimal C (s.projection a) := by
  refine ⟨s.projection_mem hC a,s.projection_idem a,s.projection_nonzero a,?_⟩
  intro U hu hi him
  exact him ▸ ((s.idempotent_iff hC hu).mp hi a)

theorem minimal_iff (T : Module.End K R) :
    Minimal C T ↔ ∃ a : s.Index, T = s.projection a := by
  constructor
  · rintro ⟨ht,hi,hn,hm⟩
    obtain ⟨U,rfl⟩ := (s.idempotent_select_iff hC ht).mp hi
    obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr
      (show U ≠ ∅ from fun he => hn (he.symm ▸ s.select_empty))
    have hp : (s.projection a).comp (s.select U) = s.projection a := by
      rw [s.projection_select,ite_eq_left ha]
    exact ⟨a,((hm _ (s.projection_mem hC a) (s.projection_idem a) hp).resolve_left
      (s.projection_nonzero a)).symm⟩
  rintro ⟨a,rfl⟩
  exact s.projection_minimal hC a

theorem minimal_unique (T : Module.End K R) :
    Minimal C T ↔ ∃! a : s.Index, T = s.projection a := by
  rw [s.minimal_iff hC]
  refine ⟨?_,ExistsUnique.exists⟩
  rintro ⟨a,rfl⟩
  refine ⟨a,rfl,fun b hb => ?_⟩
  by_contra hn
  have h := s.projection_orth hn
  rw [hb,s.projection_idem] at h
  exact s.projection_nonzero _ h

end
end PhaseTwo.GaloisBlock.System
