import PhaseTwo.GaloisCommutantBoolean

/-! # All idempotents of the rational commutant -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [FiniteDimensional K E]
variable [IsGalois K E] {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
include hC

def selectIdempotent (U : Set s.Index) : {T : C // IsIdempotentElem T} :=
  ⟨⟨s.select U,s.select_mem hC U⟩,Subtype.ext (s.select_idem U)⟩

theorem selectIdempotent_bijective : Function.Bijective (s.selectIdempotent hC) := by
  constructor
  · intro U V he
    apply s.select_injective
    exact congrArg (fun T => T.val.val) he
  intro T
  have hi : T.val.val.comp T.val.val = T.val.val := congrArg Subtype.val T.property
  obtain ⟨U,h⟩ := (s.idempotent_select_iff hC T.val.property).mp hi
  exact ⟨U,Subtype.ext (Subtype.ext h)⟩

def idempotentEquiv : {T : C // IsIdempotentElem T} ≃ Set s.Index :=
  (Equiv.ofBijective _ (s.selectIdempotent_bijective hC)).symm

theorem idempotentEquiv_symm (U : Set s.Index) :
    ((s.idempotentEquiv hC).symm U).val.val = s.select U := rfl

theorem select_idempotentEquiv (T : {T : C // IsIdempotentElem T}) :
    s.select (s.idempotentEquiv hC T) = T.val.val :=
  congrArg (fun t => t.val.val) ((s.idempotentEquiv hC).symm_apply_apply T)

theorem mem_idempotentEquiv (T : {T : C // IsIdempotentElem T}) (a : s.Index) :
    a ∈ s.idempotentEquiv hC T ↔ T.val.val.comp (s.projection a) = s.projection a := by
  classical
  rw [← s.select_idempotentEquiv hC T,s.select_projection]
  split
  · next h => exact iff_of_true h rfl
  next h => exact iff_of_false h (Ne.symm (s.projection_nonzero _))

theorem idempotent_order (T U : {T : C // IsIdempotentElem T}) :
    s.idempotentEquiv hC T ⊆ s.idempotentEquiv hC U ↔
      T.val.val.comp U.val.val = T.val.val := by
  rw [← s.select_idempotentEquiv hC T,← s.select_idempotentEquiv hC U,s.select_inter,
    s.select_injective.eq_iff,Set.inter_eq_left]

end
end PhaseTwo.GaloisBlock.System
