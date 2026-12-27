import PhaseTwo.IsotypicColumns

/-! # Equivariant endomorphisms supported on one summand -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}

namespace Columns
variable (d : Columns W I) (i : I)

/-- The corner of the equivariant endomorphism algebra cut out by a central projection. -/
def corner : Submodule E (Module.End E N) where
  carrier := {T | W.Intertwines W T ∧ T.comp (d.p i) = T}
  zero_mem' := ⟨(Bar.FiniteGroup.intertwines_all _ _ _).mpr (fun _ _ => map_zero _),rfl⟩
  add_mem' {T S} hT hS := by
    refine ⟨(Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_,?_⟩
    · intro u x
      rw [LinearMap.add_apply,map_add,(Bar.FiniteGroup.intertwines_all _ _ _).mp hT.1,
        (Bar.FiniteGroup.intertwines_all _ _ _).mp hS.1,LinearMap.add_apply]
    rw [LinearMap.add_comp,hT.2,hS.2]
  smul_mem' c T hT := by
    refine ⟨(Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_,?_⟩
    · intro u x
      rw [LinearMap.smul_apply,map_smul,(Bar.FiniteGroup.intertwines_all _ _ _).mp hT.1,
        LinearMap.smul_apply]
    rw [LinearMap.smul_comp,hT.2]

theorem mem_corner (T : Module.End E N) :
    T ∈ d.corner i ↔ W.Intertwines W T ∧ T.comp (d.p i) = T := Iff.rfl

theorem corner_left (T : d.corner i) : (d.p i).comp T.val = T.val :=
  (d.central i _ T.property.1).eq.trans T.property.2

end Columns
end
end PhaseTwo.Isotypic
