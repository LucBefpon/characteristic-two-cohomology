import PhaseTwo.SquareFieldUniversal

/-! # A separable extension cannot make a missing square root appear -/
namespace PhaseTwo.SquareField
noncomputable section
open CharTwo CharTwo.Extension.TangentAndRees
set_option autoImplicit false
set_option maxHeartbeats 790000
variable {K : Type} [Field K] [CharP K 2]
variable (S : Set K)
variable (L : Type) [Field L] [Algebra K L]

theorem purely_inseparable : IsPurelyInseparable K (generated S) := by
  apply (isPurelyInseparable_iff_pow_mem K 2).mpr
  intro x
  exact ⟨1,by rw [pow_one]; exact exponent S x⟩

theorem trivial_iff : generated S = ⊥ ↔ HasRoots S K := by
  constructor
  · intro e
    exact hasRoots_of_map S K ((IntermediateField.botEquiv K (AlgebraicClosure K)).toAlgHom.comp
      (IntermediateField.inclusion (le_of_eq e)))
  intro h
  apply le_bot_iff.mp
  apply (minimal S _).mpr
  intro c hc
  obtain ⟨y,hy⟩ := h c hc
  exact ⟨algebraMap K _ y,by rw [← map_pow,hy,Algebra.algebraMap_self_apply]⟩

theorem separable [Algebra.IsSeparable K L] : HasRoots S L ↔ HasRoots S K := by
  constructor
  · intro h
    obtain ⟨i⟩ := (universal S L).mpr h
    apply (trivial_iff S).mp
    apply le_bot_iff.mp
    intro a ha
    let x : generated S := ⟨a,ha⟩
    have hs : IsSeparable K x := (Algebra.IsSeparable.isSeparable K (i x)).of_algHom
    obtain ⟨c,hc⟩ := ((isPurelyInseparable_iff.mp (purely_inseparable S)) x).2 hs
    exact IntermediateField.mem_bot.mpr ⟨c,congrArg Subtype.val hc⟩
  intro h c hc
  obtain ⟨y,hy⟩ := h c hc
  exact ⟨algebraMap K L y,by rw [← map_pow,hy,Algebra.algebraMap_self_apply]⟩

end
end PhaseTwo.SquareField
