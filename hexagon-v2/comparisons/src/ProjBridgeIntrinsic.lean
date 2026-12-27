import ProjBridgeIndependent
import ProjBridgeIso

/-! Intrinsic constructions for an arbitrary input sheaf. We choose one
cover for the types of the tensor powers. We prove that any cover of
either the input or an isomorphic sheaf gives the same graded algebra
up to an isomorphism preserving nonvanishing opens. -/
noncomputable section
namespace ProjBridge.ModSheaf
open Char2Atlas
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E Y ι κ : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T) (L : ModSheaf P) (hl : Invertible L)

def frames : Frames L Y := Classical.choice (Frames.exists_of_invertible hl)

abbrev power (n : ℕ) := powerSheaf (L.frames hl).transition n

abbrev sections (n : ℕ) := Global (L.frames hl).transition n

abbrev sectionAlgebra := SectionAlgebra (L.frames hl).transition

def AmpleLine (L : ModSheaf P) : Prop :=
  ∃ (κ : Type) (F : Frames L κ), Ample F.transition

theorem AmpleLine.invertible {L : ModSheaf P} (h : AmpleLine L) : Invertible L := by
  obtain ⟨_,F,_⟩ := h
  exact F.invertible

theorem AmpleLine.transfer {L N : ModSheaf P} (f : Iso L N) (h : AmpleLine L) :
    AmpleLine N := by
  obtain ⟨κ,F,hF⟩ := h
  exact ⟨κ,F.transport f,by rw [Frames.transport_transition]; exact hF⟩

include a in
theorem power_laws :
    Nonempty (Iso (regular P) (L.power hl 0)) ∧ Nonempty (Iso L (L.power hl 1)) ∧
    (∀ n, Invertible (L.power hl n)) ∧
    (∀ n m, IsTensor (Power.pairing (L.frames hl).transition n m)) :=
  ⟨⟨Power.zeroIso a _⟩,⟨(L.frames hl).iso a⟩,Power.invertible a _,Power.tensor a _⟩

theorem sections_eq (n : ℕ) : L.sections hl n = (L.power hl n).obj ⊤ := rfl

theorem mul_eq {n m : ℕ} (s : L.sections hl n) (t : L.sections hl m) :
    entry (L.frames hl).transition n s * entry (L.frames hl).transition m t =
      entry (L.frames hl).transition (n+m)
        ((Power.pairing (L.frames hl).transition n m).app ⊤ s t) := entry_mul _ s t

variable [PreirreducibleSpace Y]

include a in
theorem ample_iff (i : ι) (F : Frames L κ) : AmpleLine L ↔ Ample F.transition := by
  refine ⟨?_, fun h => ⟨κ,F,h⟩⟩
  rintro ⟨_,G,hG⟩
  exact (G.independent a F i).1.mp hG

include a in
theorem iso_sections (i : ι) {N : ModSheaf P} (hn : Invertible N) (f : Iso L N) :
    ∃ (e : L.sectionAlgebra hl ≃ₐ[K] N.sectionAlgebra hn)
      (j : ∀ n, L.sections hl n ≃ₗ[K] N.sections hn n),
      (∀ s n, e s n = j n (s n)) ∧ (∀ n s, nonvanishing (j n s) = nonvanishing s) := by
  have h := (((L.frames hl).transport f).independent a (N.frames hn) i).2
  rw [Frames.transport_transition] at h
  exact h

end ProjBridge.ModSheaf
end
