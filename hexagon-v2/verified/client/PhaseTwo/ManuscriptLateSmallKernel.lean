import PhaseTwo.ManuscriptLateSmallCommuting

/-! # Corollary 12.4, the scalar μ₂ kernels in dimensions three to five -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

variable (K) [Algebra K R] [CharP R 2]

theorem kernel₃ (g : (spin₃ K).Point R) :
    (cover₃ K).ρ R g = 1 ↔
      ∃! u : R, u^2 = 1 ∧ (Sp.points K 1 R g).val = u • (1 : M 1 R) := by
  constructor
  · intro hg
    apply scalar_two
    intro x
    have h := acts₃ K g x
    rw [hg,Matrix.one_mulVec] at h
    exact h
  rintro ⟨u,⟨hu,hg⟩,_⟩
  apply Matrix.mulVec_injective
  funext x
  apply (E₃ R).inj
  change three (((cover₃ K).ρ R g).mulVec x) = three ((1 : SO.End _ _ R).mulVec x)
  rw [acts₃,hg,Matrix.one_mulVec,scalar_trivial _ hu]

theorem kernel₄ (g : (spin₄ K).Point R) :
    (cover₄ K).ρ R g = 1 ↔
      ∃! u : R, u^2 = 1 ∧ (leftMatrix K R g).val = u • (1 : M 1 R) ∧
        (rightMatrix K R g).val = u • (1 : M 1 R) := by
  constructor
  · intro hg
    apply tensor_two
    intro x
    have h := acts₄ K g x
    rw [hg,Matrix.one_mulVec] at h
    exact h
  rintro ⟨u,⟨hu,hg,hh⟩,_⟩
  apply Matrix.mulVec_injective
  funext x
  apply (E₄ R).inj
  change four (((cover₄ K).ρ R g).mulVec x) = four ((1 : SO.End _ _ R).mulVec x)
  rw [acts₄,hg,hh,Matrix.one_mulVec,scalar_trivial _ hu]

theorem kernel₅ (g : (spin₅ K).Point R) :
    (cover₅ K).ρ R g = 1 ↔
      ∃! u : R, u^2 = 1 ∧ (Sp.points K 2 R g).val = u • (1 : M 2 R) := by
  constructor
  · intro hg
    apply scalar_four
    intro x
    have h := acts₅ K g x
    rw [hg,Matrix.one_mulVec] at h
    exact h
  rintro ⟨u,⟨hu,hg⟩,_⟩
  apply Matrix.mulVec_injective
  funext x
  apply (E₅ R).inj
  change five (((cover₅ K).ρ R g).mulVec x) = five ((1 : SO.End _ _ R).mulVec x)
  rw [acts₅,hg,Matrix.one_mulVec,scalar_trivial _ hu]

end
end PhaseTwo.ManuscriptLate.Small
