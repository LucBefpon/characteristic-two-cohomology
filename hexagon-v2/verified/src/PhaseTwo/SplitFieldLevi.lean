import PhaseTwo.SplitField
import PhaseTwo.HeightKernelAscent
import PhaseTwo.FrobeniusActionTower

/-! # A common split maximal torus for a Levi and its ambient group -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
open UpperField CharTwo.AstraSprint.Levi
variable {K A B L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {ι : H.Hom G}
    (redH : H.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
include redH red hι

theorem composite {r : ℕ} {σ : (splitTorus K r).Hom H} (h : SplitMaximal L σ) :
    SplitMaximal L (ι.comp σ) := by
  have hi := HeightKernel.levi_geometric redH red hι L
  have hc := closed_descent hi.1
  refine ⟨?_,?_⟩
  · intro z
    obtain ⟨a,ha⟩ := h.1 z
    obtain ⟨b,hb⟩ := hc a
    exact ⟨b,(congrArg σ.pull hb).trans ha⟩
  obtain ⟨P,e,he⟩ := common_torus (redH.extendField L) (red.extendField L)
    (ι.scalarExtension L) hi (h.flag redH)
  have ht (t : TorusPoints L r) :
      ((ι.comp σ).scalarExtension L).point (parameter K t) =
        P.T.τ (pullPoints L e.symm.toLinearMap t) := by
    rw [FrobeniusAction.scalar_comp,← he,← h.chart redH]
    rfl
  have hh : (((ι.comp σ).scalarExtension L).point (R := L)).range = P.T.τ.range := by
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨t,rfl⟩ := parameter_onto K p
      exact ⟨_,(ht t).symm⟩
    rintro ⟨t,rfl⟩
    obtain ⟨u,rfl⟩ := CharTwo.AstraSprint.Levi.Matches.onto e t
    exact ⟨_,ht u⟩
  rw [hh]
  intro n T hT
  exact P.maximal T hT

theorem marked_ambient (h : Marked H L) : Marked G L := by
  obtain ⟨r,σ,hσ⟩ := h.split
  exact (marked_iff red).mpr ⟨r,ι.comp σ,composite redH red hι hσ⟩

theorem common_galois [Algebra.IsAlgebraic K L] :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ (r : ℕ) (σ : (splitTorus E r).Hom (H.extendField E)),
        SplitMaximal L σ ∧ SplitMaximal L ((ι.scalarExtension E).comp σ) := by
  obtain ⟨E,hf,hg,r,σ,hσ⟩ := split_galois (L := L) redH
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  exact ⟨E,hf,hg,r,σ,hσ,composite (redH.extendField E) (red.extendField E)
    (HeightKernel.levi_tower redH red hι E) hσ⟩

end
end PhaseTwo.SplitField
