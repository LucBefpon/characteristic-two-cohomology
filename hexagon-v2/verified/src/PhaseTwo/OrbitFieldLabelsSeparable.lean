import PhaseTwo.OrbitFieldLabelsAction
import PhaseTwo.AutoLift
import PhaseTwo.CartanStarFixed

/-! The separable part of the fixed field in an arbitrary algebraically closed comparison field. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E L X Y : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] [LE X] [LE Y]

theorem separable_fixed [IsAlgClosed L] {x : L} (h : IsSeparable E x)
    (hf : ∀ γ : L ≃ₐ[E] L, γ x = x) : x ∈ Set.range (algebraMap E L) := by
  let M := algebraicClosure E L
  let y : M := ⟨x,mem_algebraicClosure_iff'.mpr h.isIntegral⟩
  have hy : IsSeparable E y := (isSeparable_map_iff M.val M.val.injective).mp h
  have hg (σ : M ≃ₐ[E] M) : σ y = y := by
    obtain ⟨γ,hγ⟩ := AutoLift.exists_lift L σ
    exact M.val.injective ((hγ y).symm.trans (hf γ))
  obtain ⟨z,hz⟩ := CartanStar.separable_fixed hy hg
  exact ⟨z,(M.val.commutes z).symm.trans (congrArg M.val hz)⟩

namespace LabelAction
variable (s : LabelAction K L X)

/-- The separable subfield of the stabilizer fixed field. -/
def separable (i : X) : IntermediateField K L := separableClosure K L ⊓ s.field i

theorem mem_separable (i : X) (x : L) :
    x ∈ s.separable i ↔ IsSeparable K x ∧ ∀ σ, s.move σ i = i → σ x = x :=
  and_congr mem_separableClosure_iff (s.mem_field i x)

theorem separable_le [IsAlgClosed L] (i : X)
    (h : ∀ γ : L ≃ₐ[E] L, s.move (γ.restrictScalars K) i = i) :
    ∀ x ∈ s.separable i, x ∈ Set.range (algebraMap E L) := by
  intro x hx
  obtain ⟨hs,hx⟩ := (s.mem_separable i x).mp hx
  exact separable_fixed (IsSeparable.tower_top E hs) (fun γ => hx _ (h γ))

end LabelAction
end
end PhaseTwo.OrbitFieldLabels
