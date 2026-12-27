import PhaseTwo.DLeviIntrinsic

/-! # Subgroup order with no choices of flags on the subgroups -/

namespace PhaseTwo.DLevi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open LeviCheck.Position
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {L : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {F : G.Flag} {J : L.Flag} {P : M.Flag} {d : F.Data} {a : J.Data} {b : P.Data}
    {ι : L.Hom G} {μ : M.Hom G} {e : J.P ≃ₗ[ℤ] F.P} {f : P.P ≃ₗ[ℤ] F.P}
open _root_.PhaseTwo.Rep


theorem weights_le_iff (red : G.Reductive) (d : F.Data) (redL : L.Reductive)
    (redM : M.Reductive) (hι : ι.ClosedImmersion) (hμ : μ.ClosedImmersion)
    (ht : F.T.τ.range ≤ (ι.point (R := K)).range)
    (hu : F.T.τ.range ≤ (μ.point (R := K)).range) :
    weights F (ι.point (R := K)).range ⊆ weights F (μ.point (R := K)).range ↔
      (ι.point (R := K)).range ≤ (μ.point (R := K)).range := by
  let l := image_reductive redL hι
  let m := image_reductive redM hμ
  obtain ⟨J,a,e,hi⟩ := matched_hull red d _ l ht
  obtain ⟨P,b,f,hj⟩ := matched_hull red d _ m hu
  have hl : (Hull.incl (ι.point (R := K)).range).ClosedImmersion := Hull.onto _
  have hn : (Hull.incl (μ.point (R := K)).range).ClosedImmersion := Hull.onto _
  have h := roots_le_iff red d l m hl hn hi hj a b
  rw [← weights_eq l hl hi a,← weights_eq m hn hj b,
    ← hι.image_hull (L.separating_of_smooth redL.smooth),
    ← hμ.image_hull (M.separating_of_smooth redM.smooth)] at h
  exact h

theorem weights_iff (red : G.Reductive) (d : F.Data) (redL : L.Reductive)
    (redM : M.Reductive) (hι : ι.ClosedImmersion) (hμ : μ.ClosedImmersion)
    (ht : F.T.τ.range ≤ (ι.point (R := K)).range)
    (hu : F.T.τ.range ≤ (μ.point (R := K)).range) :
    weights F (ι.point (R := K)).range = weights F (μ.point (R := K)).range ↔
      ∀ (R : Type) [CommRing R] [Algebra K R],
        (ι.point (R := R)).range = (μ.point (R := R)).range := by
  have h := weights_le_iff red d redL redM hι hμ ht hu
  have k := weights_le_iff red d redM redL hμ hι hu ht
  constructor
  · exact fun he R _ _ => le_antisymm (scheme_le redL redM hι hμ (h.mp he.le) R)
      (scheme_le redM redL hμ hι (k.mp he.ge) R)
  exact fun he => Set.Subset.antisymm (h.mpr (he K).le) (k.mpr (he K).ge)


end
end PhaseTwo.DLevi
