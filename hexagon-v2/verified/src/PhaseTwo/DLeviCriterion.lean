import PhaseTwo.DLeviNegated

/-! # Scheme-level uniqueness of the subgroup with roots negated by w -/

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
variable {w : F.P ≃ₗ[ℤ] F.P}


theorem images_iff (red : G.Reductive) (redL : L.Reductive) (redM : M.Reductive)
    (hc : ι.ClosedImmersion) (hm : NegatedRoots d w μ) :
    NegatedRoots d w ι ↔ ∀ (R : Type) [CommRing R] [Algebra K R],
      (ι.point (R := R)).range = (μ.point (R := R)).range := by
  constructor
  · intro h
    apply (weights_iff red d redL redM hc hm.1 h.2.1 hm.2.1).mp
    exact Set.ext fun β => (weight_tangent redL hc β).trans
      ((h.2.2 β).trans ((hm.2.2 β).symm.trans (weight_tangent redM hm.1 β).symm))
  intro he
  refine ⟨hc,by rw [he K]; exact hm.2.1,fun β => ?_⟩
  rw [← weight_tangent redL hc β,he K,weight_tangent redM hm.1 β]
  exact hm.2.2 β

theorem unique (red : G.Reductive) (redL : L.Reductive) (redM : M.Reductive)
    (hl : NegatedRoots d w ι) (hm : NegatedRoots d w μ) :
    ∃! u : L.Isomorphism M, μ.comp u.hom = ι ∧ ι.comp u.inv = μ :=
  unique_of_images hl.1 hm.1 ((images_iff red redL redM hl.1 hm).mp hl)

theorem isLevi (red : G.Reductive) (redL : L.Reductive) (redM : M.Reductive)
    (hl : NegatedRoots d w ι) (hm : NegatedRoots d w μ)
    (h : IsLevi μ) : IsLevi ι := by
  obtain ⟨_,k,T,hT⟩ := h
  exact ⟨hl.1,k,T,((images_iff red redL redM hl.1 hm).mp hl K).trans hT⟩


end
end PhaseTwo.DLevi
