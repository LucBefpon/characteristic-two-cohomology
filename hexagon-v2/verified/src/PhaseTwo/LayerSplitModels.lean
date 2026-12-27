import PhaseTwo.LayerSplitMarked

/-! # Using geometric layer decompositions on any realizations of the same nested pair -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction GroundFiltration GaloisLayer
variable {K E A C D L : Type} [Field K] [Field E] [Algebra K E] [CharP K 2] [CharP E 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing C] [Algebra K C]
    [CommRing D] [Algebra E D] {H : AffineGroup K A} (redH : H.Reductive) {f : C →+* D}
    {U : H.frobeniusTwist.AlgebraAction C} {U' : (H.extendField E).frobeniusTwist.AlgebraAction D}
    {P Q : Submodule K C} {P' Q' : Submodule E D}
    [Field L] [Algebra E L] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {a : Decomposition U.rep P Q} {m : ℤ} {c : F.P → ℕ}

theorem marked (v : Pair U.rep P Q) (l : Layer redH d f a U' P' Q' m c) :
    Nonempty (Marked (baseIso (G := H) E redH.smooth) d v a m c) := by
  obtain ⟨_,_,g,_,hc⟩ := l
  exact ⟨⟨fromGrouped g v,rfl,g,rfl,hc⟩⟩

theorem presented (h : Scalar.Extends K E f)
    (he : ∀ x, U'.ρ (f x) = FrobeniusAction.change (G := H) redH.smooth h (U.ρ x))
    (hp : extendSpace h P = P') (hq : extendSpace h Q = Q') (hl : P ≤ Q)
    (v : Pair U.rep P Q) (spl : ∃ b : Pair U'.rep P' Q', Nonempty (Split d b.layer m c)) :
    ∃ p : Presentation (baseIso (G := H) E redH.smooth) d v.layer m, p.c = c := by
  obtain ⟨b,⟨s⟩⟩ := spl
  obtain ⟨p,_⟩ := piece_transport redH h he hp hq hl v b
  exact ⟨⟨_,b.layer,c,s,p⟩,rfl⟩
end
end PhaseTwo.LayerSplit
