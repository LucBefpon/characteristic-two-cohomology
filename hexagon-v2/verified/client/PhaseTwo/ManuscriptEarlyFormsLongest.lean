import PhaseTwo.ManuscriptEarlyFormsCommuting

/-! # The cascade product implements the longest element across the two root data -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {m n : ℤ}

namespace Match
variable (e : Match d E) (P : Pins E)

def transport (w : Module.End ℤ F.P) : Module.End ℤ D.P :=
  e.wt.toLinearMap.comp (w.comp e.wt.symm.toLinearMap)

theorem transport_apply (w : Module.End ℤ F.P) (a : F.P) :
    e.transport w (e.wt a) = e.wt (w a) := by
  change e.wt (w (e.wt.symm (e.wt a))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem lift_action (l : List d.cascade) :
    D.Implements (e.liftList P l) (e.transport (d.actionList l)) := by
  induction l with
  | nil =>
    have ht : e.transport (d.actionList []) = 1 := by
      apply LinearMap.ext
      intro a
      obtain ⟨b,rfl⟩ := e.wt.surjective a
      rw [e.transport_apply]
      rfl
    rw [ht]
    exact Implements.one
  | cons i l ih =>
    have h : e.transport (d.actionList (i :: l)) =
        E.rootReflection (e.wt i.val) * e.transport (d.actionList l) := by
      apply LinearMap.ext
      intro a
      obtain ⟨b,rfl⟩ := e.wt.surjective a
      change _ = E.rootReflection _ (e.transport _ (e.wt b))
      rw [e.transport_apply,e.transport_apply,e.reflection (d.recursion.subset i.property)]
      rfl
    rw [h]
    exact (e.member P i).implements.mul ih

theorem implements (h : d.Expansion) :
    D.Implements (e.longest P) (e.transport d.w₀.toLinearMap) := by
  rw [← d.expansion_iff.mp h]
  exact e.lift_action P d.order

theorem flips (o : d.Opposes) (w : d.InvolutiveLongest)
    {i : D.P} (hi : -i ∈ E.roots) :
    ∃ j ∈ E.roots, e.transport d.w₀.toLinearMap j = i := by
  obtain ⟨a,rfl⟩ := e.wt.surjective i
  rw [← map_neg,e.positive] at hi
  refine ⟨e.wt (-d.w₀ (-a)),(e.positive _).mpr (o _ hi),?_⟩
  rw [e.transport_apply]
  change e.wt (d.w₀ (-d.w₀ (-a))) = e.wt a
  rw [map_neg,w,neg_neg]

end Match

end
end PhaseTwo.Manuscript.Forms
