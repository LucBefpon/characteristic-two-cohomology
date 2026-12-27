import CharTwo.TorusB
import CharTwo.Joint
import CharTwo.SectionData

/-!
# Combining the empty and nonempty root systems

The dimension bound and rank-one parameter choices suffice for the
root-space, generation and torus properties used in the joint proof.
Nonempty root data only enter the second branch.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
namespace AffineGroup.Flag.Data
open Vertex
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem RootRank.joint_positive (rank : d.RootRank) (red : G.Reductive)
    (hn : d.roots.Nonempty) (hr : d.NoDouble) (r : ∀ a ∈ d.roots, d.Root a)
    (sections : ∀ i : d.Λ, G.Induced d.weights i.val ≠ ⊥) (lower : d.OrdinaryLower)
    (hb : F.T.RootBounds red.smooth d.D) (hp : Free.RegularPairing K d.degreePart) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth :=
  (rank.rootSpaces r hr).joint red hp hn rank.central hb hr sections lower

/-- The still required inputs for a fixed system with positive roots. -/
structure PositiveInputs (d : F.Data) (s : G.Smooth) : Prop where
  reduced : d.NoDouble
  parameters : ∀ a ∈ d.roots, Nonempty (d.Root a)
  sections : ∀ i : d.Λ, G.Induced d.weights i.val ≠ ⊥
  ordinary : d.OrdinaryLower
  residual : F.T.RootBounds s d.D
  pairing : Free.RegularPairing K d.degreePart

theorem RootRank.joint (rank : d.RootRank) (red : G.Reductive)
    (input : d.roots.Nonempty → d.PositiveInputs red.smooth) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  rcases d.roots.eq_empty_or_nonempty with he|hn
  · exact rank.joint_empty red he
  let h := input hn
  exact rank.joint_positive red hn h.reduced (fun a ha => (h.parameters a ha).some)
    h.sections h.ordinary h.residual h.pairing

end AffineGroup.Flag.Data

/-- Exact quantified implication. The choices are needed to apply the
single-group comparison to A, and are universally quantified for B. -/
theorem joint_of_rank (choices : RootDataExistence)
    (inputs : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
      [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive)
      (F : G.Flag) (d : F.Data), d.RootRank ∧ (d.roots.Nonempty → d.PositiveInputs h.smooth)) :
    TheoremA ∧ TheoremB := by
  constructor
  · intro K _ _ _
    refine ⟨?_,fun h h' f => AffineGroup.naturalComparisons h.smooth h'.smooth f⟩
    intro A _ _ _ G h
    obtain ⟨⟨F⟩,hd⟩ := choices K G h
    obtain ⟨d⟩ := hd F
    obtain ⟨r,p⟩ := inputs K G h F d
    exact (r.joint h p).1
  intro K _ _ _ A _ _ _ G h F d
  obtain ⟨r,p⟩ := inputs K G h F d
  exact (r.joint h p).2

end
end CharTwo
