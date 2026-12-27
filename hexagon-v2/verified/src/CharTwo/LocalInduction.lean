import CharTwo.LocalPerpGroup

/-!
# Induction on the number of positive roots

This reduction ranges over families of actual reductive groups.
The hypotheses give ordinary representation theory and closure under
perpendicular subgroup placements. No conclusion about the cohomology
or local rings of any member is included in these hypotheses.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false
open CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data

structure Stage (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra K A]
  [finite : Algebra.FiniteType K A]
  G : AffineGroup K A
  red : G.Reductive
  F : G.Flag
  d : F.Data
  I : Type
  [indices : Fintype I]
  basis : d.CorootBasis I
  rank : d.RootRank
  reduced : d.NoDouble

namespace Stage
variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (S : Stage K)
attribute [instance] ring algebra finite indices

def groups : S.d.RootGroups := by
  let := S.red.domain
  exact S.rank.rootGroups S.reduced

theorem spaces : S.groups.RootSpaces := by
  let := S.red.domain
  exact S.rank.spaces S.reduced

theorem cascade_rank : S.d.cascade.card = S.d.r := by
  let := S.red.domain
  exact (S.spaces.lattice S.rank.central).rank
    (S.spaces.longestRepresentative S.rank.central).involutive

abbrev Step (T : Stage K) (a : S.F.P) := S.basis.Placement S.groups a T.d

def Conclusion : Prop := S.G.TheoremAAt S.red.smooth ∧ S.d.TheoremBAt S.red.smooth

structure Family (L : Set (Stage K)) : Prop where
  ordinary : ∀ S ∈ L, S.d.roots.Nonempty → S.d.OrdinaryLower
  lower : ∀ S ∈ L, ∀ a, S.d.DominantRoot a → ∃ T ∈ L, Nonempty (S.Step T a)

namespace Family
variable {L : Set (Stage K)} (h : Family L)
include h

theorem joint {S : Stage K} (hs : S ∈ L) : S.Conclusion := by
  induction S using WellFounded.induction (measure (fun T : Stage K => T.d.N)).wf with
  | h S ih =>
    let := S.red.domain
    apply S.rank.joint_geometry S.red
    intro hn
    refine ⟨S.reduced,h.ordinary S hs hn,?_⟩
    apply S.basis.root_bounds S.spaces S.rank.central S.red.smooth S.cascade_rank S.reduced
    intro a ha
    obtain ⟨T,ht,⟨f⟩⟩ := h.lower S hs _ ha
    exact f.domain (s := T.red.smooth) ha S.spaces S.rank.central T.cascade_rank (ih T (f.smaller ha) ht)

theorem domain {S : Stage K} (hs : S ∈ L) : S.G.model.law.Domain S.d.D :=
  domain_of_joint (s := S.red.smooth) (h.joint hs)

theorem bounds {S : Stage K} (hs : S ∈ L) : S.F.T.RootBounds S.red.smooth S.d.D := by
  let := S.red.domain
  apply S.basis.root_bounds S.spaces S.rank.central S.red.smooth S.cascade_rank S.reduced
  intro a ha
  obtain ⟨T,ht,⟨f⟩⟩ := h.lower S hs _ ha
  exact f.domain (s := T.red.smooth) ha S.spaces S.rank.central T.cascade_rank (h.joint ht)

end Family
end Stage
end
end CharTwo.Local
