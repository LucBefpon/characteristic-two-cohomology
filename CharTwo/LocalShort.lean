import CharTwo.LocalShortRank

/-!
# Structural residual bounds at every root vector

The absence of a second positive root of grade at least two is precisely
the case handled by the highest-root argument. In the other case the
uniform replacement calculation handles three- and four-term strings.
The remaining induction input is on the actual perpendicular Levi law.
-/

namespace CharTwo.AffineGroup.Flag.Data.CorootBasis
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A W I J : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {a : F.P} {p : d.RootGroups} [Fintype I] [Fintype J]
    [AddCommGroup W] [Module K W] {P : Law K W J}
    (B : d.CorootBasis I) (g : d.DominantRoot a)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (s : G.Smooth)
    (f : G.SubspaceModel P (B.levi p a))

include g h ht f in
theorem short_bound (hh : d.HasHigher a) (hr : d.cascade.card = d.r)
    (ih : P.Domain (d.lowerD a)) :
    ResidualBound s (p.vectors a) (p.vectors_square g.root) d.D := by
  obtain ⟨e⟩ := B.short_cohom g h ht s f hh
  apply ResidualBound.of_domain (ih.of_equiv e)
  change Module.finrank K (p.operatorAt g.root).image + _ ≤ _
  have he := B.rank_short g h ht hh
  obtain ⟨b,hb,_⟩ := highest_in_cascade d.recursion ⟨a,g.root⟩
  have h₀ := Finset.card_pos.mpr (show d.cascade.Nonempty from ⟨b,hb⟩)
  rw [D,lowerD]
  omega

include g h ht f in
theorem dominant_bound (hr : d.cascade.card = d.r) (ih : P.Domain (d.lowerD a)) :
    ResidualBound s (p.vectors a) (p.vectors_square g.root) d.D := by
  by_cases hh : d.HasHigher a
  · exact B.short_bound g h ht s f hh hr ih
  apply B.long_bound (Grade.of_pairings g.support g.root g.dominant ?_) h ht s f hr ih
  intro b hb hn
  by_contra! he
  exact hh ⟨b,hb,hn,by omega⟩

def PerpendicularDomain (p : d.RootGroups) (a : F.P) : Prop :=
  ∃ (W J : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Fintype J) (P : Law K W J),
    Nonempty (G.SubspaceModel P (B.levi p a)) ∧ P.Domain (d.lowerD a)

include B h ht in
theorem root_bounds (hr : d.cascade.card = d.r) (hd : d.NoDouble)
    (ih : ∀ a, d.DominantRoot a → B.PerpendicularDomain p a) :
    F.T.RootBounds s d.D := by
  apply h.root_bounds
  intro a ha hdom
  have g : d.DominantRoot a := ⟨h.support,hd,ha,hdom⟩
  obtain ⟨W,J,i,j,l,P,⟨f⟩,hP⟩ := ih a g
  exact B.dominant_bound g h ht s f hr hP

end
end CharTwo.AffineGroup.Flag.Data.CorootBasis
