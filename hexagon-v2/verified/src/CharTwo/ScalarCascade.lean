import CharTwo.ScalarArc
import CharTwo.FlagComparison

/-!
# Dominance of both cascade orbit maps for every positive root system

The off-origin calculation supplies dominance of the velocity orbit.
The open-cell calculation detects the specialization of Tate classes,
hence all functions on the reduced involution scheme by their squares.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

theorem OrdinaryData.scalar_orbits (p : d.OrdinaryData) (s : G.Smooth)
    (hnon : d.roots.Nonempty) (hn : p.representative.n = p.parameters.n)
    (hs : p.parameters.RootSpaces) (hr : d.NoDouble) (ht : F.T.SelfCentralizing)
    (hb : F.T.RootBounds s d.D) (h : p.parameters.Strong) :
    Function.Injective (p.parameters.curve h).orbit.coneVelocity ∧
      Function.Injective (p.parameters.curve h).orbit.involutionAtOne := by
  obtain ⟨a,ha,hc⟩ := p.parameters.commuting_cascade hs.support hnon
  obtain ⟨l,hi⟩ := p.parameters.separate hs.support hr
  have geo := p.offzero h ha hi s ht hc hb
  exact ⟨geo.dense.dominant,(p.parameters.curve h).involutionAtOne_injective s
    ((p.parameters.curve h).tate_injective s (p.ordinary.at_open (h.cell p.cell hn)))⟩

theorem RootRank.scalar_orbits (rank : d.RootRank) (red : G.Reductive) (hnon : d.roots.Nonempty)
    {p : d.RootGroups} (h : p.Strong) (hs : p.RootSpaces) (hr : d.NoDouble) :
    Function.Injective (p.curve h).orbit.coneVelocity ∧
      Function.Injective (p.curve h).orbit.involutionAtOne := by
  let q := hs.ordinaryOfLower rank.central (rank.sections hr red) (rank.ordinary_lower red hr)
  exact q.scalar_orbits red.smooth hnon rfl hs hr rank.central (rank.residual red hr) h

end
end CharTwo.AffineGroup.Flag.Data
