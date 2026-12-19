import CharTwo.PerpBound
import CharTwo.RootComparison

/-!
# Joint induction for arbitrary central forms

The residual estimate is reduced to the construction of actual
perpendicular subgroups. Their tangent image uses the full kernel of
the selected root differential on the given torus. The input to this
construction, including its global regular equation, is supplied here.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Flag.Data
variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]

def PerpendicularSubgroups (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups} {a : F.P},
    G.Reductive → d.RootRank → d.NoDouble → p.RootSpaces → d.DominantRoot a →
    ∀ L : LeviInput p a, L.Full → Nonempty (d.FlatPlacement a)

namespace PerpendicularSubgroups
attribute [local instance] FlatPlacement.ring FlatPlacement.algebra FlatPlacement.finite

variable (h : PerpendicularSubgroups K)
include h

theorem by_size (n : ℕ) {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (red : G.Reductive)
    (rank : d.RootRank) (reduced : d.NoDouble) (hn : d.N = n) :
    F.T.RootBounds red.smooth d.D ∧ G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    suffices hb : F.T.RootBounds red.smooth d.D from ⟨hb,rank.comparison red reduced hb⟩
    let := red.domain
    have hs := rank.spaces reduced
    apply hs.root_bounds
    intro a ha hd
    have g : d.DominantRoot a := ⟨hs.support,reduced,ha,hd⟩
    obtain ⟨L,hL⟩ := g.levi_input hs rank.central red
    obtain ⟨J⟩ := h red rank reduced hs g L hL
    have hj := ih J.e.N ((J.smaller g).trans_eq hn) J.red J.rank J.reduced rfl
    have hr := (hs.lattice rank.central).rank (hs.longestRepresentative rank.central).involutive
    exact g.bound_of_placement hs rank.central red.smooth hr J hj.2

theorem compare {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (red : G.Reductive)
    (rank : d.RootRank) (reduced : d.NoDouble) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth :=
  (h.by_size d.N red rank reduced rfl).2

end PerpendicularSubgroups

def RootStructure : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A), G.Reductive →
    ∀ (F : G.Flag) (d : F.Data), d.RootRank ∧ d.NoDouble

theorem joint_of_placements (choices : RootDataExistence) (roots : RootStructure)
    (lower : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K], PerpendicularSubgroups K) :
    TheoremA ∧ TheoremB := by
  apply joint_of_roots choices
  intro K _ _ _ A _ _ _ G h F d
  obtain ⟨r,e⟩ := roots K G h F d
  exact ⟨r,e,(PerpendicularSubgroups.by_size (lower K) d.N h r e rfl).1⟩

end
end CharTwo
