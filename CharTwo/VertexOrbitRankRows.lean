import CharTwo.VertexOrbitRankTransport
import CharTwo.VertexOrbitRankTangent
import CharTwo.SymbolOrbitRanksCascade

/-!
# Differential ranks for every compatible choice of the two orbit maps

The group statement only uses an involutive lift of the longest element.
For the Lie statement the negative root vectors need not be normalized
against the same positive parameters that were used to construct n.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
namespace Flag.Data

theorem orbit_expansion (d : F.Data) (red : G.Reductive) :
    d.Expansion ∧ d.InvolutiveLongest := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let h := rank.rootSpaces (rank.choices hr) hr
  exact ⟨h.lattice rank.central,(h.longestRepresentative rank.central).involutive⟩

theorem involution_rank (d : F.Data) (red : G.Reductive)
    {n : G.Point K} (hi : F.Implements n d.w₀.toLinearMap) (hn : n^2 = 1) :
    OrbitRank.Full ((G.involutionAction red.smooth).orbitDifferential (involutionEval n hn))
      (subgroupLie F.plus) (d.D - d.f) := by
  obtain ⟨e,hw⟩ := d.orbit_expansion red
  exact d.involution_rank_from_torus red hi hn (e.orbit_rank_le hw) (e.orbit_torus_rank hw K)

theorem NegativeVectors.cone_rank {E : ↥d.cascade → G.lie} (h : d.NegativeVectors E)
    (red : G.Reductive) (hx : G.rsq (∑ i, E i) = 0) :
    OrbitRank.Full ((G.coneAction red.smooth).orbitDifferential (coneEval (∑ i, E i) hx))
      (subgroupLie F.plus) (d.D - d.f) := by
  obtain ⟨e,hw⟩ := d.orbit_expansion red
  exact h.rank_from_cascade red hx (e.orbit_rank_le hw) (e.orbit_cascade_rank hw K)

namespace CascadeParameters
variable (r : d.CascadeParameters) (red : G.Reductive)

theorem ranks {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E)
    (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0) :
    d.OrbitRanks red.smooth r.n hn (∑ i, E i) hx :=
  ⟨d.involution_rank red (r.formulas red).representative hn,hE.cone_rank red hx⟩

theorem manuscript_ranks (hn : r.n^2 = 1) (hx : G.rsq r.X = 0) :
    d.OrbitRanks red.smooth r.n hn r.X hx := r.ranks red (r.negative red) hn hx

theorem orbit_with_ranks {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) :
    ∃ (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0),
      d.OrbitAt red.smooth r.n hn (∑ i, E i) hx ∧
      d.OrbitOnExt red r.n hn (∑ i, E i) hx ∧
      d.OrbitRanks red.smooth r.n hn (∑ i, E i) hx := by
  obtain ⟨hn,hx,h⟩ := r.orbit red hE
  exact ⟨hn,hx,h,h.derived red,r.ranks red hE hn hx⟩

theorem manuscript_with_ranks :
    ∃ (hn : r.n^2 = 1) (hx : G.rsq r.X = 0),
      d.OrbitAt red.smooth r.n hn r.X hx ∧ d.OrbitOnExt red r.n hn r.X hx ∧
      d.OrbitRanks red.smooth r.n hn r.X hx := r.orbit_with_ranks red (r.negative red)

end CascadeParameters

namespace OrbitRanks
open OrbitRank Module
variable {s : G.Smooth} {n : G.Point K} {hn : n^2 = 1} {x : G.lie} {hx : G.rsq x = 0}
    (h : d.OrbitRanks s n hn x hx)
include h

omit [IsAlgClosed K] in
theorem group_points (g : G.Point K) :
    finrank K (differential ((G.involutionAction s).orbitAt (involutionEval n hn)) g.eval).range =
      d.D - d.f ∧
    finrank K (differential ((G.coneAction s).orbitAt (coneEval x hx)) g.eval).range =
      d.D - d.f :=
  ⟨(differential_group _ _ g).trans h.group.rank,(differential_group _ _ g).trans h.lie.rank⟩

omit [IsAlgClosed K] in
theorem borel_points (b : (Hull.scheme F.plus).Point K) :
    finrank K (differential ((Hull.π F.plus).comp
      ((G.involutionAction s).orbitAt (involutionEval n hn))) b.eval).range = d.D - d.f ∧
    finrank K (differential ((Hull.π F.plus).comp
      ((G.coneAction s).orbitAt (coneEval x hx))) b.eval).range = d.D - d.f :=
  ⟨(differential_subgroup _ _ F.plus b).trans h.group.borel,
    (differential_subgroup _ _ F.plus b).trans h.lie.borel⟩

end OrbitRanks
end Flag.Data
end
end CharTwo.AffineGroup
