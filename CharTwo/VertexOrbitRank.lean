import CharTwo.VertexOrbitRankRows
import CharTwo.SymbolOrbitRanksDefect

/-!
# The orbit defect and both differential ranks

This is the formula for f and the lemma on ranks in orbits.tex, lines
93–146. The matrix of 1-w₀ is formed in the chosen character lattice
and reduced modulo two in SymbolOrbitRanksMaps. The integer index proof
uses SymbolOrbitRanksImage and SymbolOrbitRanksDefect. The proof on Lie
algebras uses the integral arrow and kernel calculations in
SymbolOrbitRanksCascade.

VertexOrbitRankDifferential identifies the kernels of the actual orbit
maps. VertexOrbitRankGroup treats the exchanged pairs of weights.
VertexOrbitRankGrade detects positive vectors at the first nonzero
grade in the recursion. VertexOrbitRankBlock, VertexOrbitRankArrows and
VertexOrbitRankCone combine this with the torus calculation. The common
rank argument uses a kernel bound from square-zero and only needs the
positive half of the noncascade weights. VertexOrbitRankTransport allows
independent choices of negative vectors.

For h : d.OrbitRanks s n hn x hx, h.group and h.lie give the two
derivatives on all functions. Each has fields rank, restricted and a
theorem borel. Theorems h.group_points and h.borel_points give the ranks
of the induced maps between Zariski tangent spaces at every rational
point of each source, with the Borel as a closed subgroup scheme.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
namespace Flag.Data

structure OrbitDefect (d : F.Data) : Prop where
  bound : d.t₀ ≤ d.r
  rank : d.f + d.t₀ = d.r
  dimension : d.N + d.t₀ = d.D - d.f
  image : d.orbitImage.map d.Γ.subtype = LinearMap.range (LinearMap.id - d.w₀.toLinearMap)
  finite : Finite (d.Γ ⧸ d.orbitImage)
  index : Nat.card (d.Γ ⧸ d.orbitImage) = 2 ^ d.f
  log : d.f = Nat.log 2 d.orbitImage.toAddSubgroup.index
  zero : d.f = 0 ↔ LinearMap.range (LinearMap.id - d.w₀.toLinearMap) = d.Γ

theorem orbit_defect (d : F.Data) (red : G.Reductive) : d.OrbitDefect := by
  obtain ⟨e,hw⟩ := d.orbit_expansion red
  exact ⟨e.orbit_rank_le hw,e.orbit_defect hw,e.orbit_dimension hw,d.orbitImage_map hw,
    hw.orbit_finite,hw.orbit_index,hw.orbit_log_index,hw.orbit_surjective_iff⟩

theorem orbit_ranks (d : F.Data) (red : G.Reductive) :
    d.OrbitDefect ∧ Nonempty d.CascadeParameters ∧
      ∀ (r : d.CascadeParameters) (E : ↥d.cascade → G.lie), d.NegativeVectors E →
        ∃ (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0),
          d.OrbitOnExt red r.n hn (∑ i, E i) hx ∧
          d.OrbitRanks red.smooth r.n hn (∑ i, E i) hx := by
  refine ⟨d.orbit_defect red,d.cascadeParameters_exist red,fun r E hE => ?_⟩
  obtain ⟨hn,hx,_,h,h'⟩ := r.orbit_with_ranks red hE
  exact ⟨hn,hx,h,h'⟩

end Flag.Data
end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.Flag.Data.orbit_defect
#print axioms CharTwo.AffineGroup.Flag.Data.orbit_ranks
#print axioms CharTwo.AffineGroup.Flag.Data.CascadeParameters.manuscript_with_ranks
#print axioms CharTwo.AffineGroup.Flag.Data.OrbitRanks.group_points
#print axioms CharTwo.AffineGroup.Flag.Data.OrbitRanks.borel_points
