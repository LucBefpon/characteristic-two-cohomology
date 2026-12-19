import CharTwo.SymbolBigComparison
import CharTwo.SymbolOrdinaryRank

/-!
# The symbol comparison with the group's own root data

All labels, normalized sections, root actions and the intermediate
finite two-sided stages use the actual torus and Borel subgroups.
The central term introduced for the ordinary stages leaves the
indexing and heights on the output unchanged.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol Vertex
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

structure OrdinaryData (d : F.Data) where
  parameters : d.RootGroups
  positive : d.PositiveHeights
  representative : d.Representative
  dense : representative.Dense
  opposes : d.Opposes
  expansion : d.Expansion
  sections : ∀ i : d.Λ, G.Induced d.weights i.val ≠ ⊥
  lower : d.OrdinaryLower

namespace OrdinaryData
variable (p : d.OrdinaryData)

abbrev cell := p.parameters.cell p.positive p.representative p.dense

variable [Algebra.FiniteType K A]

def ordinary : p.cell.Ordinary (p.expansion.opposition (p.opposes.reverses p.representative)) :=
  p.parameters.ordinary p.positive p.representative p.dense p.opposes p.expansion p.sections
    ((p.parameters.dimensionBound_iff p.positive p.representative p.dense p.opposes p.expansion).mpr
      p.lower)

include p in
theorem finite (i : F.P) : Module.Finite K (G.Induced d.weights i) := p.ordinary.finite i

variable [CharP K 2] {c : G.Arc K} [IsDomain A] [IsReduced ↥(Puncture G.polyD)]
  (h : p.cell.TestOrbit c) (s : G.Smooth) (perfect : ∀ x : K, ∃ y, y^2 = x)

include perfect in
theorem section_bijective : Function.Bijective (c.orbit.sectionMap s h.dense.dominant) :=
  p.ordinary.section_bijective h s perfect

include perfect s in
theorem target_size (n : ℕ) :
    Module.finrank K (c.target h.tangent p.cell.split n) = ∑ m ∈ Finset.range n,
      ∑ i : p.expansion.row m, Module.finrank K (G.Induced d.weights i.val.val) :=
  p.ordinary.target_size h s perfect n

def symbolIso (high : SectionHigh G.polyD) : G.SymbolIso s :=
  p.ordinary.symbolIso h s perfect high

end OrdinaryData
end
end CharTwo.AffineGroup.Flag.Data
