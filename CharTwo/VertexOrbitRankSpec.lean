import CharTwo.SymbolOrbitRanksMaps
import CharTwo.VertexOrbitRankDifferential
import CharTwo.VertexOrbitRankLinear

/-!
# The differential rank statement for the two compatible orbit points

Each row includes its rank on the Lie algebra, equality of the image
after restriction to the Borel, and thus the same rank on the Borel.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} (d : F.Data)

theorem f_le_D : d.f ≤ d.D := by
  unfold f D
  omega

theorem D_sub_f (ht : d.t₀ ≤ d.r) : d.D - d.f = d.N + d.t₀ := by
  unfold D f
  omega

variable [CharP K 2] [Algebra.FiniteType K A]

structure OrbitRanks (s : G.Smooth) (n : G.Point K) (hn : n^2 = 1)
    (x : G.lie) (hx : G.rsq x = 0) : Prop where
  group : OrbitRank.Full ((G.involutionAction s).orbitDifferential (involutionEval n hn))
    (subgroupLie F.plus) (d.D - d.f)
  lie : OrbitRank.Full ((G.coneAction s).orbitDifferential (coneEval x hx))
    (subgroupLie F.plus) (d.D - d.f)

end
end CharTwo.AffineGroup.Flag.Data
