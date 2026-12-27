import CharTwo.LocalCascadeMap
import CharTwo.SymbolRankOneGauss

/-!
# The torus and the equation for the perpendicular subgroup

The torus may be the full original torus. Its tangent space is the
kernel of the differential of the selected root on the original torus.
A single invariant function cuts it out there, on points and tangents.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

structure LeviInput (p : d.RootGroups) (a : F.P) where
  rank : ℕ
  S : G.Torus rank
  restrict : F.P →ₗ[ℤ] Lattice rank
  incl : ∀ t, ∃ u, F.T.τ u = S.τ t ∧ ∀ b, character b u = character (restrict b) t
  inj : ∀ b, Lattice.pair b (d.coroot a) = 0 → restrict b = 0 → b = 0
  coroot : ∀ b ∈ d.perp d.roots a, ∃ y : Lattice rank,
    ∀ z : Kˣ, S.τ (cocharacter y z) = F.T.τ (cocharacter (d.coroot b) z)
  tangent : subgroupLie S.τ.range = F.toralKernel a
  c : A
  origin : G.ε c = 1
  torus : ∀ t, G.regularR (S.τ t) c = c
  upper : ∀ b (hb : b ∈ d.perp d.roots a) x,
    G.regularR ((p.root b (Finset.mem_filter.mp hb).1).plus.u x) c = c
  lower : ∀ b (hb : b ∈ d.perp d.roots a) x,
    G.regularR ((p.root b (Finset.mem_filter.mp hb).1).minus.u x) c = c
  points : ∀ x ∈ F.T.τ.range, x.eval c = 1 → x ∈ S.τ.range
  cuts : subgroupLie F.T.τ.range ⊓ LinearMap.ker (G.jetCovector c) ≤ F.toralKernel a

end
end CharTwo.AffineGroup.Flag.Data
