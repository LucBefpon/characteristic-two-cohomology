import CharTwo.LocalLeviInput
import CharTwo.LocalPerpGroup

/-!
# The lower group used for arbitrary central forms

The immersion has image on tangent spaces equal to the entire
perpendicular root space plus the kernel of the chosen root
differential on the original torus. The restriction identifies the
ordered subsystem with the positive roots of the lower group.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}

structure FlatPlacement (d : F.Data) (a : F.P) where
  B : Type
  [ring : CommRing B]
  [algebra : Algebra K B]
  [finite : Algebra.FiniteType K B]
  H : AffineGroup K B
  red : H.Reductive
  E : H.Flag
  e : E.Data
  rank : e.RootRank
  reduced : e.NoDouble
  incl : H.Hom G
  closed : Function.Surjective incl.pull
  space : incl.tangent.range = d.flatSpace a
  restrict : F.P →ₗ[ℤ] E.P
  roots : d.PerpRestriction e a restrict

namespace FlatPlacement
attribute [instance] ring algebra finite
variable (P : d.FlatPlacement a)
include P

theorem smaller (g : d.DominantRoot a) : P.e.N < d.N := g.lowerN P.roots

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [IsDomain A]

theorem dimension {p : d.RootGroups} (g : d.DominantRoot a) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) : d.lowerD a = P.e.D := by
  let := P.red.domain
  let hs := P.rank.spaces P.reduced
  exact g.lowerD P.roots h ht
    ((hs.lattice P.rank.central).rank (hs.longestRepresentative P.rank.central).involutive)

end FlatPlacement
end
end CharTwo.AffineGroup.Flag.Data
