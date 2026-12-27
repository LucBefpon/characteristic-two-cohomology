import CharTwo.LocalLeviInput

/-! # Restriction on the characters of the perpendicular subsystem -/
namespace CharTwo.AffineGroup.Flag.Data.LeviInput
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups} {a : F.P}

def Full (L : LeviInput p a) : Prop :=
  ∀ t : TorusPoints K F.rank, ∃ s : TorusPoints K L.rank, ∀ b ∈ d.perp d.roots a,
    character (L.restrict b) s = character b t

end CharTwo.AffineGroup.Flag.Data.LeviInput
