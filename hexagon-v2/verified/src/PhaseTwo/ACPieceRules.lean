import PhaseTwo.ACPieces

/-! # Individual simple-root matrices of the spin sections -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {i m j k : Node d} {p : d.RootGroups} {f : Vec A}

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]

theorem SpinTable.first (h : SpinTable p i m j k f) (e : i ≠ j) :
    Rule (rootAt p i) f .first := by
  constructor <;> intro t ℓ <;> funext n <;> fin_cases n <;>
    simp [sample,Piece.act,h.i7.up,h.i7.down,h.i7.raise,h.i7.lower,h.i1.up,h.i1.down,h.i1.raise,h.i1.lower,
      (h.i2 e).up,(h.i2 e).down,(h.i3 e).up,(h.i3 e).down,(h.i4 e).up,(h.i4 e).down,(h.i5 e).up,(h.i5 e).down]

theorem SpinTable.middle (h : SpinTable p i m j k f) :
    Rule (rootAt p m) f .middle := by
  constructor <;> intro t ℓ <;> funext n <;> fin_cases n <;>
    simp [sample,Piece.act,h.m6.up,h.m6.down,h.m6.raise,h.m6.lower,h.m2.up,h.m2.down,h.m2.raise,h.m2.lower,
      h.m0.up,h.m0.down,h.m3.up,h.m3.down,h.m4.up,h.m4.down,h.m7.up,h.m7.down]

theorem SpinTable.third (h : SpinTable p i m j k f) (e : i ≠ j) :
    Rule (rootAt p j) f .third := by
  constructor <;> intro t ℓ <;> funext n <;> fin_cases n <;>
    simp [sample,Piece.act,h.j5.up,h.j5.down,h.j5.raise,h.j5.lower,h.j3.up,h.j3.down,h.j3.raise,h.j3.lower,
      (h.j0 e).up,(h.j0 e).down,(h.j1 e).up,(h.j1 e).down,(h.j6 e).up,(h.j6 e).down,(h.j7 e).up,(h.j7 e).down]

theorem SpinTable.fourth (h : SpinTable p i m j k f) :
    Rule (rootAt p k) f .fourth := by
  constructor <;> intro t ℓ <;> funext n <;> fin_cases n <;>
    simp [sample,Piece.act,h.k5.up,h.k5.down,h.k5.raise,h.k5.lower,h.k4.up,h.k4.down,h.k4.raise,h.k4.lower,
      h.k0.up,h.k0.down,h.k1.up,h.k1.down,h.k6.up,h.k6.down,h.k7.up,h.k7.down]

theorem SpinTable.merged (h : SpinTable p i m j k f) (e : i = j) :
    Rule (rootAt p i) f .merged := by
  subst j
  constructor <;> intro t ℓ <;> funext n <;> fin_cases n <;>
    simp [sample,Piece.act,h.i7.up,h.i7.down,h.i7.raise,h.i7.lower,h.i1.up,h.i1.down,h.i1.raise,h.i1.lower,
      h.j5.up,h.j5.down,h.j5.raise,h.j5.lower,h.j3.up,h.j3.down,h.j3.raise,h.j3.lower]

theorem SpinTable.rule (h : SpinTable p i m j k f) (fr : SpinFrame d i m j k)
    (z : Node d) : ∃ u : Piece, Rule (rootAt p z) f u := by
  rcases fr.all z with e|e|e|e <;> subst z
  · by_cases e : i = j
    · exact ⟨_,h.merged e⟩
    exact ⟨_,h.first e⟩
  · exact ⟨_,h.middle⟩
  · by_cases e : i = j
    · subst i; exact ⟨_,h.merged rfl⟩
    exact ⟨_,h.third e⟩
  exact ⟨_,h.fourth⟩

end
end CharTwo.PhaseTwo.AC
