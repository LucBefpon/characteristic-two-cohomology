import PhaseTwo.ACRankOne
import PhaseTwo.ParityHomotopy

/-!
# Homotopy test on principal minors

The values at both endpoints must be nonzero. No open-cell assumption
is made at any other point of the polynomial path.
-/
namespace PhaseTwo.Minor
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def Law (G : AffineGroup K A) : Prop :=
  ∀ {F : G.Flag} (d : F.Data) {a : F.P} {f : A} {n : ℕ},
    0 < n → d.Dominant a → F.Minor a f →
    (∀ i ∈ simpleRoots d.roots,
      Lattice.pair a (d.coroot i) = 0 ∨ Lattice.pair a (d.coroot i) = (n : ℤ)) →
    ∀ {L : Type} [Field L] [Algebra K L] (z : G.Point L[X]),
      (Point.extend (Parity.evaluate K (0 : L)) z).eval f ≠ 0 →
      (Point.extend (Parity.evaluate K (1 : L)) z).eval f ≠ 0 →
      ∃ b : L, (Point.extend (Parity.evaluate K (0 : L)) z).eval f =
        b^n * (Point.extend (Parity.evaluate K (1 : L)) z).eval f

end
end PhaseTwo.Minor
