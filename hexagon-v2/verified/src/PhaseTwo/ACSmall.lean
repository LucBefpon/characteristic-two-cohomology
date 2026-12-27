import PhaseTwo.ACCriterion

/-!
# The three small diagrams used for the contraction test

Rows are simple roots, columns simple coroots, and `off` denotes the
absolute value of an off-diagonal Cartan entry. In each presentation
`m` denotes the long node to which all other displayed nodes are joined.
-/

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


inductive SmallDiagram (d : F.Data) : Prop where
  | g2 (s m : Node d) (all : ∀ i : Node d, i = s ∨ i = m)
      (sm : off d s m = 1) (ms : off d m s = 3)
  | b3 (i m s : Node d) (all : ∀ j : Node d, j = i ∨ j = m ∨ j = s)
      (ne : i ≠ s) (im : off d i m = 1) (mi : off d m i = 1)
      (ms : off d m s = 2) (sm : off d s m = 1) (isZero : off d i s = 0)
  | d4 (i m j k : Node d) (all : ∀ z : Node d, z = i ∨ z = m ∨ z = j ∨ z = k)
      (ne : i ≠ j ∧ i ≠ k ∧ j ≠ k)
      (im : off d i m = 1) (mi : off d m i = 1)
      (jm : off d j m = 1) (mj : off d m j = 1)
      (km : off d k m = 1) (mk : off d m k = 1)
      (ij : off d i j = 0) (ik : off d i k = 0) (jk : off d j k = 0)

end
end CharTwo.PhaseTwo.AC
