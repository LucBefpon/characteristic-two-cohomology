import PhaseTwo.ACInduction

/-! # B₃ and D₄ with a distinguished outer node -/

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


/-- Unified notation for the spin weight in type B₃ and any one of the
three outer weights in type D₄. In B₃ the two nodes `i` and `j` coincide. -/
structure SpinFrame (d : F.Data) (i m j k : Node d) : Prop where
  all : ∀ z : Node d, z = i ∨ z = m ∨ z = j ∨ z = k
  ik : i ≠ k
  jk : j ≠ k
  im : off d i m = 1
  jm : off d j m = 1
  km : off d k m = 1
  mi : off d m i = if i = j then 2 else 1
  mj : off d m j = if i = j then 2 else 1
  mk' : off d m k = 1
  zero_ij : off d i j = 0
  zero_ik : off d i k = 0
  zero_jk : off d j k = 0

def Fundamental (d : F.Data) (i : Node d) (lam : F.P) : Prop :=
  ∀ z : Node d, Lattice.pair lam (d.coroot z.val) = if i = z then 1 else 0

/-- All three cyclic positions of the selected first node use the same
ordered product of root elements. In B₃ the coincident nodes occur once. -/
def SpinOrder {d : F.Data} (i j k : Node d) (L : List (Node d)) : Prop :=
  (i = j ∧ L = [i,k]) ∨ (i ≠ j ∧ (L = [i,j,k] ∨ L = [j,i,k] ∨ L = [j,k,i]))

def SpinWeight (d : F.Data) (m : Node d) (L : List (Node d)) (lam : F.P) : Prop :=
  ∃ i j k : Node d, SpinFrame d i m j k ∧ SpinOrder i j k L ∧ Fundamental d i lam

def CentralWeight (d : F.Data) (lam : F.P) : Prop :=
  ∀ i : Node d, Lattice.pair lam (d.coroot i.val) = 0

def Separates (d : F.Data) (W : F.P → Prop) : Prop :=
  ∀ χ : F.P →+ K, (∀ x, CentralWeight d x → χ x = 0) →
    (∀ x, W x → Kills d χ x) → ∀ x, χ x = 0

def SpinData (d : F.Data) : Prop :=
  ∃ (m : Node d) (L : List (Node d)), (∃ x, SpinWeight d m L x) ∧
    Separates d (SpinWeight d m L)

def Hexagon (d : F.Data) (s m : Node d) : Prop :=
  (∀ i : Node d, i = s ∨ i = m) ∧ off d s m = 1 ∧ off d m s = 3

end
end CharTwo.PhaseTwo.AC
