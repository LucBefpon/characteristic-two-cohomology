import PhaseTwo.ACSpinTable

/-! # Simple matrices of the eight-dimensional orthogonal module -/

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


inductive Piece where
  | first | middle | third | fourth | merged
  deriving DecidableEq

def Piece.act (u : Piece) (positive : Bool) (t : K) (x : Vec K) : Vec K :=
  match u, positive with
  | .first, false => ![x 0,x 1+t*x 0,x 2,x 3,x 4,x 5,x 6,x 7+t*x 6]
  | .first, true => ![x 0+t*x 1,x 1,x 2,x 3,x 4,x 5,x 6+t*x 7,x 7]
  | .middle, false => ![x 0,x 1,x 2+t*x 1,x 3,x 4,x 5,x 6+t*x 5,x 7]
  | .middle, true => ![x 0,x 1+t*x 2,x 2,x 3,x 4,x 5+t*x 6,x 6,x 7]
  | .third, false => ![x 0,x 1,x 2,x 3+t*x 2,x 4,x 5+t*x 4,x 6,x 7]
  | .third, true => ![x 0,x 1,x 2+t*x 3,x 3,x 4+t*x 5,x 5,x 6,x 7]
  | .fourth, false => ![x 0,x 1,x 2,x 3,x 4+t*x 2,x 5+t*x 3,x 6,x 7]
  | .fourth, true => ![x 0,x 1,x 2+t*x 4,x 3+t*x 5,x 4,x 5,x 6,x 7]
  | .merged, false => ![x 0,x 1+t*x 0,x 2,x 3+t*x 2,x 4,x 5+t*x 4,x 6,x 7+t*x 6]
  | .merged, true => ![x 0+t*x 1,x 1,x 2+t*x 3,x 3,x 4+t*x 5,x 5,x 6+t*x 7,x 7]

omit [IsAlgClosed K] [CharP K 2] in
theorem Piece.zero (u : Piece) (positive : Bool) (t : K) :
    u.act positive t 0 = 0 := by
  cases u <;> cases positive <;> funext i <;> fin_cases i <;> simp [Piece.act]

omit [IsAlgClosed K] in
theorem Piece.form (u : Piece) (positive : Bool) (t : K) (x : Vec K) :
    AC.form (u.act positive t x) = AC.form x := by
  cases u <;> cases positive <;> simp [Piece.act,AC.form] <;> ring_nf <;> simp

def sample (ℓ : A →ₗ[K] K) (f : Vec A) : Vec K := fun i => ℓ (f i)

structure Rule (r : d.Root a) (f : Vec A) (u : Piece) : Prop where
  up : ∀ (t : K) (ℓ : A →ₗ[K] K),
    sample (ℓ.comp (G.regularL (r.plus.u t))) f = u.act true t (sample ℓ f)
  down : ∀ (t : K) (ℓ : A →ₗ[K] K),
    sample (ℓ.comp (G.regularL (r.minus.u t))) f = u.act false t (sample ℓ f)

omit [Algebra.FiniteType K A]

theorem Rule.plus {r : d.Root a} {f : Vec A} {u : Piece} (h : Rule r f u)
    (t : K) (x : G.Point K) :
    evaluate (r.plus.u t * x) f = u.act true t (evaluate x f) := by
  funext i
  rw [evaluate,act_eval]
  exact congrFun (h.up t x.eval.toLinearMap) i

theorem Rule.minus {r : d.Root a} {f : Vec A} {u : Piece} (h : Rule r f u)
    (t : K) (x : G.Point K) :
    evaluate (r.minus.u t * x) f = u.act false t (evaluate x f) := by
  funext i
  rw [evaluate,act_eval]
  exact congrFun (h.down t x.eval.toLinearMap) i

end
end CharTwo.PhaseTwo.AC
