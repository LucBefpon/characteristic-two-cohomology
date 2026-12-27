import PhaseTwo.ManuscriptLateSpinCover
import PhaseTwo.ManuscriptLateSpinLift

/-! # Corollaries 12.4 and 12.5, interleaving the matrix coordinates of the restricted square -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}
open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}

def matrix (x : G.lie) : Pf.Mat n K :=
  Matrix.of fun i j => M.P x ((Sp.order n).symm i) ((Sp.order n).symm j)
def row (x : G.lie) : SO.Vec n K := fun i => M.v x ((Sp.order n).symm i)
def op (x : G.lie) : SO.End n alt K := SO.operator alt (M.matrix x) (M.row x)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem mat_place (x : G.lie) (a b : Slot n) :
    M.matrix x (Sp.place a) (Sp.place b) = M.P x a b := by
  change M.P x ((Sp.order n).symm (Sp.order n a)) ((Sp.order n).symm (Sp.order n b)) = _
  simp

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem row_place (x : G.lie) (a : Slot n) :
    M.row x (Sp.place a) = M.v x a := (congrArg (M.v x) ((Sp.order n).symm_apply_apply a))

theorem alt_P (x : G.lie) : Pf.Alternating (M.matrix x) :=
  ⟨fun _ _ => M.P_symm x _ _,fun _ => M.P_diag x _⟩

theorem alt_v (x : G.lie) (he : alt = true) : M.row x = 0 :=
  funext fun _ => M.v_even he x _

theorem op_lie (x : G.lie) : SO.Lie (M.op x) :=
  (SO.lie_coordinates _).mpr ⟨_,_,M.alt_P x,M.alt_v x,rfl⟩

theorem mat_square (x : G.lie) :
    M.matrix (G.rsq x) = M.matrix x * sympJ K n * M.matrix x := by
  ext i j
  obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 i
  obtain ⟨b,rfl⟩ := (Sp.place_bijective n).2 j
  rw [Pf.mul_matrix,M.mat_place,M.P_square,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_bool]
  change M.P x a (e k) * M.P x (f k) b + M.P x a (f k) * M.P x (e k) b =
    M.matrix x (Sp.place a) (Sp.place (e k)) * M.matrix x (Sp.place (f k)) (Sp.place b) +
    M.matrix x (Sp.place a) (Sp.place (f k)) * M.matrix x (Sp.place (e k)) (Sp.place b)
  simp only [M.mat_place]

theorem row_square (x : G.lie) :
    M.row (G.rsq x) = (M.matrix x * sympJ K n).mulVec (M.row x) := by
  funext i
  obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 i
  rw [Pf.mul_vector,M.row_place,M.v_square,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_bool]
  change M.v x (e k) * M.P x (f k) a + M.v x (f k) * M.P x (e k) a =
    M.matrix x (Sp.place a) (Sp.place (e k)) * M.row x (Sp.place (f k)) +
    M.matrix x (Sp.place a) (Sp.place (f k)) * M.row x (Sp.place (e k))
  simp only [M.mat_place,M.row_place]
  rw [M.P_symm x (f k) a,M.P_symm x (e k) a]
  ring

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem entry_Q (x : G.lie) : Spin.quadratic (M.matrix x) (M.row x) = M.Q x := by
  rw [Spin.quadratic,Spin.scalar,SO.quad,Q,quad,half]
  have he : Minors.e (n := n) = Sp.place ∘ e := rfl
  have hf : Minors.f (n := n) = Sp.place ∘ f := rfl
  simp only [he,hf,Function.comp_apply,M.mat_place,M.row_place]

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
