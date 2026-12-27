import PhaseTwo.ManuscriptLateSpinScalar

/-! # Corollary 12.4, varying columns of a symplectic frame independently -/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite


theorem iso (g : Sp.Mat n R) :
    (frames g).transpose * sympJ R n * frames g = 0 := by
  simp only [frames,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g.val.transpose,← Matrix.mul_assoc (g.val.transpose * _),g.property,
    ← Matrix.mul_assoc,E,
    Matrix.transpose_transpose,Pf.select_iso]

theorem dual (g : Sp.Mat n R) :
    (frames g).transpose * sympJ R n * mates g = 1 := by
  simp only [frames,mates,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g.val.transpose,← Matrix.mul_assoc (g.val.transpose * _),g.property,F,
    ← Matrix.mul_assoc (sympJ R n),Sp.square,Matrix.one_mul,ee]

theorem dual_col (g : Sp.Mat n R) (i : Fin n) :
    (frames g).transpose.mulVec ((sympJ R n).mulVec ((mates g).col i)) = Pi.single i 1 := by
  rw [Matrix.mulVec_mulVec]
  funext j
  change ((frames g).transpose * sympJ R n * mates g) j i = _
  rw [dual,Matrix.one_apply,Pi.single_apply]

theorem dual_quad (g : Sp.Mat n R) (i : Fin n) :
    polar ((frames g).col i) ((mates g).col i) = 1 := by
  exact (congrFun (dual_col g i) i).trans (Pi.single_eq_same _ _)

theorem edge_diag (r : ℕ) (i : Fin n) : edge n r R i i = 0 := by simp [edge]

theorem edge_symm (n r : ℕ) (R : Type) [CommRing R] : (edge n r R).transpose = edge n r R := by
  ext i j
  simp only [Matrix.transpose_apply,edge,Matrix.of_apply]
  split_ifs <;> grind

variable [CharP R 2]

def shear (c : Fin n → R) : Sp.Mat n R :=
  ⟨parabolic 1 1 (Matrix.diagonal c),
    parabolic_symp (by rw [Matrix.transpose_one,Matrix.one_mul]) (Matrix.diagonal_transpose _)⟩

theorem shear_zero (n : ℕ) (R : Type) [CommRing R] [CharP R 2] : shear (0 : Fin n → R) = 1 :=
  Subtype.ext (by change parabolic 1 1 (Matrix.diagonal (fun _ => 0)) = (1 : Mat n R); rw [Matrix.diagonal_zero,parabolic_one])

theorem shear_map [CharP S 2] (φ : R →+* S) (c : Fin n → R) :
    Sp.Mat.map n φ (shear c) = shear (fun i => φ (c i)) := by
  apply Subtype.ext
  change φ.mapMatrix (parabolic 1 1 _) = parabolic 1 1 _
  have h : (Matrix.diagonal c).map φ = Matrix.diagonal (fun i => φ (c i)) := by
    ext i j
    simp [Matrix.diagonal_apply,apply_ite φ]
  rw [RingHom.mapMatrix_apply,parabolic_map,h,Matrix.map_one _ (map_zero _) (map_one _)]

theorem shear_frames (g : Sp.Mat n R) (c : Fin n → R) :
    frames (g * shear c) = frames g + mates g * Matrix.diagonal c := by
  have h : (shear c).val * E n R = E n R + F n R * Matrix.diagonal c := by
    change parabolic 1 1 (Matrix.diagonal c) * E n R = _
    rw [parabolic,Matrix.one_mul,Matrix.one_mul,Matrix.add_mul,Matrix.mul_assoc,ee,Matrix.mul_one,
      Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_assoc,ee,fe,Matrix.mul_one,add_zero]
  rw [frames,Sp.Mat.mul,Matrix.mul_assoc,h,Matrix.mul_add,← Matrix.mul_assoc]; rfl

theorem shear_cols (g : Sp.Mat n R) (c : Fin n → R) (i : Fin n) :
    (frames (g * shear c)).col i = (frames g).col i + c i • (mates g).col i := by
  ext a
  rw [shear_frames,Matrix.col_apply,Matrix.add_apply,Matrix.mul_diagonal,mul_comm]
  rfl

theorem shear_quad (g : Sp.Mat n R) (c : Fin n → R) (i : Fin n) :
    quad ((frames (g * shear c)).col i) =
      quad ((frames g).col i) + c i ^ 2 * quad ((mates g).col i) + c i := by
  rw [shear_cols,quad_add,quad_smul,polar_symm,polar_smul,polar_symm,dual_quad,mul_one]

theorem shear_single (g : Sp.Mat n R) (i : Fin n) (c : R) :
    frames (g * shear (Pi.single i c)) =
      frames g + c • Matrix.vecMulVec ((mates g).col i) (Pi.single i 1) := by
  ext a b
  rw [shear_frames,Matrix.add_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.smul_apply,
    Matrix.vecMulVec_apply,Pi.single_apply,Pi.single_apply,Matrix.col_apply,smul_eq_mul]
  split <;> simp_all [mul_comm]

end
end PhaseTwo.ManuscriptLate.Spin
