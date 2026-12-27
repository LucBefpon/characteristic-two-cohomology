import PhaseTwo.ManuscriptLatePfFrameAction
import PhaseTwo.ManuscriptLateSpCoordinates

/-! # Proposition 12.1, conjugation of square-zero symmetric matrices -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Minors (gram RankRing frameMap witness Family)
open Pf (select Rect ordinary)
variable {r : ℕ}

def shifted (Z : M n R) := 1 + Z * sympJ R n
def recovered (Y : M n R) := (1 + Y) * sympJ R n

theorem shifted_map (φ : R →+* S) (Z : M n R) :
    φ.mapMatrix (shifted Z) = shifted (φ.mapMatrix Z) := by
  rw [shifted,shifted,map_add,map_one,map_mul,transport]

theorem recovered_map (φ : R →+* S) (Y : M n R) :
    φ.mapMatrix (recovered Y) = recovered (φ.mapMatrix Y) := by
  rw [recovered,recovered,map_mul,map_add,map_one,transport]

theorem shifted_mul (g : Mat n R) (Z : M n R) :
    g.val * shifted Z * (g⁻¹).val = shifted (g.val * Z * g.val.transpose) := by
  change g.val * shifted Z * Mat.reverse g = _
  rw [shifted,shifted,mul_add,mul_one,add_mul,Mat.right,Mat.reverse]
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc,mul_assoc,← mul_assoc (sympJ R n),square,one_mul]

variable [CharP R 2]

theorem twice (Y : M n R) : Y + Y = 0 := Matrix.ext fun i j =>
  CharTwo.add_self_eq_zero (Y i j)

theorem recovered_shifted (Z : M n R) : recovered (shifted Z) = Z := by
  rw [recovered,shifted,← add_assoc,twice,zero_add,mul_assoc,square,mul_one]

theorem shifted_recovered (Y : M n R) : shifted (recovered Y) = Y := by
  rw [shifted,recovered,mul_assoc,square,mul_one,← add_assoc,twice,zero_add]

theorem shifted_square {Z : M n R} (h : Z * sympJ R n * Z = 0) : shifted Z * shifted Z = 1 := by
  rw [shifted,mul_add,mul_one,add_mul,one_mul,← mul_assoc (Z * _),h,zero_mul,add_zero,
    add_assoc,twice,add_zero]

theorem shifted_form {Z : M n R} (hs : Z.transpose = Z) (h : Z * sympJ R n * Z = 0) :
    (shifted Z).transpose * sympJ R n * shifted Z = sympJ R n := by
  have he : (shifted Z).transpose * sympJ R n = sympJ R n * shifted Z := by
    rw [shifted,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,transpose,hs,
      add_mul,one_mul,mul_add,mul_one,mul_assoc]
  rw [he,mul_assoc,shifted_square h,mul_one]

def units (r : ℕ) (j : Fin n) : R := if j.val < r then 1 else 0
def origin (n r : ℕ) (R : Type) [CommRing R] := gram (select n R).transpose (units r)

omit [CharP R 2] in
theorem origin_map (φ : R →+* S) (n r : ℕ) :
    φ.mapMatrix (origin n r R) = origin n r S := by
  have hd : (Matrix.diagonal (units (R := R) (n := n) r)).map φ =
      Matrix.diagonal (units (R := S) r) := by
    ext i j
    simp [Matrix.diagonal_apply,units,apply_ite φ]
  have he : (select n R).map φ = select n S := by ext; simp [select]
  unfold origin gram
  simp only [RingHom.mapMatrix_apply,Matrix.map_mul,Matrix.transpose_map,hd,he]

omit [CharP R 2] in
theorem origin_square (n r : ℕ) (R : Type) [CommRing R] :
    origin n r R * sympJ R n * origin n r R = 0 :=
  Minors.gram_isotropic _ _ (by rw [Matrix.transpose_transpose,Pf.select_iso])

omit [CharP R 2] in
theorem origin_mul (g : Mat n R) (r : ℕ) : g.val * origin n r R * g.val.transpose =
    gram (g.val * (select n R).transpose) (units r) := by
  simp only [origin,gram,Matrix.transpose_mul,Matrix.mul_assoc]

theorem origin_rank (g : Mat n R) (r : ℕ) :
    let Z := g.val * origin n r R * g.val.transpose
    Z.transpose = Z ∧ Z * sympJ R n * Z = 0 ∧ Minors.Cut r Z := by
  rw [origin_mul]
  refine ⟨Minors.gram_transpose _ _,Minors.gram_isotropic _ _ ?_,Minors.gram_cut _ _ ?_⟩
  · rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc g.val.transpose,← Matrix.mul_assoc (g.val.transpose * _),g.property,
      ← Matrix.mul_assoc,Pf.select_iso]
  exact fun i hi => ite_eq_right (not_lt.mpr hi)

end
end PhaseTwo.ManuscriptLate.Sp
