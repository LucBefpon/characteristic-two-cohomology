import PhaseTwo.ManuscriptLatePfOrdinary
import PhaseTwo.ManuscriptLateSpMatrix

/-! # Proposition 12.1, symplectic completion over the coefficient ring

The chosen triangular frame admits a dual frame over the polynomial
ring itself. This permits testing infinitesimal invariance on the
entire leading-term family.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
abbrev Rect (n : ℕ) (R : Type) := Matrix (Letter n) (Fin n) R
variable {Y W : Rect n R}

def select (n : ℕ) (R : Type) [CommRing R] : Matrix (Fin n) (Letter n) R :=
  Matrix.of fun i a => if a = e i then 1 else 0

theorem select_mul (Y : Rect n R) (i j : Fin n) :
    (select n R * Y) i j = Y (e i) j := by
  simp [Matrix.mul_apply,select,ite_mul]

theorem select_iso (n : ℕ) (R : Type) [CommRing R] :
    select n R * sympJ R n * (select n R).transpose = 0 := by
  ext i j
  have he (a : Letter n) : (select n R * sympJ R n) i a = sympJ R n (e i) a := by
    simp [Matrix.mul_apply,select,ite_mul]
  rw [Matrix.mul_apply]
  simp only [he,Matrix.transpose_apply]
  simp [e_entry,select,e_ne_f]

theorem complement_frame (h : IsUnit (select n R * Y).det) :
    ∃ W : Rect n R, W.transpose * sympJ R n * Y = 1 ∧ W.transpose * sympJ R n * W = 0 := by
  let A := (select n R * Y)⁻¹
  let B := A * select n R
  let W := sympJ R n * B.transpose
  have hl : W.transpose * sympJ R n = B := by
    rw [show W = _ from rfl,Matrix.transpose_mul,Matrix.transpose_transpose,Sp.transpose,
      Matrix.mul_assoc,Sp.square,Matrix.mul_one]
  refine ⟨W,by rw [hl]; exact (Matrix.mul_assoc _ _ _).trans (Matrix.nonsing_inv_mul _ h),?_⟩
  rw [hl]
  change (A * select n R) * (sympJ R n * (A * select n R).transpose) = 0
  rw [Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A,Matrix.mul_assoc A,
    ← Matrix.mul_assoc _ (select n R).transpose,select_iso,Matrix.zero_mul,Matrix.mul_zero]

def pack (Y W : Rect n R) : Mat n R :=
  Matrix.of fun a b => if b = e (idx b) then Y a (idx b) else W a (idx b)

omit [CommRing R] in
theorem pack_e (Y W : Rect n R) (a : Letter n) (i : Fin n) : pack Y W a (e i) = Y a i := by
  simp [pack,idx_e]

omit [CommRing R] in
theorem pack_f (Y W : Rect n R) (a : Letter n) (i : Fin n) : pack Y W a (f i) = W a i := by
  simp [pack,idx_f,(e_ne_f i i).symm]

theorem complete (hy : Y.transpose * sympJ R n * Y = 0)
    (hd : IsUnit (select n R * Y).det) :
    ∃ g : Sp.Mat n R, ∀ a i, g.val a (e i) = Y a i := by
  obtain ⟨W,he,hw⟩ := complement_frame hd
  have ht := congrArg Matrix.transpose he
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Sp.transpose,
    ← Matrix.mul_assoc,Matrix.transpose_one] at ht
  have hh : (pack Y W).transpose * sympJ R n * pack Y W = sympJ R n := by
    have aux (U V : Rect n R) (a b : Letter n) (i j : Fin n)
        (hu : ∀ k, pack Y W k a = U k i) (hv : ∀ k, pack Y W k b = V k j) :
        ((pack Y W).transpose * sympJ R n * pack Y W) a b =
          (U.transpose * sympJ R n * V) i j := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,hu,hv]
    ext a b
    rcases letter a with ha|ha <;> rcases letter b with hb|hb <;> rw [ha,hb]
    · rw [aux Y Y _ _ _ _ (fun _ => pack_e _ _ _ _) (fun _ => pack_e _ _ _ _),hy,
        Matrix.zero_apply,e_entry,ite_eq_right (e_ne_f _ _)]
    · rw [aux Y W _ _ _ _ (fun _ => pack_e _ _ _ _) (fun _ => pack_f _ _ _ _),ht,
        Matrix.one_apply,e_entry]
      simp only [f_inj,eq_comm]
    · rw [aux W Y _ _ _ _ (fun _ => pack_f _ _ _ _) (fun _ => pack_e _ _ _ _),he,
        Matrix.one_apply,f_entry]
      simp only [e_inj,eq_comm]
    rw [aux W W _ _ _ _ (fun _ => pack_f _ _ _ _) (fun _ => pack_f _ _ _ _),hw,
      Matrix.zero_apply,f_entry,ite_eq_right (e_ne_f _ _).symm]
  exact ⟨⟨_,hh⟩,pack_e Y W⟩

theorem frame_det (u : Letter n → Fin n → R) (h : ∀ i, u (e i) i = 1) :
    IsUnit (select n R * Frame.matrix u).det := by
  have ht : (select n R * Frame.matrix u).IsLowerTriangular := by
    intro i j h
    rw [select_mul,Frame.matrix_e,Frame.first,ite_eq_left (show i < j from h)]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [select_mul,Frame.matrix_e,Frame.first,h]

end
end PhaseTwo.ManuscriptLate.Pf
