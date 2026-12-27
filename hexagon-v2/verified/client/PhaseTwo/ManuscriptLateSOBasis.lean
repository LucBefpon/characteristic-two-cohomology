import PhaseTwo.ManuscriptLateSOTangent

/-! # Corollary 12.4, the two Lagrangian coordinates of the quadratic space -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select)
abbrev Small (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def E (n : ℕ) (R : Type) [CommRing R] : Rect n R := (select n R).transpose
def F (n : ℕ) (R : Type) [CommRing R] : Rect n R := sympJ R n * E n R

theorem E_entry (a : Letter n) (j : Fin n) :
    E n R a j = if a = e j then 1 else 0 := rfl

theorem F_entry (a : Letter n) (j : Fin n) :
    F n R a j = if a = f j then 1 else 0 := by
  rw [F,Matrix.mul_apply]
  simp only [E_entry,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [Pf.j_symmetric,Pf.e_entry]

theorem E_select (x : Vec n R) (i : Fin n) : (E n R).transpose.mulVec x i = x (e i) := by
  simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply,E_entry,ite_mul]

theorem F_select (x : Vec n R) (i : Fin n) : (F n R).transpose.mulVec x i = x (f i) := by
  simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply,F_entry,ite_mul]

theorem quad_split (x : Vec n R) :
    quad x = (E n R).transpose.mulVec x ⬝ᵥ (F n R).transpose.mulVec x := by
  simp only [dotProduct,E_select,F_select,quad]

theorem ee (n : ℕ) (R : Type) [CommRing R] : (E n R).transpose * E n R = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp [Matrix.transpose_apply,E_entry,Pf.e_inj,eq_comm]

theorem ef (n : ℕ) (R : Type) [CommRing R] : (E n R).transpose * F n R = 0 := by
  rw [F,← Matrix.mul_assoc,E,Matrix.transpose_transpose,Pf.select_iso]

theorem fe (n : ℕ) (R : Type) [CommRing R] : (F n R).transpose * E n R = 0 := by
  have h := congrArg Matrix.transpose (ef n R)
  rwa [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] at h

theorem ff (n : ℕ) (R : Type) [CommRing R] : (F n R).transpose * F n R = 1 := by
  rw [F,Matrix.transpose_mul,Sp.transpose,Matrix.mul_assoc,← Matrix.mul_assoc (sympJ R n),
    Sp.square,Matrix.one_mul,ee]

theorem j_split (n : ℕ) (R : Type) [CommRing R] :
    E n R * (F n R).transpose + F n R * (E n R).transpose = sympJ R n := by
  ext i j
  rcases letter i with h|h <;> rw [h,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  · simp only [E_entry,F_entry,Pf.e_entry,ite_mul,Pf.e_inj,e_ne_f,Matrix.transpose_apply,
      one_mul,zero_mul,ite_false,sum_const_zero,add_zero,sum_ite_eq,mem_univ,ite_true]
  simp only [E_entry,F_entry,Pf.f_entry,ite_mul,Pf.f_inj,(e_ne_f _ _).symm,Matrix.transpose_apply,
    one_mul,zero_mul,ite_false,sum_const_zero,zero_add,sum_ite_eq,mem_univ,ite_true]

theorem split_id (n : ℕ) (R : Type) [CommRing R] :
    E n R * (E n R).transpose + F n R * (F n R).transpose = 1 := by
  have he := congrArg (fun M => sympJ R n * M) (j_split n R)
  have hf : sympJ R n * F n R = E n R := by rw [F,← Matrix.mul_assoc,Sp.square,Matrix.one_mul]
  simp only [Matrix.mul_add,← Matrix.mul_assoc,hf,Sp.square] at he
  exact (add_comm _ _).trans he

theorem q_columns (Y : Rect n R) (i : Fin n) :
    quad (Y.col i) = ((E n R).transpose * Y).col i ⬝ᵥ ((F n R).transpose * Y).col i := by
  rw [quad_split]
  rfl

theorem on_columns (Y : Matrix (Letter n) α R) :
    Y.transpose * sympJ R n * Y =
      ((E n R).transpose * Y).transpose * ((F n R).transpose * Y) +
      ((F n R).transpose * Y).transpose * ((E n R).transpose * Y) := by
  rw [← j_split,Matrix.mul_add,Matrix.add_mul]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

end
end PhaseTwo.ManuscriptLate.SO
