import SpinVacuumIndices
import SpinDiagonalCentral

/-!
# The vacuum row and column of an infinitesimal Clifford implementer
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {R : Type} [CommRing R]
namespace Vacuum
variable {i j : Fin n} {X : Mat n R} {T : End n alt R}

theorem right_gamma (P : Mat n R) (i : Fin n) (b : Bool) (x y : Bits n) :
    (P * gamma R i b) x y = if (!(y i)) = b then P x (flip i y) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (flip i y) (Finset.mem_univ _)]
  · simp [gamma,mul_ite]
  intro z _ hz
  have he : flip i z ≠ y := fun h => hz (by rw [← h,flip_flip])
  simp [gamma,he]

theorem col_e (T : End n alt R) (i : Fin n) :
    T.mulVec (F R alt i) = (SO.rows T).col (e i) := by
  rw [SO.rows,Matrix.col_mul_eq_mulVec_col]
  congr 1
  funext x
  cases x with
  | inl j =>
    have h : sympJ R n j (e i) = sympJ R n (e i) j :=
      congrArg (fun M : Pf.Mat n R => M (e i) j) (Sp.transpose R n)
    change F R alt i (.inl j) = sympJ R n j (e i)
    simp [F,Pi.single_apply,h,Pf.e_entry]
  | inr t => exact Pi.single_eq_of_ne (by simp) _

theorem col_f (T : End n alt R) (i : Fin n) :
    T.mulVec (E R alt i) = (SO.rows T).col (f i) := by
  rw [SO.rows,Matrix.col_mul_eq_mulVec_col]
  congr 1
  funext x
  cases x with
  | inl j =>
    have h : sympJ R n j (f i) = sympJ R n (f i) j :=
      congrArg (fun M : Pf.Mat n R => M (f i) j) (Sp.transpose R n)
    change E R alt i (.inl j) = sympJ R n j (f i)
    simp [E,Pi.single_apply,h,Pf.f_entry]
  | inr t => exact Pi.single_eq_of_ne (by simp) _

theorem base_ne (i : Fin n) : base n ≠ single i :=
  fun h => Bool.false_ne_true ((congrFun h i).trans ((single_true _ _).mpr rfl))

theorem phi_tail (T : End n alt R) (a : Letter n) :
    phi ((SO.rows T).col a) (base n) (base n) = SO.vector T a := by
  have hn (i : Fin n) : flip i (base n) ≠ base n := (base_ne i).symm
  have he (i : Fin n) : term ((SO.rows T).col a) i (base n) (base n) = 0 := by
    simp [term,gamma,hn]
  simp only [phi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_apply,Matrix.sum_apply,
    he,Finset.sum_const_zero,zero_add,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
  cases alt
  · exact Fin.sum_univ_one _
  simp [Tail,SO.vector]

theorem phi_col (v : Space n alt R) (i : Fin n) :
    phi v (single i) (base n) = v (.inl (f i)) := by
  simp only [phi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.one_apply,ite_eq_right (base_ne i).symm,smul_zero,add_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [term,gamma,single,base]
  intro j _ hj
  have hu : flip j (single i) ≠ base n := by
    intro h
    have he := congrFun h i
    rw [flip_away hj.symm,(single_true _ _).mpr rfl] at he
    contradiction
  simp [term,gamma,hu]

def Tangent (X : Mat n R) (T : End n alt R) : Prop :=
  ∀ v : Space n alt R, X * phi v = phi (T.mulVec v) + phi v * X

theorem row (h : Tangent X T) {z : Bits n} (hi : z i = false) :
    X (base n) (flip i z) = phi ((SO.rows T).col (e i)) (base n) z := by
  have hh := congrArg (fun M : Mat n R => M (base n) z) (h (F R alt i))
  rw [phi_F,col_e,right_gamma,Matrix.add_apply,gamma_mul] at hh
  simpa [hi,base] using hh

theorem col [CharP R 2] (h : Tangent X T) {z : Bits n} (hi : z i = false) :
    X (flip i z) (base n) = phi ((SO.rows T).col (f i)) z (base n) := by
  have hh := congrArg (fun M : Mat n R => M z (base n)) (h (E R alt i))
  rw [phi_E,col_f,right_gamma,Matrix.add_apply,gamma_mul,ite_eq_left hi,
    ite_eq_right (by simp [base] : (!(base n i)) ≠ false)] at hh
  rw [← zero_add (X _ _),hh,add_assoc,twice R,add_zero]

theorem sparse (h : Tangent X T) (y : Bits n) (hy : y ∉ Set.range content) :
    X (base n) y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show y ≠ base n from fun e => hy ⟨.inl (.inl ()),e.symm⟩)
  let z := flip i y
  have hz : z i = false := by rw [show z = flip i y from rfl,flip_here];simpa [base] using hi
  have ho : base n ≠ z := fun e => hy ⟨.inl (.inr i),by
    change flip i (base n) = y
    rw [e];exact flip_flip i y⟩
  have ht (j : Fin n) : flip j (base n) ≠ z := by
    intro he
    have hd : flip i (single j) = y := by rw [show single j = z from he];exact flip_flip _ _
    exact hy (hd ▸ range_pair j i)
  rw [show y = flip i z from (flip_flip _ _).symm,row h hz]
  simp [phi,Matrix.sum_apply,term,gamma,ht,ho]

end Vacuum

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
