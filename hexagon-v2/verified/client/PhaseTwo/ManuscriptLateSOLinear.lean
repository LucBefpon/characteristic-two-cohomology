import PhaseTwo.ManuscriptLateSOForm

/-! # Corollary 12.4, the infinitesimal quadratic-form equations

At the identity the special orthogonal group preserves the form and
fixes the polar radical. In even dimension the radical condition is
vacant. These linear equations characterize exactly the displayed
matrices without any choice in the two sets of coordinates.
-/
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

def LinearTest (T : End n alt R) : Prop :=
  (∀ i t, T i (.inr t) = 0) ∧
  ∀ x : Space n alt R, polar (x ∘ Sum.inl) (T.mulVec x ∘ Sum.inl) = 0

theorem restrict_mulVec (x : Space n alt R) :
    (restrict n alt R).mulVec x = (sympJ R n).mulVec (x ∘ Sum.inl) := by
  ext i
  simp [restrict,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

theorem operator_left (P : Mat n R) (v : Vec n R) (x : Space n alt R) :
    (operator alt P v).mulVec x ∘ Sum.inl =
      P.mulVec ((sympJ R n).mulVec (x ∘ Sum.inl)) := by
  rw [operator,← Matrix.mulVec_mulVec,restrict_mulVec]
  rfl

theorem operator_right (P : Mat n R) (v : Vec n R) (x : Space n alt R) (i : Tail alt) :
    (operator alt P v).mulVec x (.inr i) = v ⬝ᵥ (sympJ R n).mulVec (x ∘ Sum.inl) := by
  rw [operator,← Matrix.mulVec_mulVec,restrict_mulVec]
  rfl

theorem operator_pairing (P : Mat n R) (v : Vec n R) (x : Space n alt R) :
    polar (x ∘ Sum.inl) ((operator alt P v).mulVec x ∘ Sum.inl) =
      let y := (sympJ R n).mulVec (x ∘ Sum.inl)
      y ⬝ᵥ P.mulVec y := by
  rw [operator_left,polar_symm,polar,dotProduct_comm]

def rows (T : End n alt R) : Matrix (Index n alt) (Letter n) R :=
  T * stack alt (sympJ R n) 0

def matrix (T : End n alt R) : Mat n R := (rows T).submatrix Sum.inl id

def vector : {b : Bool} → End n b R → Vec n R
  | true, _ => 0
  | false, T => rows T (.inr ⟨0,by decide⟩)

theorem vector_even (T : End n alt R) (h : alt = true) : vector T = 0 := by
  subst alt
  rfl

theorem rows_eq (T : End n alt R) : rows T = stack alt (matrix T) (vector T) := by
  ext i j
  cases i with
  | inl => rfl
  | inr i =>
    cases alt
    · rw [show i = ⟨0,by decide⟩ by exact Subsingleton.elim (α := Fin 1) _ _]
      rfl
    exact Fin.elim0 i

theorem recover {T : End n alt R} (ht : ∀ i t, T i (.inr t) = 0) :
    operator alt (matrix T) (vector T) = T := by
  rw [operator,← rows_eq,rows]
  have he (i : Index n alt) (j : Letter n) :
      (T * stack alt (sympJ R n) 0) i j =
        (T.submatrix id Sum.inl * sympJ R n) i j := by
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,ht,zero_mul,sum_const_zero,add_zero]
    rfl
  ext i j
  cases j with
  | inl j =>
    have h := congrArg (fun m : Matrix (Index n alt) (Letter n) R => m i j)
      ((Matrix.mul_assoc (T.submatrix id Sum.inl) (sympJ R n) (sympJ R n)).trans
        (by rw [Sp.square,Matrix.mul_one] : _ = T.submatrix id Sum.inl))
    simp only [Matrix.mul_apply,he] at h ⊢
    exact h
  | inr j => simp [Matrix.mul_apply,restrict,ht]

theorem recover_pair (P : Mat n R) (hv : alt = true → v = 0) :
    matrix (operator alt P v) = P ∧ vector (operator alt P v) = v := by
  have he : rows (operator alt P v) = stack alt P v := by
    rw [rows,operator,Matrix.mul_assoc,section_eq,Matrix.mul_one]
  constructor
  · rw [matrix,he]; rfl
  cases alt
  · rw [vector,he]; rfl
  exact (hv rfl).symm

variable [CharP R 2]

theorem alt_iff (P : Mat n R) : Alternating P ↔ ∀ x : Vec n R, x ⬝ᵥ P.mulVec x = 0 := by
  refine ⟨fun h x => null_pairing h x,fun h => ?_⟩
  have hd (i : Letter n) := h (Pi.single i 1)
  simp only [Matrix.mulVec_single_one,single_dotProduct,one_mul,Matrix.col_apply] at hd
  refine ⟨fun i j => ?_,hd⟩
  have he := h (Pi.single i 1 + Pi.single j 1)
  rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add] at he
  simp only [Matrix.mulVec_single_one,single_dotProduct,one_mul,Matrix.col_apply,hd,zero_add,add_zero] at he
  exact add_left_cancel ((CharTwo.add_self_eq_zero _).trans he.symm)

theorem linear_iff (T : End n alt R) :
    LinearTest T ↔ ∃ (P : Mat n R) (v : Vec n R), Alternating P ∧
      (alt = true → v = 0) ∧ operator alt P v = T := by
  constructor
  · rintro ⟨hr,hp⟩
    refine ⟨matrix T,vector T,(alt_iff _).mpr ?_,vector_even T,recover hr⟩
    intro x
    have he := hp (Sum.elim ((sympJ R n).mulVec x) 0)
    rw [← recover hr,operator_pairing] at he
    change (sympJ R n).mulVec ((sympJ R n).mulVec x) ⬝ᵥ
      (matrix T).mulVec ((sympJ R n).mulVec ((sympJ R n).mulVec x)) = 0 at he
    rwa [Matrix.mulVec_mulVec,Sp.square,Matrix.one_mulVec] at he
  rintro ⟨P,v,ha,_,rfl⟩
  refine ⟨fun i j => by simp [operator,restrict,Matrix.mul_apply],fun x => ?_⟩
  rw [operator_pairing]
  exact null_pairing ha _

end
end PhaseTwo.ManuscriptLate.SO
