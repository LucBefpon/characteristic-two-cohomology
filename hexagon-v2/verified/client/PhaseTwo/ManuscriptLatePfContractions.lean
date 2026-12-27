import PhaseTwo.ManuscriptLatePfOperator

/-! # Proposition 12.1, the printed Pfaffian contractions

Only the matrix relations are assumed. In particular none of the
scalar coefficients vanish by hypothesis. The coefficient ring may
have nilpotents.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}

abbrev Mat (n : ℕ) (R : Type) := Matrix (Letter n) (Letter n) R
variable {P : Mat n R} {v : Letter n → R}

theorem Alternating.transpose (h : Alternating P) : P.transpose = P :=
  Matrix.ext fun i j => h.symm j i

theorem e_entry (i : Fin n) (a : Letter n) :
    sympJ R n (e i) a = if a = f i then 1 else 0 := by
  simp only [sympJ,blockAlt,Matrix.of_apply,e,f,ne_eq,Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem f_entry (i : Fin n) (a : Letter n) :
    sympJ R n (f i) a = if a = e i then 1 else 0 := by
  simp only [sympJ,blockAlt,Matrix.of_apply,e,f,ne_eq,Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem mul_vector (P : Mat n R) (v : Letter n → R) (j : Letter n) :
    (P * sympJ R n).mulVec v j = ∑ i, (P j (e i)*v (f i) + P j (f i)*v (e i)) := by
  rw [← Matrix.mulVec_mulVec]
  change ∑ a, P j a * (sympJ R n).mulVec v a = _
  rw [Minors.sum_pair]
  apply sum_congr rfl
  intro i _
  simp [Matrix.mulVec,dotProduct,e_entry,f_entry]

theorem mul_matrix (P : Mat n R) (a b : Letter n) :
    (P * sympJ R n * P) a b = ∑ i, (P a (e i)*P (f i) b + P a (f i)*P (e i) b) :=
  mul_vector P (fun j => P j b) a

variable [CharP R 2]

theorem part_zero (h : Alternating P)
    (hv : ∀ j, ∑ i, (v (e i)*P (f i) j + v (f i)*P (e i) j) = 0) :
    ∑ i, part v (vector P) i = 0 := by
  have hh := vector_solves h
  unfold Solves at hh
  simp only [part,hh,← mul_assoc,← add_mul,← sum_mul,line_mul,line_add,line_sum,hv,
    line_zero,zero_mul]

def scalar (P : Mat n R) (b : ℕ) : R :=
  ∑ A ∈ subsets n b, (vector P).atSet (pairs A)

def extended (P : Mat n R) (v : Letter n → R) : Grass (Letter n) R :=
  vector P + line v * vector P

omit [CharP R 2] in
theorem scalar_zero (P : Mat n R) : scalar P 0 = 1 := by
  simp [scalar,subsets,pairs_empty,vector_empty]

theorem contractions (h : Alternating P) (hp : P * sympJ R n * P = 0) (b : ℕ) :
    contract b (vector P) = C (scalar P b) * vector P := by
  have he := vector_solves h
  have hf : Solves P (contract b (vector P)) := by
    intro a
    rw [contract_lower,he a]
    refine move_orthogonal _ _ (part_zero h ?_) b
    intro j
    rw [← mul_matrix,hp,Matrix.zero_apply]
  apply hf.unique (he.scale (scalar P b))
  simp [contract,Grass.sum,cut_apply,C_mul,vector_empty,scalar]

theorem extended_contractions (h : Alternating P) (hp : P * sympJ R n * P = 0)
    (hv : (P * sympJ R n).mulVec v = 0) (b : ℕ) :
    contract b (extended P v) = C (scalar P b) * extended P v := by
  have hz : ∑ i, part v (vector P) i = 0 := by
    refine part_zero h fun j => ?_
    have he := congrFun hv j
    rw [mul_vector,Pi.zero_apply] at he
    refine Eq.trans (sum_congr rfl fun i _ => ?_) he
    rw [h.symm (f i) j,h.symm (e i) j,mul_comm,mul_comm (v (f i)),add_comm]
  have hadd (X Y : Grass (Letter n) R) :
      contract b (X+Y) = contract b X + contract b Y := by simp only [contract,cut_add,sum_add_distrib]
  rw [extended,hadd,move_orthogonal v _ hz,contractions h hp,mul_add,mul_left_comm (line v)]

theorem identity (h : Alternating P) (hp : P * sympJ R n * P = 0)
    (hv : (P * sympJ R n).mulVec v = 0) (b : ℕ) (I : Col n) :
    (∑ A ∈ subsets n b, if Disjoint (pairs A) I then (extended P v).atSet (pairs A ∪ I) else 0)
      = scalar P b * (extended P v).atSet I := by
  simpa only [contract,Grass.sum,cut_apply,C_mul] using
    congrArg (fun W => W.atSet I) (extended_contractions h hp hv b)
end
end PhaseTwo.ManuscriptLate.Pf
