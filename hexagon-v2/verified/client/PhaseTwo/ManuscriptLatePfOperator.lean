import PhaseTwo.ManuscriptLatePfCuts

/-! # Proposition 12.1, commuting a line with a divided contraction

The commutator consists of the contractions leaving one unpaired
letter. Group the two letters of each plane before summing over all
planes. A repeated contraction vanishes automatically.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}

theorem sum_pairs {T : Type} [AddCommMonoid T] (A : Finset (Fin n)) (g : Letter n → T) :
    ∑ a ∈ pairs A, g a = ∑ i ∈ A, (g (e i)+g (f i)) := by
  induction A using Finset.induction_on with
  | empty => rw [pairs_empty,sum_empty,sum_empty]
  | insert i A hi ih =>
    rw [pairs_insert,sum_insert (by simp [idx_e,e_ne_f,hi]),sum_insert (by simp [idx_f,hi]),
      sum_insert hi,ih,add_assoc]

def part (u : Letter n → R) (W : Grass (Letter n) R) (i : Fin n) :=
  C (u (e i))*lower (f i) W + C (u (f i))*lower (e i) W

theorem part_overlap (u : Letter n → R) (W : Grass (Letter n) R) (i : Fin n)
    (B : Finset (Fin n)) (hi : i ∈ B) : cut (pairs B) (part u W i) = 0 := by
  rw [part,cut_add,cut_C,cut_C,overlap (by simp [idx_f,hi] : f i ∈ pairs B),
    overlap (by simp [idx_e,hi] : e i ∈ pairs B),mul_zero,mul_zero,add_zero]

theorem part_remove (u : Letter n → R) (W : Grass (Letter n) R) (A : Finset (Fin n))
    {i : Fin n} (hi : i ∈ A) :
    C (u (e i))*cut ((pairs A).erase (e i)) W +
      C (u (f i))*cut ((pairs A).erase (f i)) W =
      cut (pairs (A.erase i)) (part u W i) := by
  let B := pairs (A.erase i)
  have he : e i ∉ B := by simp [B,idx_e]
  have hf : f i ∉ B := by simp [B,idx_f]
  have h : pairs A = insert (e i) (insert (f i) B) := by
    rw [← pairs_insert,insert_erase hi]
  rw [part,cut_add,cut_C,cut_C,transmit _ _ _ he,transmit _ _ _ hf,h,
    erase_insert (by simp [he,e_ne_f]),erase_insert_of_ne (e_ne_f _ _),erase_insert hf]

variable [CharP R 2]

theorem move_line (u : Letter n → R) (W : Grass (Letter n) R) (b : ℕ) :
    contract (b+1) (line u * W) =
      contract b (∑ i, part u W i) + line u * contract (b+1) W := by
  simp only [contract,cut_line,sum_add_distrib,← mul_sum,cut_sum]
  refine congrArg (· + _) ?_
  rw [← incidence b (fun i B => cut (pairs B) (part u W i)) (part_overlap _ _)]
  apply sum_congr rfl
  intro A _
  rw [sum_pairs]
  exact sum_congr rfl fun i hi => part_remove _ _ _ hi

theorem move_orthogonal (u : Letter n → R) (W : Grass (Letter n) R)
    (h : ∑ i, part u W i = 0) (b : ℕ) :
    contract b (line u * W) = line u * contract b W := by
  cases b with
  | zero => rw [contract_zero,contract_zero]
  | succ b =>
    have hz : contract b (0 : Grass (Letter n) R) = 0 := by
      ext s
      simp [contract,Grass.sum,cut_apply,Grass.zero]
    rw [move_line,h,hz,zero_add]
end
end PhaseTwo.ManuscriptLate.Pf
