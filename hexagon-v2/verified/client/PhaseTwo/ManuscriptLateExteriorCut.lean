import PhaseTwo.ManuscriptLateExteriorPair

/-! # Proposition 12.1, splitting off a fixed set in the exterior algebra -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
namespace Grass

def cut (A : Finset α) (x : Grass α R) : Grass α R :=
  fun s => if Disjoint A s then x.atSet (A ∪ s) else 0

theorem cut_apply (A : Finset α) (x : Grass α R) (s : Finset α) :
    (cut A x).atSet s = if Disjoint A s then x.atSet (A ∪ s) else 0 := rfl

theorem cut_empty (x : Grass α R) : cut ∅ x = x := by
  ext s
  simp [cut_apply]

theorem cut_insert {A : Finset α} {i : α} (hi : i ∉ A) (x : Grass α R) :
    cut (insert i A) x = lower i (cut A x) := by
  ext s
  simp only [lower_apply,cut_apply,disjoint_insert_left,disjoint_insert_right,hi,not_false_eq_true,
    true_and,insert_union,union_insert]
  by_cases h : i ∈ s <;> simp [h]

theorem lower_C (i : α) (a : R) (x : Grass α R) :
    lower i (C a * x) = C a * lower i x := by
  ext s
  simp only [lower_apply,C_mul]
  split <;> simp

theorem cut_line [CharP R 2] (A : Finset α) (f : α → R) (x : Grass α R) :
    cut A (line f * x) =
      (∑ i ∈ A, C (f i) * cut (A.erase i) x) + line f * cut A x := by
  induction A using Finset.induction_on with
  | empty => rw [cut_empty,cut_empty,sum_empty,zero_add]
  | insert i A hi ih =>
    rw [cut_insert hi,ih,lower_add,lower_sum,lower_line,sum_insert hi,erase_insert hi,cut_insert hi]
    have h : ∑ j ∈ A, lower i (C (f j) * cut (A.erase j) x) =
        ∑ j ∈ A, C (f j) * cut ((insert i A).erase j) x := by
      apply sum_congr rfl
      intro j hj
      have hn : i ≠ j := fun e => hi (e ▸ hj)
      rw [erase_insert_of_ne hn,cut_insert (fun h => hi (mem_of_mem_erase h)),lower_C]
    rw [h]
    abel

def mono (I : Finset α) : Grass α R := fun s => if s = I then 1 else 0

theorem mono_apply (I s : Finset α) :
    (mono I : Grass α R).atSet s = if s = I then 1 else 0 := rfl

def assemble [Fintype α] (u : Finset α → Grass α R) : Grass α R :=
  ∑ A ∈ univ.powerset, mono A * u A

theorem assemble_apply [Fintype α] (u : Finset α → Grass α R) (s : Finset α) :
    (assemble u).atSet s = ∑ A ∈ s.powerset, (u A).atSet (s \ A) := by
  simp only [assemble,Grass.sum,product,mono_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simp

theorem assemble_add [Fintype α] (u v : Finset α → Grass α R) :
    assemble (fun a => u a + v a) = assemble u + assemble v := by
  simp only [assemble,mul_add,sum_add_distrib]

theorem assemble_sum [Fintype α] {δ : Type} (t : Finset δ) (u : δ → Finset α → Grass α R) :
    assemble (fun a => ∑ i ∈ t, u i a) = ∑ i ∈ t, assemble (u i) := by
  simp only [assemble,mul_sum]
  rw [sum_comm]

theorem assemble_mul [Fintype α] (x : Grass α R) (u : Finset α → Grass α R) :
    assemble (fun a => x * u a) = x * assemble u := by
  rw [assemble,assemble,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Grass
end
end PhaseTwo.ManuscriptLate.Minors
