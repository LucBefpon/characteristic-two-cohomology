import PhaseTwo.ManuscriptLatePairExchange
import PhaseTwo.ManuscriptLateExteriorCut

/-! # Proposition 12.1, the Pfaffian coefficient vector

Collect all principal Pfaffians in a single vector with squarefree
indices. Its equations are the Laplace expansions about each row.
Those equations and the empty coefficient determine the vector.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}

structure Alternating (P : Matrix α α R) : Prop where
  symm : ∀ i j, P i j = P j i
  diag : ∀ i, P i i = 0

def Solves (P : Matrix α α R) (W : Grass α R) : Prop :=
  ∀ i, lower i W = line (P i) * W

variable {P : Matrix α α R} {W V : Grass α R}

theorem Solves.expand (h : Solves P W) (s : Finset α) {i : α} (hi : i ∉ s) :
    W.atSet (insert i s) = ∑ j ∈ s, P i j * W.atSet (s.erase j) := by
  rw [← laplace,← h i,lower_apply,ite_eq_right hi]

theorem Solves.unique (h : Solves P W) (k : Solves P V) (he : W.atSet ∅ = V.atSet ∅) :
    W = V := by
  ext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact he
    obtain ⟨i,hi⟩ := hs
    rw [← insert_erase hi,h.expand _ (notMem_erase _ _),k.expand _ (notMem_erase _ _)]
    refine sum_congr rfl fun j _ => ?_
    rw [ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset hi))]

theorem Solves.scale (h : Solves P W) (a : R) : Solves P (C a * W) := by
  intro i
  rw [lower_C,h i,mul_left_comm]

def changeRing (φ : R →+* S) (W : Grass α R) : Grass α S := fun s => φ (W.atSet s)

theorem Solves.map (h : Solves P W) (φ : R →+* S) :
    Solves (P.map φ) (changeRing φ W) := by
  intro i
  ext s
  have hh := congrArg (fun u : Grass α R => φ (u.atSet s)) (h i)
  rw [lower_apply,laplace,map_sum] at hh
  rw [lower_apply,laplace]
  simpa only [changeRing,Matrix.map_apply,atSet,apply_ite φ,map_zero,map_mul] using hh

theorem Solves.odd (h : Solves P W) {s : Finset α} (hs : Odd s.card) : W.atSet s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ht
    · simp at hs
    obtain ⟨i,hi⟩ := ht
    rw [← insert_erase hi,h.expand _ (notMem_erase _ _)]
    apply sum_eq_zero
    intro j hj
    rw [ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset hi)) ?_,mul_zero]
    rw [card_erase_of_mem hj,card_erase_of_mem hi]
    have hm : 0 < (s.erase i).card := card_pos.mpr ⟨j,hj⟩
    rw [card_erase_of_mem hi] at hm
    obtain ⟨m,hm'⟩ := hs
    exact ⟨m-1,by omega⟩

omit [DecidableEq α] in
theorem single_line (f g : α → R) (he : ∀ i, f i = g i) : line f = line g :=
  congrArg line (funext he)

theorem line_sum {ι : Type} (s : Finset ι) (f : ι → α → R) :
    (∑ i ∈ s, line (f i)) = line (fun j => ∑ i ∈ s, f i j) := by
  ext a
  rw [Grass.sum,line_apply]
  simp only [line_apply]
  by_cases h : a.card = 1
  · simp only [ite_eq_left h]
    rw [sum_comm]
  simp [h]

theorem line_add (f g : α → R) : line f + line g = line (fun i => f i + g i) := by
  ext a
  simp only [plus,line_apply,sum_add_distrib]
  split <;> simp

theorem line_mul (a : R) (f : α → R) : C a * line f = line (fun i => a * f i) := by
  ext s
  simp only [C_mul,line_apply]
  split <;> simp [mul_sum]

theorem line_zero : line (fun _ : α => (0:R)) = 0 := by
  ext s
  simp [line_apply,Grass.zero]
end
end PhaseTwo.ManuscriptLate.Pf
