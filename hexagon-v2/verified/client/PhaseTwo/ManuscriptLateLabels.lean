import PhaseTwo.ManuscriptLateColumnPositions

/-! # Proposition 12.1, exponents of the initial monomial

One variable records each free matrix position and another records
each column of the frame. The pivots normalized to one leave no
exponent. Their multiplicities will follow from the column lengths.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
variable {w v : Word n} {t j : ℕ}

abbrev Var (n : ℕ) := Sum (Letter n × ℕ) ℕ
abbrev Exponent (n : ℕ) := Var n →₀ ℕ

def entryMark (a : Letter n) (j : ℕ) : Exponent n :=
  if a.val = 2*j then 0 else Finsupp.single (.inl (a,j)) 1

def diagonalMark (n j : ℕ) : Exponent n := Finsupp.single (.inr j) 1

def mark (I : Col n) : Exponent n := ∑ a ∈ I, entryMark a (position I a)
def shape (n m : ℕ) : Exponent n := ∑ j ∈ range m, diagonalMark n j
def label (I H : Col n) := mark I + (shape n I.card + mark H)

def signature (w : Word n) := (w.map fun x => label x.1 x.2).sum

theorem shape_diag (n m j : ℕ) :
    shape n m (.inr j) = if j < m then 1 else 0 := by
  simp [shape,diagonalMark,Finset.sum_apply',Finsupp.single_apply,eq_comm]

theorem shape_entry (m : ℕ) (a : Letter n) (j : ℕ) :
    shape n m (.inl (a,j)) = 0 := by
  simp [shape,diagonalMark,Finset.sum_apply']

theorem mark_diag (I : Col n) (j : ℕ) : mark I (.inr j) = 0 := by
  rw [mark,Finset.sum_apply']
  apply sum_eq_zero
  intro a _
  unfold entryMark
  split <;> simp

def occurs (I : Col n) (a : Letter n) (j : ℕ) : ℕ :=
  if a ∈ I ∧ position I a = j then 1 else 0

theorem mark_entry (I : Col n) (a : Letter n) (j : ℕ) (ha : a.val ≠ 2*j) :
    mark I (.inl (a,j)) = occurs I a j := by
  rw [mark,Finset.sum_apply']
  by_cases hi : a ∈ I
  · rw [sum_eq_single_of_mem a hi]
    · by_cases hp : position I a = j
      · simp [entryMark,occurs,hi,hp,ha]
      unfold entryMark
      split <;> simp [occurs,hi,hp,Ne.symm hp]
    intro b _ hb
    unfold entryMark
    split <;> simp [Ne.symm hb]
  rw [occurs,ite_eq_right (fun h => hi h.1)]
  apply sum_eq_zero
  intro b hb
  have hne : b ≠ a := fun h => hi (h ▸ hb)
  unfold entryMark
  split <;> simp [Ne.symm hne]

def total (l : List (Col n)) (g : Col n → ℕ) := (l.map g).sum

theorem signature_diag (hw : Legal w) (j : ℕ) :
    total (columns w) (fun I => if j < I.card then 1 else 0) =
    2 * signature w (.inr j) := by
  induction w with
  | nil => simp [columns,signature,total]
  | cons x w ih =>
    obtain ⟨⟨_,hc⟩,h⟩ := (legal_cons _).mp hw
    have hh := ih h
    rw [show columns (x::w) = x.1 :: x.2 :: columns w from rfl,
      show signature (x::w) = label x.1 x.2 + signature w from rfl]
    simp only [total,List.map_cons,List.sum_cons,label,Finsupp.add_apply,mark_diag,shape_diag,hc] at *
    omega

theorem signature_entry (w : Word n) (a : Letter n) (j : ℕ) (ha : a.val ≠ 2*j) :
    total (columns w) (fun I => occurs I a j) = signature w (.inl (a,j)) := by
  induction w with
  | nil => simp [columns,signature,total]
  | cons x w ih =>
    rw [show columns (x::w) = x.1 :: x.2 :: columns w from rfl,
      show signature (x::w) = label x.1 x.2 + signature w from rfl]
    simp only [total,List.map_cons,List.sum_cons,label,Finsupp.add_apply,mark_entry _ a j ha,
      shape_entry] at *
    omega

end
end PhaseTwo.ManuscriptLate.Minors
