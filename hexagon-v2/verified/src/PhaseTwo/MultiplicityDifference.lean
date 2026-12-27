import CharTwo.SymbolCount

/-!
# Finite differences of Hilbert functions

A numerical polynomial is a sequence whose sufficiently high forward
difference eventually vanishes. Its normalized leading coefficient is
the nonzero constant reached by the last nonvanishing difference.
No rational interpolation is needed for this definition.
-/
namespace PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false

abbrev Sequence := ℕ → ℤ

def diff : ℕ → Sequence → Sequence
  | 0, f => f
  | d+1, f => fun n => diff d f (n+1) - diff d f n

theorem diff_add (d : ℕ) (f g : Sequence) (n : ℕ) :
    diff d (fun m => f m + g m) n = diff d f n + diff d g n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp only [diff,ih]; omega

theorem diff_sub (d : ℕ) (f g : Sequence) (n : ℕ) :
    diff d (fun m => f m - g m) n = diff d f n - diff d g n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp only [diff,ih]; omega

theorem diff_shift (d k : ℕ) (f : Sequence) (n : ℕ) :
    diff d (fun m => f (m+k)) n = diff d f (n+k) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp only [diff,ih,Nat.add_right_comm n 1 k]

theorem diff_derivative (d : ℕ) (f : Sequence) (n : ℕ) :
    diff d (fun m => f (m+1) - f m) n = diff (d+1) f n := by
  rw [diff_sub,diff_shift]
  rfl

def Reaches (f : Sequence) (d : ℕ) (e : ℤ) : Prop :=
  ∃ N, ∀ n ≥ N, diff d f n = e

def Numerical (f : Sequence) : Prop := ∃ d, Reaches f d 0

variable {f g : Sequence} {d l : ℕ} {e b : ℤ}

theorem Reaches.constant (h : Reaches f d e) (h' : Reaches f d b) : e = b := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := h'
  exact (hN _ (le_max_left N M)).symm.trans (hM _ (le_max_right N M))

theorem Reaches.next (h : Reaches f d e) : Reaches f (d+1) 0 := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn => by simp only [diff,hN (n+1) (by omega),hN n hn,sub_self]⟩

theorem Reaches.increase (h : Reaches f d 0) (hl : d ≤ l) : Reaches f l 0 := by
  induction l,hl using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.next

theorem Reaches.previous (h : Reaches f (d+1) 0) : ∃ c, Reaches f d c := by
  obtain ⟨N,hN⟩ := h
  refine ⟨diff d f N,N,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (sub_eq_zero.mp (hN n hn)).trans ih

theorem Reaches.shift_iff (k : ℕ) :
    Reaches (fun n => f (n+k)) d e ↔ Reaches f d e := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N+k,fun n hn => ?_⟩
    have h := hN (n-k) (by omega)
    rwa [diff_shift,Nat.sub_add_cancel (by omega : k ≤ n)] at h
  rintro ⟨N,hN⟩
  exact ⟨N,fun n hn => by rw [diff_shift,hN _ (by omega)]⟩

theorem Reaches.add (h : Reaches f d e) (h' : Reaches g d b) :
    Reaches (fun n => f n + g n) d (e+b) := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := h'
  exact ⟨max N M,fun n hn => by rw [diff_add,hN _ (by omega),hM _ (by omega)]⟩

theorem Reaches.sub (h : Reaches f d e) (h' : Reaches g d b) :
    Reaches (fun n => f n - g n) d (e-b) := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := h'
  exact ⟨max N M,fun n hn => by rw [diff_sub,hN _ (by omega),hM _ (by omega)]⟩

theorem Numerical.add (h : Numerical f) (h' : Numerical g) :
    Numerical (fun n => f n + g n) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨max d l,?_⟩
  simpa using (hd.increase (le_max_left d l)).add (hl.increase (le_max_right d l))

theorem Numerical.shift_iff (k : ℕ) :
    Numerical (fun n => f (n+k)) ↔ Numerical f := by
  unfold Numerical
  exact exists_congr fun _ => Reaches.shift_iff k

theorem Numerical.of_derivative (h : Numerical (fun n => f (n+1) - f n)) : Numerical f := by
  obtain ⟨d,N,hN⟩ := h
  exact ⟨d+1,N,fun n hn => by rw [← diff_derivative,hN n hn]⟩

end
end PhaseTwo.Multiplicity
