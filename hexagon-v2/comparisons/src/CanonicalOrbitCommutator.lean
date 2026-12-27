import CharTwo.VertexFPolynomialDual
import Mathlib.Data.Nat.Find

/-!
# Order of a differential operator linear over squares

In characteristic two each multiplication commutator squares to zero on
the maps linear over squares. The number of algebra generators therefore
bounds the length of any nonzero iterated commutator.
-/

namespace CanonicalOrbit.Commutator
noncomputable section
open scoped Classical
set_option autoImplicit false

variable {R K : Type} [CommRing R] {T V : R →+ R} {a b : R}

def OverSquares (T : R →+ R) : Prop := ∀ a z, T (a^2*z) = a^2*T z

def delta (a : R) (T : R →+ R) : R →+ R :=
  AddMonoidHom.mk' (fun z => T (a*z) - a*T z) (by
    intro x y
    rw [mul_add,map_add,map_add,mul_add]
    abel)

theorem delta_apply (a z : R) (T : R →+ R) : delta a T z = T (a*z) - a*T z := rfl

theorem delta_eq_zero : delta a T = 0 ↔ ∀ z, T (a*z) = a*T z := by
  constructor
  · intro h z
    exact sub_eq_zero.mp (DFunLike.congr_fun h z)
  intro h
  ext z
  exact sub_eq_zero.mpr (h z)

theorem delta_swap (a b : R) (T : R →+ R) : delta a (delta b T) = delta b (delta a T) := by
  ext z
  simp only [delta_apply, mul_left_comm b a z]
  ring

theorem delta_zero (a : R) : delta a (0 : R →+ R) = 0 := by
  rw [delta_eq_zero]
  intro z
  exact (mul_zero _).symm

theorem OverSquares.delta' (h : OverSquares T) (a : R) : OverSquares (delta a T) := by
  intro b z
  rw [delta_apply,delta_apply,mul_left_comm a,h,h,mul_sub,mul_left_comm a]

def iter (T : R →+ R) : List R → R →+ R
  | [] => T
  | a::l => delta a (iter T l)

theorem iter_cons (a : R) (T : R →+ R) (l : List R) :
    iter T (a::l) = delta a (iter T l) := rfl

theorem iter_delta (T : R →+ R) (a : R) (l : List R) :
    iter (delta a T) l = delta a (iter T l) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [iter_cons,ih,delta_swap,iter_cons]

theorem iter_perm (T : R →+ R) {l l' : List R} (h : l.Perm l') : iter T l = iter T l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [iter_cons,iter_cons,ih]
  | swap a b l => exact delta_swap b a _
  | trans _ _ ih ih' => exact ih.trans ih'

theorem iter_zero (l : List R) : iter (0 : R →+ R) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [iter_cons,ih,delta_zero]

theorem OverSquares.iter' (h : OverSquares T) (l : List R) : OverSquares (iter T l) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih.delta' x

variable [CharP R 2]

theorem OverSquares.twice (h : OverSquares T) (a : R) : delta a (delta a T) = 0 := by
  ext z
  rw [delta_apply,delta_apply,delta_apply,← mul_assoc,← sq,h]
  change a^2*T z - a*T (a*z) - a*(T (a*z) - a*T z) = 0
  calc
    _ = 2*(a^2*T z - a*T (a*z)) := by ring
    _ = 0 := by rw [show (2 : R) = 0 from CharP.cast_eq_zero R 2,zero_mul]

variable (K) [Field K] [Algebra K R] [IsAlgClosed K]

omit [CharP R 2] in
theorem OverSquares.scalars (h : OverSquares T) (c : K) (z : R) :
    T (algebraMap K R c * z) = algebraMap K R c * T z := by
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  rw [map_pow,h]

omit [CharP R 2] in
theorem detect (h : OverSquares T) (S : Finset R) (hS : Algebra.adjoin K (S : Set R) = ⊤)
    (h' : delta a T ≠ 0) : ∃ b ∈ S, delta b T ≠ 0 := by
  by_contra! hz
  apply h'
  clear h'
  rw [delta_eq_zero]
  have ha : a ∈ Algebra.adjoin K (S : Set R) := by rw [hS]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact delta_eq_zero.mp (hz x hx)
  | algebraMap c => exact h.scalars K c
  | add x y _ _ hx hy =>
    intro z
    rw [add_mul,map_add,hx,hy,add_mul]
  | mul x y _ _ hx hy =>
    intro z
    rw [mul_assoc,hx,hy,mul_assoc]

theorem length_bound (S : Finset R) (hS : Algebra.adjoin K (S : Set R) = ⊤)
    (l : List R) (h : OverSquares T) (hne : iter T l ≠ 0) :
    l.length ≤ (S.filter fun a => delta a T ≠ 0).card := by
  induction l generalizing T with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨b,hb,hb'⟩ := detect K (h.iter' l) S hS (a := a) hne
    have he : iter (delta b T) l ≠ 0 := by rw [iter_delta]; exact hb'
    have hl := ih (h.delta' b) he
    have hs : (S.filter fun x => delta x (delta b T) ≠ 0) ⊂
        (S.filter fun x => delta x T ≠ 0) := by
      constructor
      · intro x hx
        obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hx,fun ht => hx' ?_⟩
        rw [delta_swap,ht,delta_zero]
      intro hle
      have hm : delta b T ≠ 0 := fun h0 => he (by rw [h0,iter_zero])
      exact (Finset.mem_filter.mp (hle (Finset.mem_filter.mpr ⟨hb,hm⟩))).2 (h.twice b)
    exact Nat.succ_le_of_lt (hl.trans_lt (Finset.card_lt_card hs))

def Order (T : R →+ R) (n : ℕ) : Prop := ∀ l : List R, n < l.length → iter T l = 0

omit [CharP R 2] in
theorem Order.top {n : ℕ} (h : Order T n) {l : List R} (hl : l.length = n) (a : R) :
    iter T l a = a * iter T l 1 := by
  have he := delta_eq_zero.mp (show delta a (iter T l) = 0 from
    h (a::l) (by rw [List.length_cons,hl]; omega)) 1
  rwa [mul_one] at he

include K in
theorem max_order [Algebra.FiniteType K R] (h : OverSquares T) (hne : T ≠ 0) :
    ∃ n, Order T n ∧ ∃ l : List R, l.length = n ∧ iter T l 1 ≠ 0 := by
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := R)
  let P := fun n => ∃ l : List R, l.length = n ∧ iter T l ≠ 0
  have hz : P 0 := ⟨[],rfl,hne⟩
  let n := Nat.findGreatest P S.card
  have ho : Order T n := by
    intro l hl
    by_contra hn
    have hb := (length_bound K S hS l h hn).trans (Finset.card_filter_le _ _)
    exact (not_le.mpr hl) (Nat.le_findGreatest hb (show P l.length from ⟨l,rfl,hn⟩))
  obtain ⟨l,hl,hn⟩ := Nat.findGreatest_spec (Nat.zero_le S.card) hz
  refine ⟨n,ho,l,hl,fun he => hn ?_⟩
  ext a
  rw [ho.top hl,he,mul_zero]
  rfl

end
end CanonicalOrbit.Commutator
