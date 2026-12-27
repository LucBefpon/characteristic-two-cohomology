import CharTwo.ExampleG2SL4Lie
import CharTwo.BarComparison

/-! # Ordered words for an abstract restricted Lie algebra in Lemma 4.1 -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

abbrev Words (K : Type) [Field K] (n : ℕ) := List (Fin n) →₀ K
abbrev Ops (K : Type) [Field K] (n : ℕ) := Module.End K (Words K n)

def atom (K : Type) [Field K] (l : List (Fin n)) : Words K n := Finsupp.single l 1

def space (K : Type) [Field K] (n m : ℕ) : Submodule K (Words K n) :=
  Submodule.span K {x | ∃ l : List (Fin n), l.length ≤ m ∧ atom K l = x}

omit [CharP K 2] in
theorem atom_mem (K : Type) [Field K] {l : List (Fin n)} {m : ℕ} (hl : l.length ≤ m) :
    atom K l ∈ space K n m := Submodule.subset_span ⟨l,hl,rfl⟩

omit [CharP K 2] in
theorem space_mono {m k : ℕ} (h : m ≤ k) : space K n m ≤ space K n k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,hl,rfl⟩
  exact atom_mem _ (hl.trans h)

omit [CharP K 2] in
theorem space_induction {m : ℕ} {X : Words K n → Prop} (z : X 0)
    (add : ∀ x y, X x → X y → X (x+y)) (smul : ∀ (c : K) x, X x → X (c • x))
    (h : ∀ l : List (Fin n), l.length ≤ m → X (atom K l)) {x : Words K n} (hx : x ∈ space K n m) : X x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨l,hl,rfl⟩ := hx; exact h l hl
  | zero => exact z
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

omit [CharP K 2] in
theorem comb_atom (f : List (Fin n) → Words K n) (l : List (Fin n)) :
    Finsupp.linearCombination K f (atom K l) = f l := by
  rw [atom,Finsupp.linearCombination_single,one_smul]

def cost (i : Fin n) (l : List (Fin n)) := l.length * n + i.val

theorem smaller_tail (i j k : Fin n) (t : List (Fin n)) : cost k t < cost i (j::t) := by
  simp only [cost,List.length_cons,Nat.succ_mul]
  omega

theorem smaller_left {i j : Fin n} {u l : List (Fin n)} (hu : u.length ≤ l.length) (hji : j < i) :
    cost j u < cost i l := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hu) hji

/-- Left multiplication on the word basis. A repeated letter is
replaced by its restricted square. An inversion swaps the letters and
adds their bracket. The bound on the intermediate words makes the
second recursive call decrease in the leading letter. -/
def raw (i : Fin n) (l : List (Fin n)) : Words K n :=
  if l.Pairwise (· < ·) then
    match l with
    | [] => atom K [i]
    | j :: t =>
      if _h : i < j then atom K (i :: j :: t)
      else if _eq : i = j then
        ∑ k, e.repr (P.rsq (e i)) k • raw k t
      else
        Finsupp.linearCombination K
          (fun u : List (Fin n) => if _hu : u.length ≤ (j::t).length then raw j u else 0) (raw i t) +
        ∑ k, e.repr (P.bracket (e i) (e j)) k • raw k t
  else 0
termination_by cost i l
decreasing_by
  all_goals first | exact smaller_tail _ _ _ _ | exact smaller_left (by assumption) (by omega)

end
end PhaseTwo.Manuscript.Bar
