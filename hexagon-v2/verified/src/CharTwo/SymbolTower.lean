import CharTwo.SymbolPeakLift

/-!
# Cumulative Tate ranks and detection by one evaluation

In a tower of two-sided layers all connecting homomorphisms vanish by
the preceding detection result. The proof proceeds on actual Tate
quotients. It supplies both the global kernel criterion and an equality
for the ranks of the finite stages.
-/
namespace CharTwo.Symbol
open Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K V R Γ Λ : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup R] [Module K R] [Group Γ]
  {W : Weights K Γ Λ} {s : V →ₗ[K] V} {ρ : Action K Γ V}
  {d : W.Split ρ} {r : Doubled W} {e : V →ₗ[K] R}

namespace Stage

theorem empty_quotient {P : Stage s} (h : P.space = ⊥) : Subsingleton (H P.act) := by
  have hz : ∀ z : H P.act, z = 0 := by
    intro z
    obtain ⟨x,rfl⟩ := cls_surjective P.act z
    have hx : x.val.val = 0 := (show P.space ≤ ⊥ from h.le) x.val.property
    have he : x = 0 := Subtype.ext (Subtype.ext hx)
    rw [he, map_zero]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

variable {n : ℕ} {M : r.Index n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

/-- Vector space of the exchanged pairs and the two-sided layer isomorphism. -/
structure Pieces (P Q : Stage s) (ρ : Action K Γ V) (e : V →ₗ[K] R) (L : Lines r n M) where
  E : Type
  [add : AddCommGroup E]
  [module : Module K E]
  factors : Factors P Q ρ e L E

attribute [instance] Pieces.add Pieces.module

end Stage

/-- A two-sided filtration with a bound on the diagonal weights. -/
structure Tower (s : V →ₗ[K] V) (d : W.Split ρ) where
  P : ℕ → Stage s
  base : (P 0).space = ⊥
  exhaust : ∀ x, ∃ n, x ∈ (P n).space
  stable : ∀ n, Weights.Stable ρ (P n).space
  bound : ∀ n, ∀ x ∈ (P n).space, d.Bound (heightCut n) x

namespace Tower

variable (T : Tower s d)

theorem level (n : ℕ) : (T.P n).space ≤ d.level (heightCut n) :=
  d.level_maximal (T.stable n) (T.bound n)

theorem bound_succ (n : ℕ) : ∀ x ∈ (T.P (n+1)).space, d.Bound (2*n) x := by
  rw [← heightCut_succ]
  exact T.bound _

theorem bound_prev (n : ℕ) : ∀ x ∈ (T.P n).space, d.Bound (2*n-1) x :=
  fun _ hx i hi => T.bound n _ hx i (by unfold heightCut; omega)

variable {M : ∀ n, r.Index n → Type} [∀ n i, AddCommGroup (M n i)] [∀ n i, Module K (M n i)]
  (L : ∀ n, Lines r n (M n))

def Realized (e : V →ₗ[K] R) : Prop :=
  ∀ n, Nonempty (Stage.Pieces (T.P n) (T.P (n+1)) ρ e (L n))

variable {T L}

theorem Realized.mono (h : T.Realized L e) : Monotone fun n => (T.P n).space := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨p⟩ := h n
  exact p.factors.q.le

variable [CharP K 2] [∀ n i, Module.Finite K (M n i)]

/-- The exact and detection inductions are simultaneous. In particular
the dimension formula is obtained without assuming exactness of Tate. -/
theorem Realized.count (h : T.Realized L e) (perfect : ∀ x : K, ∃ y, y^2 = x)
    (hs : Function.Involutive s) (up : d.Raises)
    (kill : ∀ x, e (x+s x) = 0) (he : ∀ g x, e x = 0 → e (ρ g x) = 0)
    (comm : ∀ g x, s (ρ g x) = ρ g (s x)) (n : ℕ) :
    (T.P n).Detect e ∧ Module.Finite K (H (T.P n).act) ∧
      Module.finrank K (H (T.P n).act) =
        ∑ m ∈ Finset.range n, ∑ i, Module.finrank K (M m i) := by
  induction n with
  | zero =>
    let := Stage.empty_quotient T.base
    refine ⟨fun x hx _ _ => ?_,inferInstance,by simp [Module.finrank_zero_of_subsingleton]⟩
    rw [T.base,Submodule.mem_bot] at hx
    rw [hx]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨p⟩ := h n
    let := ih.2.1
    let q := p.factors.q
    have hl := p.factors.top perfect (T.stable _) comm
    have det := (T.P n).detect_step (T.P (n+1)) e d up hs kill he comm q.le
      (T.bound_prev n) (T.bound_succ n) (T.stable _) hl ih.1
    obtain ⟨hf,hr⟩ := Flip.size K (M n) p.E
    obtain ⟨hfin,hsize⟩ := q.rank e hs (Flip.involutive _ _ _) kill ih.1
    refine ⟨det,hfin,?_⟩
    rw [hsize, ih.2.2, hr, Finset.sum_range_succ]

theorem Realized.detect (h : T.Realized L e) (perfect : ∀ x : K, ∃ y, y^2 = x)
    (hs : Function.Involutive s) (up : d.Raises)
    (kill : ∀ x, e (x+s x) = 0) (he : ∀ g x, e x = 0 → e (ρ g x) = 0)
    (comm : ∀ g x, s (ρ g x) = ρ g (s x)) (x : V)
    (hx : s x = x) (hz : e x = 0) : ∃ y, y + s y = x := by
  obtain ⟨n,hn⟩ := T.exhaust x
  have hd := (h.count perfect hs up kill he comm n).1 x hn hx hz
  obtain ⟨y,_,hy⟩ := ((T.P n).mem_norms _).mp hd
  exact ⟨y,hy⟩

end Tower
end
end CharTwo.Symbol
