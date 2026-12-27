import CharTwo.BarComparison
import CharTwo.ExampleG2SL4Lie

/-! # Ordered words span the generated algebra -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

open CharTwo.Bar

variable {R : Type} [Ring R] [Algebra K R] (f : W →ₗ[K] R)
  (sq : ∀ x, f x * f x = f (P.rsq x))

include sq in
theorem bracket (x y : W) : f x * f y + f y * f x = f (P.bracket x y) := by
  have h := sq (x+y)
  rw [P.rsq_add,map_add,map_add,map_add,add_mul,mul_add,mul_add,sq,sq] at h
  apply add_left_cancel (a := f (P.rsq x) + f (P.rsq y))
  rw [← h]
  abel

omit [CharP K 2] in
theorem span_points (x : W) : f x ∈ Submodule.span K (Set.range (fun i => f (e i))) := by
  rw [← e.sum_repr x,map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

include sq in
theorem relations : PBW.Relations K (fun i => f (e i)) where
  square i := by rw [sq]; exact span_points e f _
  bracket i j := by rw [bracket P f sq]; exact span_points e f _

abbrev Index (n : ℕ) := Option (Block (Fin n))

def ordered (v : Fin n → R) : Index n → R
  | none => 1
  | some b => word v b

def orderedSpan (K : Type) [Field K] [Algebra K R] (v : Fin n → R) : Submodule K R :=
  Submodule.span K (Set.range (ordered v))

variable (v : Fin n → R)

omit [CharP K 2] in
theorem ordered_mem (b : Index n) : ordered v b ∈ orderedSpan K v := Submodule.subset_span ⟨b,rfl⟩

omit [CharP K 2] in
theorem mulList_mem (rel : PBW.Relations K v) (l : List (Fin n)) :
    mulList v l ∈ orderedSpan K v := by
  by_cases h : l = []
  · subst l; rw [mulList]; exact Submodule.zero_mem _
  by_cases hl : l.Pairwise (· < ·)
  · exact ordered_mem v (some ⟨l,h,hl⟩)
  by_contra hn
  obtain ⟨L,hL,hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine hL (PBW.lower_product v rel L l hl fun b _ => ?_)
  exact (Submodule.mem_bot K).mp (hS ▸ (show L (word v b) ∈ (orderedSpan K v).map L from
    ⟨_,ordered_mem v (some b),rfl⟩))

omit [CharP K 2] in
theorem ordered_mul (rel : PBW.Relations K v) (a b : Index n) :
    ordered v a * ordered v b ∈ orderedSpan K v := by
  cases a with
  | none => rw [ordered,one_mul]; exact ordered_mem v _
  | some a =>
    cases b with
    | none => rw [show ordered v none = 1 from rfl,mul_one]; exact ordered_mem v _
    | some b => rw [ordered,ordered,word_mul]; exact mulList_mem v rel _

omit [CharP K 2] in
theorem span_mul (rel : PBW.Relations K v) {a b : R}
    (ha : a ∈ orderedSpan K v) (hb : b ∈ orderedSpan K v) : a * b ∈ orderedSpan K v := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb => obtain ⟨b,rfl⟩ := hb; exact ordered_mul v rel a b
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add b c _ _ hb hc => rw [mul_add]; exact Submodule.add_mem _ hb hc
    | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add b c _ _ hb hc => rw [add_mul]; exact Submodule.add_mem _ hb hc
  | smul c b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hb

def algebra (rel : PBW.Relations K v) : Subalgebra K R where
  carrier := orderedSpan K v
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := ordered_mem v none
  mul_mem' := span_mul v rel
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem (orderedSpan K v) c (ordered_mem v none)

end
end PhaseTwo.Manuscript.Bar
