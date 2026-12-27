import CharTwo.SymbolHull

/-!
# From a cumulative rank bound to surjectivity of successive rows

The only comparison required is a lower bound on the cumulative
dimension. A family of row maps with the indicated kernels gives
the opposite inequality and identifies all the quotients.
-/
namespace CharTwo.Symbol
noncomputable section
set_option autoImplicit false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

structure RowMaps (S : ℕ → Submodule K V) (M : ℕ → Type)
    [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] where
  zero : S 0 = ⊥
  row : ∀ n, S (n+1) →ₗ[K] M n
  kernel : ∀ n x, row n x = 0 ↔ x.val ∈ S n

namespace RowMaps
variable {S : ℕ → Submodule K V} {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
  (p : RowMaps S M) [∀ n, Module.Finite K (M n)]

theorem step (n : ℕ) [Module.Finite K (S n)] :
    Module.Finite K (S (n+1)) ∧
      Module.finrank K (S (n+1)) ≤ Module.finrank K (S n) + Module.finrank K (p.row n).range := by
  let f := (p.row n).rangeRestrict
  let j : f.ker →ₗ[K] S n := ((S (n+1)).subtype.comp f.ker.subtype).codRestrict (S n) <| by
    intro x
    have h : (p.row n) x.val = 0 := congrArg (fun z : (p.row n).range => z.val)
      (show f x.val = 0 from x.property)
    exact (p.kernel _ _).mp h
  have hj : Function.Injective j :=
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : S n => z.val) h))
  exact rank_from_kernel f j hj

include p in
theorem upper (n : ℕ) :
    Module.Finite K (S n) ∧ Module.finrank K (S n) ≤
      ∑ m ∈ Finset.range n, Module.finrank K (M m) := by
  induction n with
  | zero => rw [p.zero]; exact ⟨inferInstance,by simp⟩
  | succ n ih =>
    let := ih.1
    obtain ⟨hf,hr⟩ := p.step n
    rw [Finset.sum_range_succ]
    exact ⟨hf,hr.trans (Nat.add_le_add ih.2 (p.row n).range.finrank_le)⟩

theorem onto (n : ℕ)
    (lower : ∑ m ∈ Finset.range (n+1), Module.finrank K (M m) ≤
      Module.finrank K (S (n+1))) : Function.Surjective (p.row n) := by
  obtain ⟨hf,hu⟩ := p.upper n
  have hb := (p.step n).2
  rw [Finset.sum_range_succ] at lower
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top]
  omega

end RowMaps
end
end CharTwo.Symbol
