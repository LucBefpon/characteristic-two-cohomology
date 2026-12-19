import CharTwo.LocalContraction

/-! # Simultaneous normal representatives for the first page -/

namespace CharTwo.Local.Pairs
noncomputable section
open MvPolynomial
variable {I J K : Type} [Field K] [CharP K 2]
local notation "A" => Q (Slots I J) K

open Classical in
theorem coeff_project (i : I) (a : Slots I J →₀ ℕ) (f : A) :
    (project i f).coeff a = if Good i a then f.coeff a else 0 := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
    split <;> simp
  | monomial b c =>
    rw [project_monomial]
    by_cases e : b = a
    · subst b
      split <;> simp
    · split <;> simp [coeff_monomial, e]

theorem support_project (i : I) (a : Slots I J →₀ ℕ) (f : A) :
    a ∈ (project i f).support ↔ a ∈ f.support ∧ Good i a := by
  classical
  rw [mem_support_iff, coeff_project, mem_support_iff]
  split <;> simp_all

/-- The only allowed exponents are those in u² and z. -/
def Normal (f : Q (Slots I J) K) : Prop :=
  ∀ a ∈ f.support, ∀ i, Good i a

variable {P : Split (Slots I J) K} (h : Paired P)
include h

theorem normalize_set {f : A} (hf : P.d₀ f = 0) (s : Finset I) :
    ∃ g : A, P.d₀ g = 0 ∧ (∀ a ∈ g.support, ∀ i ∈ s, Good i a) ∧
      ∃ y, P.d₀ y = f - g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, hf, fun _ _ i hi => (Finset.notMem_empty i hi).elim, 0,
      by rw [map_zero, sub_self]⟩
  | @insert i s _ ih =>
    obtain ⟨g, hg, hn, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := project_exact h i hg
    refine ⟨project i g, project_cycle h i hg, ?_, y+z, ?_⟩
    · intro a ha j hj
      obtain ⟨ha, hi⟩ := (support_project i a g).mp ha
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hi
      · exact hn _ ha _ hjs
    · rw [map_add, hy, hz, sub_add_sub_cancel]

theorem normalize [Finite I] (x : P.first.cycles) :
    ∃ y : P.first.cycles, Normal y.val ∧ P.cls₁ x = P.cls₁ y := by
  let := Fintype.ofFinite I
  obtain ⟨g, hg, hn, u, hu⟩ := normalize_set h (P.d₀_cycle x) Finset.univ
  exact ⟨⟨g,hg⟩, fun a ha i => hn a ha i (Finset.mem_univ i),
    P.cls₁_eq_iff.mpr ⟨u, hu⟩⟩

end
end CharTwo.Local.Pairs
