import PhaseTwo.ManuscriptLatePfDivided

/-! # Proposition 12.1, moving a fixed letter through a Pfaffian -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP R 2]

theorem even_zero (h : Alternating P) (v : Letter n → R) (I : Col n) (hi : Even I.card) :
    (line v * vector P).atSet I = 0 := by
  rw [laplace]
  apply sum_eq_zero
  intro i hi'
  rw [(vector_solves h).odd,mul_zero]
  rw [card_erase_of_mem hi']
  have := card_pos.mpr (show I.Nonempty from ⟨i,hi'⟩)
  obtain ⟨t,ht⟩ := hi
  exact ⟨t-1,by omega⟩

theorem bundle_entry (h : Alternating P) (v : Letter n → R) (b : Bool) (I : Col n) :
    (bundle P v b).atSet I = 0 ∨ (bundle P v b).atSet I = (extended P v).atSet I := by
  rw [extended,plus]
  rcases Nat.even_or_odd I.card with he|ho
  · rw [even_zero h v _ he,add_zero]
    cases b
    · exact .inr rfl
    exact .inl (even_zero h v _ he)
  rw [(vector_solves h).odd ho,zero_add]
  cases b
  · exact .inl ((vector_solves h).odd ho)
  exact .inr rfl

theorem two_extended (h : Alternating P) (v : Letter n → R)
    {i j : Letter n} (hij : i ≠ j) : (extended P v).atSet {i,j} = P i j := by
  rw [extended,plus,even_zero h v _ (by rw [card_pair hij]; decide),add_zero,two h hij]

theorem one_extended (h : Alternating P) (v : Letter n → R) (i : Letter n) :
    (extended P v).atSet {i} = v i := by
  rw [extended,plus,(vector_solves h).odd (by rw [card_singleton]; decide),zero_add,laplace,
    sum_singleton,erase_singleton,vector_empty,mul_one]

omit [CharP R 2] in
theorem zero_C (X : Grass α R) : C 0 * X = 0 := by
  ext s
  rw [C_mul,zero_mul,Grass.zero]

theorem bundle_diff (h : Alternating P) (v : Letter n → R) (b : Bool) (i : Letter n) :
    lower i (bundle P v b) = C (if b then v i else 0) * bundle P v false +
      line (P i) * bundle P v b := by
  cases b
  · rw [even_bundle,ite_eq_right (by decide : false ≠ true),zero_C,zero_add,(vector_solves h) i]
  rw [odd_bundle,even_bundle,lower_line,(vector_solves h) i,mul_left_comm (line v)]
  rfl

theorem fixed (h : Alternating P) (v : Letter n → R) (b : Bool)
    (i : Letter n) (A : Col n) :
    lower i (cut A (bundle P v b)) =
      C (if b then v i else 0) * cut A (bundle P v false) +
      (∑ j ∈ A, C (P i j) * cut (A.erase j) (bundle P v b)) +
      line (P i) * cut A (bundle P v b) := by
  rw [← cut_lower,bundle_diff h,cut_add,cut_C,cut_line,add_assoc]

theorem inverse_fixed (h : Alternating P) (v : Letter n → R) (b : Bool)
    (i : Letter n) (A : Col n) :
    line (P i) * cut A (bundle P v b) =
      C (if b then v i else 0) * cut A (bundle P v false) +
      (∑ j ∈ A, C (P i j) * cut (A.erase j) (bundle P v b)) +
      lower i (cut A (bundle P v b)) := by
  rw [fixed h,← add_assoc,Grass.add_self,zero_add]

omit [CharP R 2] in
theorem lower_cut_zero {i : α} {A : Finset α} (hi : i ∈ A) (X : Grass α R) :
    lower i (cut A X) = 0 := by
  ext s
  simp [lower_apply,cut_apply,disjoint_insert_right,hi,Grass.zero]

end
end PhaseTwo.ManuscriptLate.Pf
