import PhaseTwo.ManuscriptLateGenerators

/-! # Total degree and finite multidegree bounds for Corollary 11.2 -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]

abbrev D (I : Type) := I → ℤ

def size : D I →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

variable {a b : D I}

theorem size_nonneg (ha : 0 ≤ a) : 0 ≤ size a :=
  Finset.sum_nonneg fun i _ => ha i

theorem size_bound (ha : 0 ≤ a) (i : I) : a i ≤ size a :=
  Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)

theorem size_eq (ha : 0 ≤ a) (h : size a = 0) : a = 0 :=
  funext fun i => le_antisymm ((size_bound ha i).trans h.le) (ha i)

def box (I : Type) [Fintype I] (r : ℕ) : Finset (D I) :=
  Fintype.piFinset (fun _ => Finset.Icc (0:ℤ) r)

theorem box_mem (ha : 0 ≤ a) {r : ℕ} (hr : size a ≤ r) : a ∈ box I r := by
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Finset.mem_Icc.mpr ⟨ha i,(size_bound ha i).trans hr⟩

theorem box_nonneg {r : ℕ} (ha : a ∈ (box I r)) : 0 ≤ a :=
  fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).1

def atom (i : I) : D I := fun j => if i = j then 1 else 0

omit [Fintype I] in
theorem atom_nonneg (i : I) : (0 : D I) ≤ atom i := by
  intro j
  change (0:ℤ) ≤ if i = j then 1 else 0
  split <;> simp

theorem size_atom (i : I) : size (atom i) = 1 := by
  change ∑ j, (if i = j then (1:ℤ) else 0) = 1
  simp

omit [Fintype I] in
theorem atom_le (ha : 0 ≤ a) {i : I} (hi : 0 < a i) : atom i ≤ a := by
  intro j
  by_cases h : i = j
  · subst j
    simpa [atom] using (show 1 ≤ a i by omega)
  · rw [atom,ite_eq_right h]
    exact ha j

omit [Fintype I] in
theorem decompose_degree (ha : 0 ≤ a) (hn : a ≠ 0) : ∃ i, atom i ≤ a := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp hn
  exact ⟨i,atom_le ha (lt_of_le_of_ne (ha i) (Ne.symm h))⟩

theorem size_mono (h : a ≤ b) : size a ≤ size b := by
  have hu := size_nonneg (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at hu

theorem eq_of_size (h : a ≤ b) (he : size b ≤ size a) : a = b := by
  apply Eq.symm
  apply sub_eq_zero.mp
  exact size_eq (sub_nonneg.mpr h) (by rw [map_sub,sub_eq_zero];exact le_antisymm he (size_mono h))

end
end PhaseTwo.Manuscript.Koszul
