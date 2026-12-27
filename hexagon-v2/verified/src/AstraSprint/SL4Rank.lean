import AstraSprint.SL4Compute

/-! Correctness of sparse elimination over any field of characteristic two. -/

namespace CharTwo.AstraSprint.SL4
noncomputable section
set_option autoImplicit false

open Pivots
variable (K : Type) [Field K]

/-- A sparse row represents a polynomial, allowing repeated terms. -/
def value (xs : Row) : Polynomial K := (xs.map fun x => Polynomial.X ^ x).sum

@[simp] theorem value_nil : value K [] = 0 := by simp [value]

@[simp] theorem value_cons (x : ℕ) (xs : Row) :
    value K (x :: xs) = Polynomial.X ^ x + value K xs := by simp [value]

@[simp] theorem value_append (xs ys : Row) :
    value K (xs ++ ys) = value K xs + value K ys := by simp [value]

/-- The represented subspace of a family of rows. -/
def space : List Row → Submodule K (Polynomial K)
  | [] => ⊥
  | x :: xs => K ∙ value K x ⊔ space xs

theorem space_le (rs : List Row) (S : Submodule K (Polynomial K)) :
    space K rs ≤ S ↔ ∀ x ∈ rs, value K x ∈ S := by
  induction rs with
  | nil => simp [space]
  | cons r rs ih => simp [space, sup_le_iff, Submodule.span_singleton_le_iff_mem, ih]

theorem finite_space (rs : List Row) : Module.Finite K (space K rs) := by
  induction rs with
  | nil => rw [space]; infer_instance
  | cons r rs ih => rw [space]; infer_instance

def Contains (S : Submodule K (Polynomial K)) : Pivots → Prop
  | empty => True
  | node l x xs r => Contains S l ∧ value K (x :: xs) ∈ S ∧ Contains S r

theorem rows_spec (S : Submodule K (Polynomial K)) (t : Pivots) (rs : List Row) :
    space K (rows t rs) ≤ S ↔ Contains K S t ∧ space K rs ≤ S := by
  induction t generalizing rs with
  | empty => simp [rows, Contains]
  | node l x xs r il ir =>
    rw [rows, il, space, sup_le_iff, Submodule.span_singleton_le_iff_mem, ir, Contains]
    simp only [and_assoc]

theorem find_spec (S : Submodule K (Polynomial K)) (t : Pivots)
    (h : Contains K S t) {x : ℕ} {xs : Row} (hf : find t x = some xs) :
    value K (x :: xs) ∈ S := by
  induction t with
  | empty => simp [find] at hf
  | node l y ys r il ir =>
    rw [Contains] at h
    rw [find] at hf
    split_ifs at hf with hxy hyx
    · exact il h.1 hf
    · exact ir h.2.2 hf
    · have : x = y := by omega
      subst x
      cases hf
      exact h.2.1

theorem put_spec (S : Submodule K (Polynomial K)) (t : Pivots) (x : ℕ) (xs : Row) :
    Contains K S (put t x xs) ↔ Contains K S t ∧ value K (x :: xs) ∈ S := by
  induction t with
  | empty => simp [put, Contains]
  | node l y ys r il ir =>
    rw [put]
    split_ifs <;> rw [Contains, Contains] <;> simp only [il, ir] <;> tauto

variable [CharP K 2]

theorem value_plus (n : ℕ) (xs ys : Row) :
    value K (plus n xs ys) = value K xs + value K ys := by
  induction n generalizing xs ys with
  | zero => simp [plus]
  | succ n ih =>
    cases xs with
    | nil => simp [plus]
    | cons x xs =>
      cases ys with
      | nil => simp [plus]
      | cons y ys =>
        rw [plus]
        split_ifs with hxy hyx
        · rw [value_cons, ih, value_cons K x xs, add_assoc]
        · rw [value_cons, ih, value_cons K y ys, add_left_comm]
        · have : x = y := by omega
          subst y
          rw [ih, value_cons, value_cons, add_add_add_comm, CharTwo.twice K, zero_add]

theorem reduce_spec (S : Submodule K (Polynomial K)) (t : Pivots)
    (ht : Contains K S t) (n : ℕ) (v : Row) :
    value K (reduce t n v) ∈ S ↔ value K v ∈ S := by
  induction n generalizing v with
  | zero => rw [reduce]
  | succ n ih =>
    cases v with
    | nil => rw [reduce]
    | cons x xs =>
      rw [reduce]
      cases h : find t x with
      | none => rfl
      | some ys =>
        have hmem := find_spec K S t ht h
        have hsum : value K (plus 100 xs ys) = value K (x :: xs) + value K (x :: ys) := by
          rw [value_plus, value_cons, value_cons, add_add_add_comm, CharTwo.twice K, zero_add]
        change value K (reduce t n (plus 100 xs ys)) ∈ S ↔ _
        rw [ih, hsum]
        exact S.add_mem_iff_left hmem

theorem insertRow_spec (S : Submodule K (Polynomial K)) (t : Pivots) (v : Row) :
    Contains K S (insertRow t v) ↔ Contains K S t ∧ value K v ∈ S := by
  have h : Contains K S (insertRow t v) ↔ Contains K S t ∧ value K (reduce t 100 v) ∈ S := by
    unfold insertRow
    cases reduce t 100 v with
    | nil => simp
    | cons x xs => exact put_spec K S t x xs
  rw [h]
  exact and_congr_right fun ht => reduce_spec K S t ht 100 v

theorem fold_spec (S : Submodule K (Polynomial K)) (t : Pivots) (rs : List Row) :
    Contains K S (rs.foldl insertRow t) ↔ Contains K S t ∧ space K rs ≤ S := by
  induction rs generalizing t with
  | nil => simp [space]
  | cons r rs ih =>
    rw [List.foldl_cons, ih, insertRow_spec, space, sup_le_iff,
      Submodule.span_singleton_le_iff_mem, and_assoc]

theorem echelon_spec (rs : List Row) : space K (echelon rs) = space K rs := by
  apply le_antisymm
  · rw [echelon, rows_spec, fold_spec, Contains, space]
    exact ⟨⟨trivial, le_rfl⟩, bot_le⟩
  · have h := le_refl (space K (echelon rs))
    rw [echelon, rows_spec, fold_spec] at h
    exact h.1.2

omit [CharP K 2] in
theorem coeff_aux (x : ℕ) (xs : Row) (h : ∀ y ∈ xs, x < y) :
    (value K xs).coeff x = 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [value_cons, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (h y (by simp)).ne,
      ih (by intro z hz; exact h z (List.mem_cons_of_mem _ hz)), add_zero]

omit [CharP K 2] in
theorem check_spec (rs : List Row) (lo : ℕ) (h : check lo rs = true) :
    Module.finrank K (space K rs) = rs.length ∧
    ∀ (j : ℕ), j < lo → ∀ p ∈ space K rs, p.coeff j = 0 := by
  induction rs generalizing lo with
  | nil => rw [space, finrank_bot]; simp
  | cons r rs ih =>
    cases r with
    | nil => simp [check] at h
    | cons x xs =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hl, hxs⟩, hrs⟩ := h
      obtain ⟨hsize, hzero⟩ := ih _ hrs
      have hone : (value K (x :: xs)).coeff x = 1 := by
        rw [value_cons, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
          coeff_aux K x xs hxs, add_zero]
      have hne : value K (x :: xs) ≠ 0 := by
        intro he
        rw [he, Polynomial.coeff_zero] at hone
        exact zero_ne_one hone
      have hdis : Disjoint (space K rs) (K ∙ value K (x :: xs)) := by
        apply Submodule.disjoint_span_singleton.mpr
        intro hm
        have hz := hzero x (by omega) _ hm
        exact False.elim (zero_ne_one (hz.symm.trans hone))
      rw [space]
      constructor
      · let := finite_space K rs
        have hh := Submodule.finrank_sup_add_finrank_inf_eq (space K rs) (K ∙ value K (x :: xs))
        rw [hdis.eq_bot, finrank_bot, add_zero, hsize, finrank_span_singleton hne, sup_comm] at hh
        exact hh
      · intro j hj p hp
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hsmall : ∀ y ∈ x :: xs, j < y := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := hxs y hy
            omega
        rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, coeff_aux K j _ hsmall,
          hzero j (by omega) _ hv, smul_zero, add_zero]

theorem rank_spec (rs : List Row) (hn : countRank rs ≠ 0) :
    Module.finrank K (space K rs) = countRank rs := by
  rw [← echelon_spec]
  simp only [countRank] at hn ⊢
  split_ifs at * with h
  · exact (check_spec K _ _ h).1
  · contradiction

end
end CharTwo.AstraSprint.SL4
