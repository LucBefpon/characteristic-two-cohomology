import CharTwo.PBWSpanning

/-!
# Triangular pairing of distributions and square-free monomials

An ordered word in tangent derivations kills higher powers of the identity
ideal. In matching degrees its evaluation on a square-free monomial is the
Kronecker delta of the two subsets.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {b : Module.Basis ι K G.lie}

theorem Dual.Primitive.op_pow {u : G.Dual} (h : u.Primitive) (n : ℕ) {x : A}
    (hx : x ∈ G.m ^ (n + 1)) : u.op x ∈ G.m ^ n := by
  induction n generalizing x with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ' G.m (n + 1)] at hx
    refine Submodule.smul_induction_on hx ?_ (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    intro a ha y hy
    rw [smul_eq_mul, h.op_product]
    apply Submodule.add_mem
    · rw [pow_succ']
      exact Ideal.mul_mem_mul ha (ih hy)
    · exact (G.m ^ (n + 1)).mul_mem_right _ hy

def products (b : Module.Basis ι K G.lie) (l : List ι) : G.Dual :=
  (l.map (fun i => (b i).val)).prod

@[simp] theorem products_nil : products b [] = 1 := rfl

theorem products_snoc (l : List ι) (i : ι) :
    products b (l ++ [i]) = products b l * (b i).val := by simp [products]

theorem products_kill (l : List ι) {x : A} (hx : x ∈ G.m ^ (l.length + 1)) :
    (products b l).lin x = 0 := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    simp only [List.length_nil, zero_add, pow_one] at hx
    exact hx
  | append_singleton l i ih =>
    rw [products_snoc, Dual.mul_via_op]
    simp only [List.length_append, List.length_singleton] at hx
    exact ih (((mem_lie _).mp (b i).property).op_pow _ hx)

namespace Parameters
variable (p : G.Parameters b)

theorem mono_pow (s : Finset ι) : p.mono s ∈ G.m ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.card_empty, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | @insert i s hi ih =>
    rw [mono, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Ideal.mul_mem_mul (p.mem i) ih

theorem op_mono_absent (i : ι) (s : Finset ι) (hi : i ∉ s) :
    (b i).val.op (p.mono s) ∈ G.m ^ s.card := by
  classical
  have h := (mem_lie _).mp (b i).property
  induction s using Finset.induction_on with
  | empty => rw [Finset.card_empty, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | @insert j s hj ih =>
    rw [Finset.mem_insert, not_or] at hi
    obtain ⟨hne, hi⟩ := hi
    have hj' : (b i).val.op (p.c j) ∈ G.m := by
      rw [mem_m, Dual.op_counit, p.eval_basis, ite_eq_right hne]
    rw [mono, Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ', h.op_product]
    apply Submodule.add_mem
    · exact Ideal.mul_mem_mul (p.mem j) (ih hi)
    · rw [mul_comm (∏ x ∈ s, p.c x)]
      exact Ideal.mul_mem_mul hj' (p.mono_pow s)

theorem op_mono_present [DecidableEq ι] (i : ι) (s : Finset ι) (hi : i ∈ s) :
    (b i).val.op (p.mono s) - p.mono (s.erase i) ∈ G.m ^ s.card := by
  have h := (mem_lie _).mp (b i).property
  have h₁ : (b i).val.op (p.c i) - 1 ∈ G.m := by
    rw [mem_m, map_sub, Dual.op_counit, p.eval_basis, ite_eq_left rfl, map_one, sub_self]
  have hs : p.mono s = p.c i * p.mono (s.erase i) := (Finset.mul_prod_erase _ _ hi).symm
  have hc : s.card = (s.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  rw [hs, hc, pow_succ', h.op_product, add_sub_assoc, ← mul_sub_one]
  apply Submodule.add_mem
  · exact Ideal.mul_mem_mul (p.mem i) (p.op_mono_absent i _ (Finset.notMem_erase _ _))
  · rw [mul_comm (p.mono _)]
    exact Ideal.mul_mem_mul h₁ (p.mono_pow _)

variable [DecidableEq ι]

theorem pairing (l : List ι) (hl : l.Nodup) (s : Finset ι) (hs : l.length ≤ s.card) :
    (products b l).lin (p.mono s) = if l.toFinset = s then 1 else 0 := by
  induction l using List.reverseRecOn generalizing s with
  | nil =>
    by_cases h : s = ∅
    · subst s
      simp
    · have hne : ([] : List ι).toFinset ≠ s := Ne.symm h
      rw [ite_eq_right hne]
      apply products_kill
      exact Ideal.pow_le_pow_right (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
        (p.mono_pow s)
  | append_singleton l i ih =>
    rw [List.nodup_append] at hl
    have hi : i ∉ l := fun h => hl.2.2 i h i (by simp) rfl
    rw [products_snoc, Dual.mul_via_op]
    simp only [List.length_append, List.length_singleton] at hs
    by_cases him : i ∈ s
    · have hp := p.op_mono_present i s him
      have hz := products_kill (b := b) l (Ideal.pow_le_pow_right hs hp)
      rw [map_sub, sub_eq_zero] at hz
      have hs' : l.length ≤ (s.erase i).card := by
        rw [Finset.card_erase_of_mem him]
        omega
      rw [hz, ih hl.1 _ hs']
      have he : (l ++ [i]).toFinset = s ↔ l.toFinset = s.erase i := by
        rw [List.toFinset_append]
        constructor
        · intro h
          rw [← h]
          ext j
          by_cases hj : j = i
          · subst j
            simp [hi]
          · simp [hj]
        · intro h
          rw [h]
          ext j
          by_cases hj : j = i
          · subst j
            simp [him]
          · simp [hj]
      simp only [he]
    · have hn : (l ++ [i]).toFinset ≠ s := by
        intro h
        apply him
        rw [← h]
        simp
      rw [ite_eq_right hn]
      exact products_kill l (Ideal.pow_le_pow_right hs (p.op_mono_absent i s him))

end Parameters
end
end CharTwo.AffineGroup
