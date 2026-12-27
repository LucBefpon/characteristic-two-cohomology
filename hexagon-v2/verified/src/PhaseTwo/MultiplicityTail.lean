import PhaseTwo.MultiplicityJets

/-!
# The homogeneous tail is the power of the augmentation ideal

This is the standard grading property for the adic associated
graded ring. Its proof uses only that every term of degree q+1 is
a sum of a product of degree q and degree one.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R} {x y : Tangent m} {q j : ℕ}

def Above (q : ℕ) (x : Tangent m) : Prop := ∀ i < q, proj (adic m) i x = 0

theorem Above.add (hx : Above q x) (hy : Above q y) : Above q (x+y) := by
  intro i hi
  rw [map_add,hx i hi,hy i hi,zero_add]

theorem Above.zero (m : Ideal R) (q : ℕ) : Above q (0 : Tangent m) :=
  fun _ _ => map_zero _

theorem Above.of_piece (hx : x ∈ piece K m j) (h : q ≤ j) : Above q x := by
  intro i hi
  rw [project_of_piece hx,ite_eq_right (by omega : i ≠ j)]

theorem Above.mul_piece (hx : x ∈ piece K m j) (hy : Above q y) :
    Above (j+q) (x*y) := by
  intro i hi
  by_cases hij : i < j
  · exact project_mul_low hx y hij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hij)
  rw [project_mul hx,hy k (by omega),mul_zero]

theorem Above.mul (K : Type) [Field K] [Algebra K R] (hx : Above j x) (hy : Above q y) :
    Above (j+q) (x*y) := by
  obtain ⟨p,rfl⟩ := grMk_surjective (adic m) x
  rw [← sum_term,mul_comm,Finset.mul_sum]
  refine Finset.sum_induction _ (Above (j+q)) (fun _ _ => Above.add) (Above.zero m _) ?_
  intro i _
  rw [mul_comm]
  by_cases hi : i < j
  · rw [← proj_grMk,hx _ hi,zero_mul]
    exact Above.zero _ _
  have h : term (adic m) i (p.val.coeff i) (coeff_mem _ p i) ∈ piece K m i :=
    mem_piece.mpr ⟨_,_,rfl⟩
  exact fun k hk => Above.mul_piece h hy _ (by omega)

def high (K : Type) [Field K] [Algebra K R] (m : Ideal R) (q : ℕ) : Ideal (Tangent m) where
  carrier := {x | Above q x}
  zero_mem' := Above.zero m q
  add_mem' := Above.add
  smul_mem' a b h := by
    change Above q (a*b)
    have ha : Above 0 a := fun _ hi => (Nat.not_lt_zero _ hi).elim
    simpa only [Nat.zero_add] using Above.mul K ha (show Above q b from h)

theorem mem_high : x ∈ high K m q ↔ Above q x := Iff.rfl

theorem piece_pow (hx : x ∈ piece K m q) : x ∈ (high K m 1)^q := by
  obtain ⟨a,ha,rfl⟩ := mem_piece.mp hx
  clear hx
  induction q generalizing a with
  | zero => rw [pow_zero (high K m 1),Ideal.one_eq_top]; exact Submodule.mem_top
  | succ q ih =>
    have hc : a ∈ m^q * m := by rw [← pow_succ]; exact ha
    rw [pow_succ (high K m 1) q]
    suffices ∀ b ∈ m^q * m, ∃ hb : b ∈ adic m (q+1),
        term (adic m) (q+1) b hb ∈ (high K m 1)^q * high K m 1 from (this a hc).choose_spec
    intro b hb
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro y hy z hz
      have hz' : z ∈ adic m 1 := by simpa [adic]
      have hy' : y ∈ adic m q := hy
      refine ⟨Symbol.mul_mem hy' hz',?_⟩
      rw [← term_mul (adic m) hy' hz']
      exact Ideal.mul_mem_mul (ih y hy') (mem_high.mpr (Above.of_piece (K := K)
        (mem_piece.mpr ⟨z,hz',rfl⟩) le_rfl))
    intro y z hy hz
    obtain ⟨hy',hy⟩ := hy
    obtain ⟨hz',hz⟩ := hz
    refine ⟨(adic m (q+1)).add_mem hy' hz',?_⟩
    rw [← term_add _ hy' hz']
    exact Ideal.add_mem _ hy hz

theorem high_pow (K : Type) [Field K] [Algebra K R] (m : Ideal R) (q : ℕ) :
    high K m q = (high K m 1)^q := by
  apply le_antisymm
  · intro x hx
    obtain ⟨p,rfl⟩ := grMk_surjective (adic m) x
    rw [← sum_term]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases hi : i < q
    · rw [← proj_grMk,(mem_high.mp hx) i hi]
      exact Ideal.zero_mem _
    exact Ideal.pow_le_pow_right (le_of_not_gt hi)
      (piece_pow (mem_piece.mpr ⟨_,_,rfl⟩))
  induction q with
  | zero => exact fun x _ => mem_high.mpr fun i hi => (Nat.not_lt_zero i hi).elim
  | succ q ih =>
    rw [pow_succ (high K m 1) q,Ideal.mul_le]
    exact fun _ hx _ hy => mem_high.mpr (Above.mul K (mem_high.mp (ih hx)) (mem_high.mp hy))

theorem remainder (K : Type) [Field K] [Algebra K R] (hx : Above q x) : Above (q+1) (x - proj (adic m) q x) := by
  intro i hi
  rw [map_sub,project_of_piece (project_piece (K := K) q x)]
  split
  · next he => rw [he,sub_self]
  · rw [hx i (by omega),sub_zero]

end
end PhaseTwo.Multiplicity
