import CharTwo.VertexComplex
import CharTwo.VertexRedundant
import Mathlib.Tactic.Linarith

/-!
# Koszul primitives in a shifted free polynomial module

For a polynomial ring whose variables have cohomological degree d, a
basis element of degree at most (d−1) times the number of variables gives no Čech
cohomology in positive total degree. This is proved already at every
even Koszul stage. The ordinary Laurent contraction preserves the bounds
on the denominators when it removes a nonnegative exponent.
-/

noncomputable section
namespace CharTwo.Vertex.Stage

open MvPolynomial Frontier

set_option autoImplicit false

variable {ι K : Type} [Field K] [DecidableEq ι] {p m : ℕ}

theorem block_erase {s : Finset ι} {i : ι} (hi : i ∈ s) (m : ℕ) :
    block s m = block (s.erase i) m + Finsupp.single i m := by
  refine Finsupp.ext fun j => ?_
  rw [Finsupp.add_apply]
  by_cases hj : j = i
  · subst j
    rw [block_mem hi,block_notMem (Finset.notMem_erase _ _),Finsupp.single_eq_same,zero_add]
  rw [Finsupp.single_eq_of_ne hj,add_zero]
  by_cases hs : j ∈ s
  · rw [block_mem hs,block_mem (Finset.mem_erase.mpr ⟨hj,hs⟩)]
  rw [block_notMem hs,block_notMem (by simp [hs])]

omit [DecidableEq ι] in
theorem den_single (i : ι) (m : ℕ) :
    den K (Finsupp.single i m) = X i ^ (2*m) := by
  rw [den,← Finsupp.single_add, X_pow_eq_monomial, two_mul]

/-- Entrywise Laurent expansion at the fixed even stage. -/
def expand (m : ℕ) (x : Terms ι (Poly ι K)) : Row ι K :=
  fun s => frac (block s m) (x s)

omit [DecidableEq ι] in
theorem expand_injective (m : ℕ) : Function.Injective (expand m (ι := ι) (K := K)) :=
  fun _ _ h => funext fun s => frac_injective _ (congrFun h s)

theorem expand_diff (m : ℕ) (x : Terms ι (Poly ι K)) :
    expand m (diff (powers X m) x) = hor (expand m x) := by
  funext s
  rw [hor_apply]
  change frac (block s m) (diff (powers X m) x s) = _
  rw [diff_apply,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  change frac _ ((X i) ^ (2*m) * x (s.erase i)) = frac (block (s.erase i) m) _
  rw [← den_single,block_erase hi,mul_comm,frac_raise]

variable [Fintype ι]

/-- The contraction of a Laurent cochain represented at stage `m` still
admits representatives at that same stage. -/
theorem down_stage {x : Terms ι (Poly ι K)} (hx : Column (p+1) x) (m : ℕ) :
    ∃ y, Column p y ∧ array (expand m y) = Cech.down (array (expand m x)) := by
  classical
  let f := array (expand m x)
  let g := Cech.down f
  let T := Finset.univ.biUnion (fun s => (expand m x s).support)
  have support (s : Finset ι) (e : ι → ℤ) (he : g e s ≠ 0) : e ∈ T := by
    obtain ⟨i,_,_,hi⟩ := Cech.source he
    exact Finset.mem_biUnion.mpr ⟨insert i s,Finset.mem_univ _, Finsupp.mem_support_iff.mpr hi⟩
  let v : Row ι K := fun s => Finsupp.onFinset T (fun e => g e s) (support s)
  have hv (s : Finset ι) (e : ι → ℤ) : v s e = g e s := rfl
  have hr (s : Finset ι) : ((v s).support : Set (ι → ℤ)) ⊆ Set.range (shift (block s m)) := by
    intro e he
    have hg : g e s ≠ 0 := Finsupp.mem_support_iff.mp he
    obtain ⟨i,hi,_,hfg⟩ := Cech.source hg
    change frac (block (insert i s) m) (x (insert i s)) e ≠ 0 at hfg
    obtain ⟨a,ha,_⟩ := frac_nonzero hfg
    let d := block s m
    have bound (j : ι) : 0 ≤ e j + ((d + d) j : ℤ) := by
      by_cases hj : j = i
      · subst j; omega
      have hblock : block (insert i s) m j = block s m j := by
        by_cases hs : j ∈ s
        · rw [block_mem hs,block_mem (Finset.mem_insert_of_mem hs)]
        rw [block_notMem hs,block_notMem (by simp [hj,hs])]
      have heq := congrFun ha j
      rw [shift_apply,Finsupp.add_apply,hblock] at heq
      simp only [d,Finsupp.add_apply]
      omega
    refine ⟨Finsupp.equivFunOnFinite.symm (fun j => (e j + ((d+d) j : ℤ)).toNat),?_⟩
    funext j
    rw [shift_apply,Finsupp.equivFunOnFinite_symm_apply_apply,Int.toNat_of_nonneg (bound j)]
    change e j + ((d+d) j : ℤ) - ((d+d) j : ℤ) = e j
    omega
  let y : Terms ι (Poly ι K) := fun s => AddMonoidAlgebra.ofCoeff
    ((v s).comapDomain (shift (block s m)) (shift (block s m)).injective.injOn)
  have he (s : Finset ι) : frac (block s m) (y s) = v s :=
    Finsupp.embDomain_comapDomain (hr s)
  refine ⟨y,?_,?_⟩
  · intro s hs
    apply frac_injective (K := K) (block s m)
    rw [he,map_zero]
    refine Finsupp.ext fun e => ?_
    rw [hv,Finsupp.zero_apply]
    by_contra hn
    obtain ⟨i,_,hi,hfg⟩ := Cech.source hn
    change frac (block (insert i s) m) (x (insert i s)) e ≠ 0 at hfg
    exact hfg (by rw [hx _ (by rw [Finset.card_insert_of_notMem hi];omega),map_zero];rfl)
  funext e s
  change frac _ (y s) e = g e s
  rw [he,hv]

omit [DecidableEq ι] in
/-- An exponent whose coordinates are all below the denominator exponent
has total degree bounded by the sum of the coordinate bounds. -/
theorem small_degree {a : ι →₀ ℕ} (ha : ∀ i, a i < 2*m) :
    ((Finsupp.degree a : ℕ) : ℤ) ≤ (Fintype.card ι : ℤ) * (2 * m - 1) := by
  rw [degree_eq]
  have hm : ∑ i, (a i : ℤ) ≤ ∑ _ : ι, (2*(m : ℤ) - 1) := by
    apply Finset.sum_le_sum
    intro i _
    have := ha i
    omega
  rwa [Finset.sum_const,Finset.card_univ,Int.nsmul_eq_mul] at hm

omit [DecidableEq ι] in
theorem weighted_pivot_of_shift {q : ℤ} {k d : ℕ} {x : Terms ι (Poly ι K)}
    (hx : Column p x) (hk : (k : ℤ) ≤ ((d : ℤ)-1) * Fintype.card ι) (hq : 0 < (p : ℤ) + q)
    (hd : ∀ s a, (x s).coeff a ≠ 0 →
      (d : ℤ) * ((Finsupp.degree a : ℕ) : ℤ) + k = q + (d : ℤ) * ((2*m : ℕ) : ℤ) * s.card)
    {e : ι → ℤ} {s : Finset ι} (he : expand m x s e ≠ 0) : ∃ i, 0 ≤ e i := by
  by_contra h
  have hneg (i : ι) : e i < 0 := lt_of_not_ge (fun hi => h ⟨i,hi⟩)
  have hall : s = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i => on_frac s m (x s) he i (hneg i)
  subst s
  have hc : Fintype.card ι = p := by
    by_contra hn
    change frac _ (x Finset.univ) e ≠ 0 at he
    exact he (by rw [hx _ (by rwa [Finset.card_univ]),map_zero];rfl)
  obtain ⟨a,ha,hc'⟩ := frac_nonzero (show frac (block Finset.univ m) (x Finset.univ) e ≠ 0 from he)
  have hs := small_degree (m := m) (a := a) fun i => by
    have hm := hneg i
    rw [← ha,shift_apply,Finsupp.add_apply,block_mem (Finset.mem_univ _)] at hm
    omega
  have hd' := hd _ _ hc'
  rw [Finset.card_univ] at hd'
  have hs' := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ (d : ℤ) by omega)
  rw [← hc] at hq
  push_cast at hd'
  linarith

variable [CharP K 2]

/-- Componentwise Koszul exactness in the region of positive total degree
for a summand shifted by at most (d−1) times the number of parameters. -/
theorem weighted_shifted_poly_exact {q : ℤ} {k d : ℕ} {x : Terms ι (Poly ι K)}
    (hx : Column (p+1) x) (hk : (k : ℤ) ≤ ((d : ℤ)-1) * Fintype.card ι) (hq : 0 < ((p+1 : ℕ) : ℤ) + q)
    (hd : ∀ s a, (x s).coeff a ≠ 0 →
      (d : ℤ) * ((Finsupp.degree a : ℕ) : ℤ) + k = q + (d : ℤ) * ((2*m : ℕ) : ℤ) * s.card)
    (hz : diff (powers X m) x = 0) :
    ∃ y, Column p y ∧ x = diff (powers X m) y := by
  obtain ⟨y,hy,he⟩ := down_stage hx m
  have hv : Cech.horizontal K ι (array (expand m x)) = 0 := by
    rw [← array_hor,← expand_diff,hz]
    have he' : expand m (0 : Terms ι (Poly ι K)) = 0 :=
      funext fun _ => map_zero _
    rw [he',map_zero]
  refine ⟨y,hy,expand_injective m (array_inj ?_)⟩
  rw [expand_diff,array_hor,he]
  let f := array (expand m x)
  funext e s
  change f e s = Cech.up (Cech.down f e) s
  have hu : Cech.up (f e) = 0 := congrFun hv e
  unfold Cech.down
  split
  · next hp =>
      have h := Cech.contract hp.choose (f e) s
      rw [hu,show Cech.cut hp.choose (0 : Finset ι → K) s = 0 by simp [Cech.cut],zero_add] at h
      exact h.symm
  next hp =>
    have hs : f e s = 0 := by
      by_contra hn
      exact hp (weighted_pivot_of_shift hx hk hq hd (s := s) (e := e) hn)
    simp [Cech.up,hs]

theorem shifted_poly_exact {q : ℤ} {k : ℕ} {x : Terms ι (Poly ι K)}
    (hx : Column (p+1) x) (hk : k ≤ Fintype.card ι) (hq : 0 < ((p+1 : ℕ) : ℤ) + q)
    (hd : ∀ s a, (x s).coeff a ≠ 0 →
      2 * ((Finsupp.degree a : ℕ) : ℤ) + k = q + 2 * ((2*m : ℕ) : ℤ) * s.card)
    (hz : diff (powers X m) x = 0) :
    ∃ y, Column p y ∧ x = diff (powers X m) y := by
  have hb : (k : ℤ) ≤ (((2 : ℕ) : ℤ)-1) * Fintype.card ι := by omega
  exact weighted_shifted_poly_exact hx hb hq hd hz

end CharTwo.Vertex.Stage
