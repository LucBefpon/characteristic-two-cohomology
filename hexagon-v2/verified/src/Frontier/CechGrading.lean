import Frontier.CechFaces

/-! # Support and total degree of Laurent coefficient arrays -/
namespace Frontier.Cech
set_option autoImplicit false
variable {K ι : Type} [CommRing K] [DecidableEq ι]

variable [Fintype ι] {p : ℕ} {n : ℤ}

omit [DecidableEq ι] in
theorem zero (p : ℕ) (n : ℤ) : laurent K ι p n 0 := by
  refine ⟨⟨∅,?_⟩,?_⟩ <;> intro e s he <;> exact False.elim (he rfl)

omit [DecidableEq ι] in
theorem sub {f g : Coeff K ι} (hf : laurent K ι p n f) (hg : laurent K ι p n g) :
    laurent K ι p n (f-g) := by
  obtain ⟨⟨T,hT⟩,df⟩ := hf
  obtain ⟨⟨U,hU⟩,dg⟩ := hg
  have h : ∀ e s, (f-g) e s ≠ 0 → f e s ≠ 0 ∨ g e s ≠ 0 := by
    intro e s hn
    by_cases hh : f e s = 0
    · exact Or.inr (fun h0 => hn (by simp [hh,h0]))
    exact Or.inl hh
  refine ⟨⟨T∪U,?_⟩,?_⟩
  · intro e s hn
    exact Finset.mem_union.mpr ((h e s hn).imp (hT e s) (hU e s))
  · intro e s hn
    exact (h e s hn).elim (df e s) (dg e s)

omit [DecidableEq ι] in
theorem bounded {f : Coeff K ι} (hf : laurent K ι p n f)
    (hp : Fintype.card ι < p) : f = 0 := by
  funext e s
  change f e s = 0
  by_contra h
  exact (not_le_of_gt hp) ((hf.2 e s h).1 ▸ s.card_le_univ)

omit [Fintype ι] in
theorem contributes {f : Coeff K ι} {e : ι → ℤ} {s : Finset ι}
    (hn : horizontal K ι f e s ≠ 0) : ∃ i ∈ s, f e (s.erase i) ≠ 0 := by
  by_contra h
  apply hn
  exact Finset.sum_eq_zero fun i hi => by
    by_contra hi'
    exact h ⟨i,hi,hi'⟩

theorem up_degree {f : Coeff K ι} (hf : laurent K ι p n f) :
    laurent K ι (p+1) (n+1) (horizontal K ι f) := by
  obtain ⟨⟨T,hT⟩,df⟩ := hf
  refine ⟨⟨T,?_⟩,?_⟩
  · intro e s hn
    obtain ⟨i,_,hi⟩ := contributes hn
    exact hT e (s.erase i) hi
  · intro e s hn
    obtain ⟨i,hi,hm⟩ := contributes hn
    obtain ⟨hc,ht,he⟩ := df e (s.erase i) hm
    rw [Finset.card_erase_of_mem hi] at hc
    have hp : 0 < s.card := Finset.card_pos.mpr ⟨i,hi⟩
    refine ⟨by omega,by omega,?_⟩
    exact fun j hj => Finset.mem_of_mem_erase (he j hj)

omit [DecidableEq ι] in
theorem positive_has_pivot {f : Coeff K ι} (hf : laurent K ι p n f)
    (hn : 0 < n) {e : ι → ℤ} {s : Finset ι} (hx : f e s ≠ 0) : ∃ j, 0 ≤ e j := by
  obtain ⟨hc,ht,_⟩ := hf.2 e s hx
  by_contra h
  have hneg : (∑ j, e j) ≤ ∑ _j : ι, (-1 : ℤ) := by
    apply Finset.sum_le_sum
    intro j _
    have : ¬ 0 ≤ e j := fun hj => h ⟨j,hj⟩
    omega
  rw [Finset.sum_const, Finset.card_univ, Int.nsmul_eq_mul] at hneg
  have : s.card ≤ Fintype.card ι := s.card_le_univ
  omega

end Frontier.Cech
