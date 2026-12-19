import CharTwo.VertexAssociatedBasis

/-!
# Recovering the splitting and the leading product law

Subtracting the lift of the top component lowers the filtration index.
This makes the chosen linear lift bijective and computes multiplication
in its highest possible component without any choice of coordinates.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Associated.Choice

open Regular
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    {J : Increasing K R} {A : Associated K J HC HR}
    {G : Grading (algebraMap K C) HC} {L : Grading (algebraMap K R) HR}
    (B : Choice A G L)

/-- If all heights above m vanish, the lift represents the m-component. -/
theorem highest {x : C} {m : ℕ} (h : ∀ i, m < i → A.proj i x = 0) :
    A.Rep m (A.proj m x) (B.lift x) := by
  have hl : B.lift x - B.lift (A.proj m x) ∈ J.space ((m : ℤ)-1) := by
    obtain ⟨S,hS⟩ := A.decompose (x - A.proj m x)
    rw [← map_sub,← hS,map_sum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i < m
    · exact J.mono (show (i : ℤ) ≤ (m : ℤ)-1 by omega) (B.represent i _).choose
    have he : A.proj i (x - A.proj m x) = 0 := by
      rw [map_sub,A.proj_orthogonal]
      split
      · next he => subst i;exact sub_self _
      rw [h i (by omega),sub_zero]
    rw [he,map_zero]
    exact Submodule.zero_mem _
  have hz : A.Rep m 0 (B.lift x - B.lift (A.proj m x)) :=
    ⟨J.mono (by omega) hl,((J.term_zero_iff _).mpr hl).trans (map_zero _).symm⟩
  simpa only [zero_add,sub_add_cancel] using hz.add (B.represent m x)

theorem injective : Function.Injective B.lift := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨n,hp,hq⟩ := A.top hn
  exact hp ((B.highest hq).zero_of_lower (by rw [hx];exact Submodule.zero_mem _))

theorem surjective : Function.Surjective B.lift := by
  have h (n : ℕ) (y : R) (hy : y ∈ J.space ((n : ℤ)-1)) : ∃ z, B.lift z = y := by
    induction n generalizing y with
    | zero =>
      have hz := A.zero_low (show ((0 : ℕ) : ℤ)-1 < 0 by decide) ⟨y,hy⟩
      exact ⟨0,(map_zero _).trans hz.symm⟩
    | succ n ih =>
      rw [Nat.cast_succ,add_sub_cancel_right] at hy
      let z := A.equiv.symm (J.term n ⟨y,hy⟩)
      have hr : A.Rep n z y := ⟨hy,(A.equiv.apply_symm_apply _).symm⟩
      have he := B.represent n z
      rw [hr.fixed] at he
      obtain ⟨hl,hz⟩ := he
      have hdiff : y - B.lift z ∈ J.space ((n : ℤ)-1) :=
        (J.term_eq_iff ⟨y,hy⟩ ⟨B.lift z,hl⟩).mp (hr.choose_spec.trans hz.symm)
      obtain ⟨x,hx⟩ := ih _ hdiff
      exact ⟨x+z,by rw [map_add,hx,sub_add_cancel]⟩
  intro y
  obtain ⟨m,hm⟩ := J.exhaustive y
  exact h (m.toNat+1) y (J.mono (by omega) hm)

theorem no_higher {m : ℕ} {x : C} (hx : B.lift x ∈ J.space m) :
    ∀ i, m < i → A.proj i x = 0 := by
  intro i hi
  by_cases hz : x = 0
  · rw [hz,map_zero]
  obtain ⟨n,hp,hq⟩ := A.top hz
  by_cases hn : n < i
  · exact hq _ hn
  exact (hp ((B.highest hq).zero_of_lower (J.mono (by omega) hx))).elim

def equiv : C ≃ₗ[K] R := LinearEquiv.ofBijective B.lift ⟨B.injective,B.surjective⟩

theorem graded (q : ℤ) (x : C) : HR q (B.equiv x) ↔ HC q x := by
  change HR q (B.lift x) ↔ _
  rw [← L.fixed_iff,← B.commute,B.injective.eq_iff,G.fixed_iff]

theorem leading {m : ℕ} {x : C} {y : R} (h : A.Rep m x y) :
    ∀ i, m ≤ i → A.proj i (B.equiv.symm y) = if i=m then x else 0 := by
  have he : B.lift (B.equiv.symm y) = y := B.equiv.apply_symm_apply y
  have hh := B.no_higher (x := B.equiv.symm y) (m := m) (by rw [he];exact h.choose)
  intro i hi
  split
  · next hn =>
      subst i
      apply (B.highest hh).unique
      rw [he]
      exact h
  exact hh i (by omega)

/-- The Rees-ring isomorphism and induced internal grading suffice for
all the data used by the polynomial deformation. -/
def split : Split K HC HR where
  lift := B.equiv
  graded := B.graded
  proj := A.proj
  project := A.project G
  orthogonal := A.proj_orthogonal
  decompose := A.decompose
  leading := by
    intro n m x y hx hy
    have he := B.represent n x
    have hf := B.represent m y
    rw [hx] at he
    rw [hy] at hf
    have h := he.mul hf
    rw [← Nat.cast_add] at h
    exact B.leading h

end CharTwo.Vertex.Transfer.Associated.Choice

namespace CharTwo.Vertex.Transfer.Associated

open Regular
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    {J : Increasing K R}

def split (A : Associated K J HC HR) (G : Grading (algebraMap K C) HC)
    (L : Grading (algebraMap K R) HR) : Split K HC HR := (A.choose G L).some.split

end CharTwo.Vertex.Transfer.Associated
