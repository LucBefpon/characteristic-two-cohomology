import CharTwo.VertexKoszul

/-!
# Eliminating redundant generators in positive Čech columns

Suppose each extra coordinate is nilpotent modulo the parameter powers.
Order faces by the number of extra coordinates. At the first remaining
level, the transition multiplier contains a factor in the ideal of the
parameter powers. The Koszul homotopy removes this level without
reintroducing any lower ones. Finitely many levels suffice.
-/

noncomputable section
namespace CharTwo.Vertex.Stage

set_option autoImplicit false

variable {ι R : Type} [CommRing R] [DecidableEq ι] {J s : Finset ι} {i : ι}
  {x : Terms ι R} {p c : ℕ} {w u : ι → R}

theorem erase_sdiff (s J : Finset ι) (i : ι) :
    s.erase i \ J = (s \ J).erase i := by
  ext j
  simp only [Finset.mem_sdiff,Finset.mem_erase,and_assoc]

theorem erase_sdiff_mem (s : Finset ι) (hi : i ∈ J) :
    s.erase i \ J = s \ J := by
  rw [erase_sdiff, Finset.erase_eq_of_notMem (by simp [hi])]

theorem Low.d (hx : Low J c x) (w : ι → R) : Low J c (diff w x) := by
  intro s hs
  rw [diff_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hl : (s.erase i \ J).card < c := by
    rw [erase_sdiff]
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _)) hs
  rw [hx _ hl,mul_zero]

theorem Low.mono {d : ℕ} (hx : Low J c x) (hd : d ≤ c) : Low J d x :=
  fun s hs => hx s (lt_of_lt_of_le hs hd)

theorem Low.scaled (hx : Low J c x) (u : ι → R) : Low J c (scale u x) := by
  intro s hs
  rw [scale_apply,hx s hs,mul_zero]

variable (two : ∀ a : R, a + a = 0)
include two

/-- Clear one level of the filtration by extra-coordinate count. -/
theorem clear_level (hc : 0 < c) (hx : Column (p+1) x) (hz : diff w x = 0)
    (hl : Low J c x) (hu : ∀ i, i ∉ J → u i ∈ Ideal.span (w '' (J : Set ι))) :
    ∃ y, Column p y ∧ Low J c y ∧ Low J (c+1) (scale u x - diff (u*w) y) := by
  have piece (E : Finset ι) : ∃ a, Column p a ∧ Low J c a ∧
      ((∃ i ∈ E, i ∉ J) → ∀ s, diff w a s = (∏ i ∈ E, u i) * x s) := by
    by_cases hE : ∃ i ∈ E, i ∉ J
    · obtain ⟨i,hi,hj⟩ := hE
      have hm : (∏ i ∈ E, u i) ∈ Ideal.span (w '' (J : Set ι)) := by
        rw [← Finset.prod_erase_mul E u hi]
        exact Ideal.mul_mem_left _ _ (hu i hj)
      obtain ⟨a,ha,hb,he⟩ := annihilate two hx hz hl hm
      exact ⟨a,ha,hb,fun _ => he⟩
    exact ⟨0,fun _ _ => rfl,fun _ _ => rfl,fun h => (hE h).elim⟩
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice piece
  let y : Terms ι R := fun s => (∏ i ∈ s ∩ J, u i) * a (s \ J) s
  have hy : Low J c y := by
    intro s hs
    exact mul_eq_zero_of_right _ ((ha _).2.1 s hs)
  refine ⟨y,fun s hs => mul_eq_zero_of_right _ ((ha _).1 s hs),hy,?_⟩
  intro s hs
  rw [Pi.sub_apply,sub_eq_zero,scale_apply]
  by_cases hc' : (s \ J).card < c
  · rw [hl s hc',mul_zero,hy.d _ s hc']
  have hsc : (s \ J).card = c := by omega
  have hE : ∃ i ∈ s \ J, i ∉ J := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (s \ J).card by omega)
    exact ⟨i,hi,(Finset.mem_sdiff.mp hi).2⟩
  rw [← Finset.prod_inter_mul_prod_sdiff s J u,mul_assoc,← (ha _).2.2 hE s,
      diff_apply,diff_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hj : i ∈ J
  · simp only [y,Pi.mul_apply,erase_sdiff_mem s hj,Finset.erase_inter]
    rw [← Finset.mul_prod_erase (s ∩ J) u (Finset.mem_inter.mpr ⟨hi,hj⟩),
        mul_mul_mul_comm]
  have hs' : (s.erase i \ J).card < c := by
    rw [erase_sdiff,Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hi,hj⟩),hsc]
    omega
  rw [hy _ hs', (ha _).2.1 _ hs',mul_zero,mul_zero,mul_zero]

omit two in
def powers (r : ι → R) (m : ℕ) (i : ι) := r i ^ (2*m)

omit two [DecidableEq ι] in
theorem powers_add (r : ι → R) (m n : ℕ) :
    powers r (m+n) = powers r n * powers r m := by
  funext i
  rw [Pi.mul_apply,powers,powers,powers,Nat.add_comm m n,Nat.mul_add,pow_add]

omit two [DecidableEq ι] in
theorem powers_zero (r : ι → R) (x : Terms ι R) : scale (powers r 0) x = x := by
  funext s
  simp [scale_apply,powers]

omit two in
theorem scale_diff_powers (r : ι → R) (m n : ℕ) (x : Terms ι R) :
    scale (powers r n) (diff (powers r m) x) =
      diff (powers r (m+n)) (scale (powers r n) x) := by
  rw [powers_add,scale_diff]

omit two [DecidableEq ι] in
theorem scale_powers (r : ι → R) (m n : ℕ) (x : Terms ι R) :
    scale (powers r n) (scale (powers r m) x) = scale (powers r (m+n)) x := by
  rw [powers_add,scale_scale]

/-- Each extra variable admits a power in the ideal of any fixed powers
of the parameters. The exponent may depend on the denominator stage. -/
def Redundant (r : ι → R) (J : Finset ι) : Prop :=
  ∀ m, ∃ n, ∀ i, i ∉ J → powers r n i ∈ Ideal.span (powers r m '' (J : Set ι))

variable [Fintype ι] {r : ι → R} {m : ℕ}

theorem eventually_exact (hr : Redundant r J) (fuel : ℕ)
    (hsize : Fintype.card ι < c + fuel) (hc : 0 < c)
    (hx : Column (p+1) x) (hz : diff (powers r m) x = 0) (hl : Low J c x) :
    ∃ n y, Column p y ∧ Low J c y ∧ scale (powers r n) x = diff (powers r (m+n)) y := by
  induction fuel generalizing c m x with
  | zero =>
    have he : x = 0 := funext fun s => hl s
      (lt_of_le_of_lt (s \ J).card_le_univ (by omega))
    exact ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,by rw [he,map_zero,map_zero]⟩
  | succ fuel ih =>
    obtain ⟨n,hn⟩ := hr m
    obtain ⟨y,hy,hly,he⟩ := clear_level two hc hx hz hl hn
    rw [← powers_add] at he
    have hcyc :
        diff (powers r (m+n)) (scale (powers r n) x - diff (powers r (m+n)) y) = 0 := by
      rw [map_sub,diff_sq two, ← scale_diff_powers,hz,map_zero,sub_zero]
    obtain ⟨k,z,hz',hlz,he'⟩ := ih (c := c+1) (by omega) (by omega)
      ((hx.scaled _).sub (hy.d _)) hcyc he
    rw [map_sub,scale_powers,scale_diff_powers, Nat.add_assoc] at he'
    refine ⟨n+k,z+scale (powers r k) y,hz'.add (hy.scaled _),
      (hlz.mono (Nat.le_succ _)).add (hly.scaled _),?_⟩
    rw [map_add]
    exact sub_eq_iff_eq_add.mp he'

/-- It is enough to solve the Koszul coboundary equation on the faces made
up entirely of parameters. The other faces can be treated after increasing
denominators, without a degree condition. -/
theorem of_core (hr : Redundant r J) (hx : Column (p+1) x) (hz : diff (powers r m) x = 0)
    (core : ∃ y, Column p y ∧ ∀ s ⊆ J, x s = diff (powers r m) y s) :
    ∃ n y, Column p y ∧ scale (powers r n) x = diff (powers r (m+n)) y := by
  obtain ⟨y,hy,he⟩ := core
  have hl : Low J 1 (x - diff (powers r m) y) := by
    intro s hs
    have hs' := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp
      (show (s \ J).card = 0 by omega))
    exact sub_eq_zero.mpr (he s hs')
  have hcyc : diff (powers r m) (x - diff (powers r m) y) = 0 := by
    rw [map_sub,hz,diff_sq two,sub_zero]
  obtain ⟨n,z,hz',_,he'⟩ := eventually_exact two hr (Fintype.card ι) (by omega) (by omega)
    (hx.sub (hy.d _)) hcyc hl
  rw [map_sub,scale_diff_powers] at he'
  refine ⟨n,z+scale (powers r n) y,hz'.add (hy.scaled _),?_⟩
  rw [map_add]
  exact sub_eq_iff_eq_add.mp he'

end CharTwo.Vertex.Stage
