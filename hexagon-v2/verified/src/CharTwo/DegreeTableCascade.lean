import CharTwo.DegreeTableBase

/-!
# Uniqueness of the recursive Kostant cascade and longest element

For any `CartanSystem`, every reflection-closed positive subsystem decomposes
into orthogonal irreducible components, each having a unique highest root.
Consequently the sequential cascade and the simultaneous componentwise cascade
agree and have a unique solution, whose reflection product is an involution
reversing the signs of all positive roots.
-/
namespace CharTwo.DegreeTable
open CharTwo
noncomputable section
set_option autoImplicit false

namespace CartanSystem
variable {n : ℕ} (R : CartanSystem n) {S T K : Finset (Fin n → ℤ)} {a b c : Fin n → ℤ}

/-- Perpendicular subsystem in simple-root coordinates. -/
def perp (S : Finset (Fin n → ℤ)) (a : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  S.filter (fun b => R.pair b a = 0)

/-- Reflection-closed subset of positive roots. -/
structure ReflClosed (S : Finset (Fin n → ℤ)) : Prop where
  sub : S ⊆ R.posRoots
  closed : ∀ a ∈ S, ∀ b ∈ S, R.rootRefl a b ∈ S ∨ -R.rootRefl a b ∈ S

theorem posRoots_reflClosed : R.ReflClosed R.posRoots :=
  ⟨Finset.Subset.refl _, fun _ ha _ hb => R.rootRefl_closed ha _ hb⟩

theorem ReflClosed.perp {R : CartanSystem n} {S : Finset (Fin n → ℤ)}
    (hs : R.ReflClosed S) (a : Fin n → ℤ) : R.ReflClosed (R.perp S a) := by
  refine ⟨(Finset.filter_subset _ _).trans hs.sub, fun x hx y hy => ?_⟩
  obtain ⟨hxS, hxa⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hya⟩ := Finset.mem_filter.mp hy
  have hp : R.pair (R.rootRefl x y) a = 0 := by
    unfold rootRefl pair
    rw [cartanPair_sub_left, cartanPair_smul_left]
    change R.pair y a - R.pair y x * R.pair x a = 0
    rw [hya, hxa, mul_zero, sub_zero]
  rcases hs.closed x hxS y hyS with h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨h, hp⟩)
  · refine Or.inr (Finset.mem_filter.mpr ⟨h, ?_⟩)
    unfold pair at hp ⊢
    rw [cartanPair_neg_left, hp, neg_zero]

theorem highest_restrict {S T : Finset (Fin n → ℤ)} {a : Fin n → ℤ}
    (h : Highest S a) (ht : T ⊆ S) (ha : a ∈ T) : Highest T a :=
  ⟨ha, fun b hb hba => h.2 b (ht hb) (AddSubmonoid.closure_mono (Finset.coe_subset.mpr ht) hba)⟩

theorem closure_coordSum_pos {R : CartanSystem n} {S : Finset (Fin n → ℤ)}
    (hs : S ⊆ R.posRoots) {z : Fin n → ℤ} (hz : z ∈ AddSubmonoid.closure (S : Set (Fin n → ℤ))) :
    z = 0 ∨ 0 < coordSum z := by
  induction hz using AddSubmonoid.closure_induction with
  | mem x hx => exact Or.inr (coordSum_pos_of_nonneg (R.pos_nonneg x (hs hx)) (R.pos_nonzero x (hs hx)))
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · rw [add_zero]; exact Or.inr hx
    exact Or.inr (by rw [coordSum_add]; omega)

theorem coordSum_strict {R : CartanSystem n} {S : Finset (Fin n → ℤ)} (hs : S ⊆ R.posRoots)
    {a b : Fin n → ℤ} (h : a - b ∈ AddSubmonoid.closure (S : Set (Fin n → ℤ))) (hne : a ≠ b) :
    coordSum b < coordSum a := by
  have hp := (closure_coordSum_pos hs h).resolve_left (sub_ne_zero.mpr hne)
  rw [coordSum_sub] at hp
  omega

/-- Every positive root in `S` has nonnegative pairing with any `Highest S a`. -/
theorem ReflClosed.highest_nonneg {R : CartanSystem n} {S : Finset (Fin n → ℤ)}
    (hs : R.ReflClosed S) (high : Highest S a) {b : Fin n → ℤ} (hb : b ∈ S) :
    0 ≤ R.pair b a := by
  by_contra! hneg
  let k : ℤ := -R.pair b a
  have hk : 1 ≤ k := by omega
  have hr : R.rootRefl a b = b + k • a := by
    unfold rootRefl
    change b - R.pair b a • a = b + (-R.pair b a) • a
    rw [neg_smul, sub_eq_add_neg]
  have hpos : R.rootRefl a b ∈ S := by
    rcases hs.closed a high.1 b hb with h | h
    · exact h
    · exfalso
      have hc1 : 0 < coordSum (R.rootRefl a b) := by
        rw [hr, coordSum_add, coordSum_smul]
        have ha := coordSum_pos_of_nonneg (R.pos_nonneg a (hs.sub high.1)) (R.pos_nonzero a (hs.sub high.1))
        have hb' := coordSum_pos_of_nonneg (R.pos_nonneg b (hs.sub hb)) (R.pos_nonzero b (hs.sub hb))
        nlinarith
      have hc2 : 0 < coordSum (-R.rootRefl a b) :=
        coordSum_pos_of_nonneg (R.pos_nonneg _ (hs.sub h)) (R.pos_nonzero _ (hs.sub h))
      have hnegsum : coordSum (-R.rootRefl a b) = -coordSum (R.rootRefl a b) := by
        simp [coordSum]
      omega
  have hmem : R.rootRefl a b - a ∈ AddSubmonoid.closure (S : Set (Fin n → ℤ)) := by
    have hsub : R.rootRefl a b - a = b + (k - 1).toNat • a := by
      rw [hr, ← natCast_zsmul, Int.toNat_of_nonneg (by omega), sub_smul, one_smul]
      abel
    rw [hsub]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hb)
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure high.1) _)
  have heq := high.2 _ hpos hmem
  have hcs := congrArg coordSum heq
  rw [hr, coordSum_add, coordSum_smul] at hcs
  have ha_pos := coordSum_pos_of_nonneg (R.pos_nonneg a (hs.sub high.1)) (R.pos_nonzero a (hs.sub high.1))
  have hb_pos := coordSum_pos_of_nonneg (R.pos_nonneg b (hs.sub hb)) (R.pos_nonzero b (hs.sub hb))
  nlinarith

/-- Any `b ∈ S` distinct from a `Highest S a` satisfies `⟨b, a^∨⟩ ≤ 1`. -/
theorem ReflClosed.highest_le_one {R : CartanSystem n} {S : Finset (Fin n → ℤ)}
    (hs : R.ReflClosed S) (high : Highest S a) {b : Fin n → ℤ} (hb : b ∈ S) (hne : b ≠ a) :
    R.pair b a ≤ 1 := by
  by_contra! hgt
  have haR := hs.sub high.1
  have hbR := hs.sub hb
  have hba_pos : 0 < R.pair a b := (R.pair_pos_iff haR hbR).mpr (by omega)
  have hba_one : R.pair a b = 1 := by
    by_contra hn1
    have h1 := R.B_pair haR b
    have h2 := R.B_pair hbR a
    have hBa := R.pos_def a (R.pos_nonzero a haR)
    have hBb := R.pos_def b (R.pos_nonzero b hbR)
    have hdiff := R.pos_def (b - a) (sub_ne_zero.mpr hne)
    change 0 < R.B a a at hBa
    change 0 < R.B b b at hBb
    change 0 < R.B (b - a) (b - a) at hdiff
    rw [R.B_sub_left, R.B_sub_right, R.B_sub_right, R.B_symm a b] at hdiff
    have hsym := R.B_symm b a
    have hge1 : 2 ≤ R.pair b a := by omega
    have hge2 : 2 ≤ R.pair a b := by omega
    nlinarith
  have hdiff_mem : a - b ∈ S := by
    have hr := hs.closed b hb a high.1
    unfold rootRefl at hr
    rw [hba_one, one_smul] at hr
    rcases hr with h | h
    · exact h
    · rw [neg_sub] at h
      exact (hne (high.2 _ hb (AddSubmonoid.subset_closure h))).elim
  have h0 := hs.highest_nonneg high hdiff_mem
  unfold pair at h0
  rw [cartanPair_sub_left] at h0
  change 0 ≤ R.pair a a - R.pair b a at h0
  rw [R.pair_self_two haR] at h0
  have h2 : R.pair b a = 2 := by omega
  have hr := hs.closed a high.1 b hb
  unfold rootRefl at hr
  rw [h2] at hr
  rcases hr with h | h
  · have h1 := hs.highest_nonneg high h
    unfold pair at h1
    rw [cartanPair_sub_left, cartanPair_smul_left] at h1
    change 0 ≤ R.pair b a - 2 * R.pair a a at h1
    rw [h2, R.pair_self_two haR] at h1
    omega
  · have hsub : -(b - (2 : ℤ) • a) - a = a - b := by abel
    have hh := high.2 _ h (hsub ▸ AddSubmonoid.subset_closure hdiff_mem)
    have hba0 : b - a = 0 := by
      have : -(b - (2 : ℤ) • a) - a = 0 := by rw [hh, sub_self]
      rw [hsub] at this
      have hneg := congrArg Neg.neg this
      simpa using hneg
    exact hne (sub_eq_zero.mp hba0)

theorem ReflClosed.highest_diff {R : CartanSystem n} {S : Finset (Fin n → ℤ)}
    (hs : R.ReflClosed S) (high : Highest S a) {b : Fin n → ℤ} (hb : b ∈ S) (hne : b ≠ a)
    (hp : R.pair b a ≠ 0) : a - b ∈ S := by
  have he : R.pair b a = 1 := by
    have := hs.highest_nonneg high hb
    have := hs.highest_le_one high hb hne
    omega
  have hr := hs.closed a high.1 b hb
  unfold rootRefl at hr
  rw [he, one_smul] at hr
  rcases hr with h | h
  · have hh := hs.highest_nonneg high h
    unfold pair at hh
    rw [cartanPair_sub_left] at hh
    change 0 ≤ R.pair b a - R.pair a a at hh
    rw [he, R.pair_self_two (hs.sub high.1)] at hh
    omega
  · rwa [neg_sub] at h

theorem ReflClosed.highest_orthogonal {R : CartanSystem n} {S : Finset (Fin n → ℤ)}
    (hs : R.ReflClosed S) (ha : Highest S a) (hb : Highest S b) (hne : b ≠ a) :
    R.pair b a = 0 := by
  by_contra hp
  exact hne (hb.2 a ha.1 (AddSubmonoid.subset_closure (hs.highest_diff ha hb.1 hne hp))).symm

/-- Non-orthogonality chain inside a positive subsystem `S`. -/
inductive Linked (S : Finset (Fin n → ℤ)) (a : Fin n → ℤ) : (Fin n → ℤ) → Prop
  | refl (ha : a ∈ S) : Linked S a a
  | step {b c : Fin n → ℤ} (prev : Linked S a b) (hc : c ∈ S) (edge : R.pair b c ≠ 0) :
      Linked S a c

theorem Linked.left {R : CartanSystem n} {S : Finset (Fin n → ℤ)} {a b : Fin n → ℤ}
    (h : R.Linked S a b) : a ∈ S := by
  induction h with
  | refl ha => exact ha
  | step _ _ _ ih => exact ih

theorem Linked.right {R : CartanSystem n} {S : Finset (Fin n → ℤ)} {a b : Fin n → ℤ}
    (h : R.Linked S a b) : b ∈ S := by
  cases h with
  | refl ha => exact ha
  | step _ hc _ => exact hc

theorem Linked.trans {R : CartanSystem n} {S : Finset (Fin n → ℤ)} {a b c : Fin n → ℤ}
    (h : R.Linked S a b) (h' : R.Linked S b c) : R.Linked S a c := by
  induction h' with
  | refl => exact h
  | step _ hc e ih => exact ih.step hc e

theorem Linked.symm {R : CartanSystem n} {S : Finset (Fin n → ℤ)}
    (hs : R.ReflClosed S) (h : R.Linked S a b) : R.Linked S b a := by
  induction h with
  | refl ha => exact .refl ha
  | step prev hc edge ih =>
    exact ((Linked.refl hc).step prev.right
      (mt (R.pair_zero_iff (hs.sub hc) (hs.sub prev.right)).mp edge)).trans ih

theorem Linked.common {R : CartanSystem n} {S : Finset (Fin n → ℤ)}
    (hs : R.ReflClosed S) (h : R.Linked S a b) :
    ∃ x ∈ S, R.pair x a ≠ 0 ∧ R.pair x b ≠ 0 := by
  induction h with
  | refl ha =>
    have h2 : R.pair a a ≠ 0 := by rw [R.pair_self_two (hs.sub ha)]; decide
    exact ⟨a, ha, h2, h2⟩
  | @step b c prev hc edge ih =>
    obtain ⟨x, hx, hxa, hxb⟩ := ih
    by_cases hxc : R.pair x c = 0
    · by_cases hba : R.pair b a = 0
      · have hy : R.pair (R.rootRefl b x) a ≠ 0 := by
          unfold rootRefl pair
          rw [cartanPair_sub_left, cartanPair_smul_left]
          change R.pair x a - R.pair x b * R.pair b a ≠ 0
          rw [hba, mul_zero, sub_zero]; exact hxa
        have hz : R.pair (R.rootRefl b x) c ≠ 0 := by
          unfold rootRefl pair
          rw [cartanPair_sub_left, cartanPair_smul_left]
          change R.pair x c - R.pair x b * R.pair b c ≠ 0
          rw [hxc, zero_sub]
          exact neg_ne_zero.mpr (mul_ne_zero hxb edge)
        rcases hs.closed b prev.right x hx with h | h
        · exact ⟨_, h, hy, hz⟩
        · exact ⟨_, h, by unfold pair; rw [cartanPair_neg_left]; exact neg_ne_zero.mpr hy,
            by unfold pair; rw [cartanPair_neg_left]; exact neg_ne_zero.mpr hz⟩
      · exact ⟨b, prev.right, hba, edge⟩
    · exact ⟨x, hx, hxa, hxc⟩

open Classical in
/-- Irreducible component of `a` inside `S`. -/
def component (S : Finset (Fin n → ℤ)) (a : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  S.filter (fun b => R.Linked S a b)

theorem mem_component {R : CartanSystem n} :
    b ∈ R.component S a ↔ R.Linked S a b := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨h.right, h⟩⟩

theorem component_subset (S : Finset (Fin n → ℤ)) (a : Fin n → ℤ) :
    R.component S a ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem component_self {R : CartanSystem n} (ha : a ∈ S) : a ∈ R.component S a :=
  mem_component.mpr (.refl ha)

theorem component_orthogonal {R : CartanSystem n} {x y : Fin n → ℤ}
    (hx : x ∈ R.component S a) (hy : y ∈ S) (hn : y ∉ R.component S a) :
    R.pair x y = 0 := by
  by_contra he
  exact hn (mem_component.mpr ((mem_component.mp hx).step hy he))

theorem ReflClosed.component {R : CartanSystem n} (hs : R.ReflClosed S) (a : Fin n → ℤ) :
    R.ReflClosed (R.component S a) := by
  refine ⟨(R.component_subset S a).trans hs.sub, fun x hx y hy => ?_⟩
  have hmem : ∀ z ∈ S, R.pair x z ≠ 0 → z ∈ R.component S a := fun z hz hne =>
    mem_component.mpr ((mem_component.mp hx).step hz hne)
  have hmem' : ∀ z ∈ S, R.pair y z ≠ 0 → z ∈ R.component S a := fun z hz hne =>
    mem_component.mpr ((mem_component.mp hy).step hz hne)
  have hnot_orth : ∀ z ∈ S, (z = R.rootRefl x y ∨ z = -R.rootRefl x y) → z ∈ R.component S a := by
    intro z hz hzeq
    by_contra hn
    have hzx := component_orthogonal hx hz hn
    have hzy := component_orthogonal hy hz hn
    have hxz := (R.pair_zero_iff (hs.sub (R.component_subset S a hx)) (hs.sub hz)).mp hzx
    have hyz := (R.pair_zero_iff (hs.sub (R.component_subset S a hy)) (hs.sub hz)).mp hzy
    have hzz : R.pair z z = 0 := by
      rcases hzeq with hzr | hzr
      · calc R.pair z z = R.pair (R.rootRefl x y) z := by rw [hzr]
          _ = R.pair y z - R.pair y x * R.pair x z := by
              unfold rootRefl pair
              rw [cartanPair_sub_left, cartanPair_smul_left]
          _ = 0 := by rw [hzy, hzx, mul_zero, sub_zero]
      · calc R.pair z z = R.pair (-R.rootRefl x y) z := by rw [hzr]
          _ = -(R.pair y z - R.pair y x * R.pair x z) := by
              unfold pair
              rw [cartanPair_neg_left]
              unfold rootRefl
              rw [cartanPair_sub_left, cartanPair_smul_left]
              rfl
          _ = 0 := by rw [hzy, hzx, mul_zero, sub_zero, neg_zero]
    have := R.pair_self_two (hs.sub hz)
    omega
  rcases hs.closed x (R.component_subset S a hx) y (R.component_subset S a hy) with h | h
  · exact Or.inl (hnot_orth _ h (Or.inl rfl))
  · exact Or.inr (hnot_orth _ h (Or.inr rfl))

theorem ReflClosed.component_eq {R : CartanSystem n} (hs : R.ReflClosed S)
    (hb : b ∈ R.component S a) : R.component S b = R.component S a := by
  have h := mem_component.mp hb
  exact Finset.ext fun _ => mem_component.trans <|
    Iff.trans ⟨fun e => h.trans e, fun e => (h.symm hs).trans e⟩ mem_component.symm

theorem ReflClosed.linked_highest_unique {R : CartanSystem n} (hs : R.ReflClosed S)
    (ha : Highest S a) (hb : Highest S b) (hab : R.Linked S a b) : b = a := by
  by_contra hne
  obtain ⟨x, hx, hxa, hxb⟩ := hab.common hs
  have he := hs.highest_orthogonal hb ha (Ne.symm hne)
  have hx' : x ≠ a := fun e => hxb (e ▸ he)
  have hp := hs.highest_nonneg hb (hs.highest_diff ha hx hx' hxa)
  have hq := hs.highest_nonneg hb hx
  unfold pair at hp
  rw [cartanPair_sub_left] at hp
  change 0 ≤ R.pair a b - R.pair x b at hp
  omega

theorem ReflClosed.highest_component {R : CartanSystem n} (hs : R.ReflClosed S) :
    Highest S a ↔ Highest (R.component S a) a := by
  refine ⟨fun h => highest_restrict h (R.component_subset _ _) (component_self h.1), fun h => ?_⟩
  have ha := R.component_subset _ _ h.1
  have hsc := hs.component a
  have hp : ∀ b ∈ S, b ∉ R.component S a → R.pair b a = 0 := fun b hb hn =>
    (R.pair_zero_iff (hs.sub ha) (hs.sub hb)).mp (component_orthogonal h.1 hb hn)
  have hpos : ∀ b ∈ S, 0 ≤ R.pair b a := fun b hb => by
    by_cases hn : b ∈ R.component S a
    · exact hsc.highest_nonneg h hn
    · exact (hp b hb hn).ge
  refine ⟨ha, fun b hb hba => ?_⟩
  have hm : 0 ≤ R.pair (b - a) a := by
    have hcl : ∀ z ∈ AddSubmonoid.closure (S : Set (Fin n → ℤ)), 0 ≤ R.pair z a := by
      intro z hz
      induction hz using AddSubmonoid.closure_induction with
      | mem x hx => exact hpos x hx
      | zero => simp [pair, cartanPair]
      | add x y _ _ hx hy =>
        unfold pair at hx hy ⊢
        rw [cartanPair_add_left]
        exact add_nonneg hx hy
    exact hcl (b - a) hba
  unfold pair at hm
  rw [cartanPair_sub_left] at hm
  change 0 ≤ R.pair b a - R.pair a a at hm
  rw [R.pair_self_two (hs.sub ha)] at hm
  by_contra hne
  by_cases h' : b ∈ R.component S a
  · have := hsc.highest_le_one h h' hne
    omega
  · rw [hp b hb h'] at hm
    omega

theorem above_highest {R : CartanSystem n} {S : Finset (Fin n → ℤ)} (hs : S ⊆ R.posRoots)
    (hb : b ∈ S) : ∃ a, Highest S a ∧ a - b ∈ AddSubmonoid.closure (S : Set (Fin n → ℤ)) := by
  classical
  let M := AddSubmonoid.closure (S : Set (Fin n → ℤ))
  let U := S.filter (fun a => a - b ∈ M)
  have hu : U.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, by rw [sub_self]; exact M.zero_mem⟩⟩
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image U coordSum hu
  obtain ⟨ha, hab⟩ := Finset.mem_filter.mp ha
  refine ⟨a, ⟨ha, fun x hx hxa => ?_⟩, hab⟩
  by_contra hne
  have hxb : x - b ∈ M := by simpa only [sub_add_sub_cancel] using M.add_mem hxa hab
  exact (not_lt.mpr (hm x (Finset.mem_filter.mpr ⟨hx, hxb⟩))) (coordSum_strict hs hxa hne)

/-- Greatest root in its irreducible component. -/
def ComponentHighest (S : Finset (Fin n → ℤ)) (a : Fin n → ℤ) : Prop :=
  a ∈ S ∧ ∀ b ∈ R.component S a,
    a - b ∈ AddSubmonoid.closure (R.component S a : Set (Fin n → ℤ))

theorem ReflClosed.highest_iff_componentHighest {R : CartanSystem n} (hs : R.ReflClosed S) :
    Highest S a ↔ R.ComponentHighest S a := by
  constructor
  · intro h
    refine ⟨h.1, fun b hb => ?_⟩
    obtain ⟨z, hz, hzb⟩ := above_highest (hs.component a).sub hb
    have he := hs.component_eq hz.1
    have hzs : Highest S z := hs.highest_component.mpr (by rwa [he])
    exact hs.linked_highest_unique h hzs (mem_component.mp hz.1) ▸ hzb
  · intro h
    refine hs.highest_component.mpr ⟨component_self h.1, fun b hb hba => ?_⟩
    by_contra hne
    exact (coordSum_strict (hs.component a).sub hba hne).asymm
      (coordSum_strict (hs.component a).sub (h.2 b hb) (Ne.symm hne))

/-- Every connected component of a reflection-closed subsystem has a UNIQUE highest root. -/
theorem ReflClosed.unique_highest_in_component {R : CartanSystem n} (hs : R.ReflClosed S)
    (ha : a ∈ S) : ∃! b, b ∈ R.component S a ∧ R.ComponentHighest S b := by
  obtain ⟨b, hb, -⟩ := above_highest (hs.component a).sub (component_self ha)
  have he := hs.component_eq hb.1
  have hbs : Highest S b := hs.highest_component.mpr (by rwa [he])
  refine ⟨b, ⟨hb.1, hs.highest_iff_componentHighest.mp hbs⟩, fun c hc => ?_⟩
  exact hs.linked_highest_unique hbs (hs.highest_iff_componentHighest.mpr hc.2)
    (mem_component.mp (by rw [he]; exact hc.1))

open Classical in
def highestLayer (S : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  S.filter (R.ComponentHighest S)

def orthogonalTo (S H : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  S.filter (fun b => ∀ a ∈ H, R.pair b a = 0)

theorem orthogonalTo_insert (S H : Finset (Fin n → ℤ)) (a : Fin n → ℤ) :
    R.orthogonalTo S (insert a H) = R.orthogonalTo (R.perp S a) H := by
  ext b
  simp only [orthogonalTo, perp, Finset.mem_filter, Finset.forall_mem_insert, and_assoc]

theorem orthogonalTo_empty (S : Finset (Fin n → ℤ)) : R.orthogonalTo S ∅ = S := by
  simp [orthogonalTo]

/-- Simultaneous componentwise Kostant cascade (matching `AffineGroup.Flag.Data.ComponentCascade`). -/
inductive ComponentCascade (R : CartanSystem n) :
    Finset (Fin n → ℤ) → Finset (Fin n → ℤ) → Prop
  | empty : ComponentCascade R ∅ ∅
  | round {S K : Finset (Fin n → ℤ)} (hs : S.Nonempty)
      (rest : ComponentCascade R (R.orthogonalTo S (R.highestLayer S)) K) :
      ComponentCascade R S (R.highestLayer S ∪ K)

theorem ComponentCascade.unique {R : CartanSystem n} {K₁ K₂ : Finset (Fin n → ℤ)}
    (h₁ : R.ComponentCascade S K₁) (h₂ : R.ComponentCascade S K₂) : K₁ = K₂ := by
  induction h₁ generalizing K₂ with
  | empty =>
    cases h₂ with
    | empty => rfl
    | round h => exact (Finset.not_nonempty_empty h).elim
  | round _ _ ih =>
    cases h₂ with
    | empty => exact (Finset.not_nonempty_empty ‹_›).elim
    | round _ rest => rw [ih rest]

theorem ReflClosed.extract {R : CartanSystem n} (hs : R.ReflClosed S)
    (h : Cascade R.C R.coroot S K) (ha : Highest S a) :
    ∃ D, Cascade R.C R.coroot (R.perp S a) D ∧ K = insert a D := by
  induction h with
  | empty => exact (Finset.notMem_empty a ha.1).elim
  | @step S K b hb rest ih =>
    by_cases e : a = b
    · subst b; exact ⟨K, rest, rfl⟩
    have ha' : Highest (R.perp S b) a :=
      highest_restrict ha (Finset.filter_subset _ _)
        (Finset.mem_filter.mpr ⟨ha.1, hs.highest_orthogonal hb ha e⟩)
    have hb' : Highest (R.perp S a) b :=
      highest_restrict hb (Finset.filter_subset _ _)
        (Finset.mem_filter.mpr ⟨hb.1, hs.highest_orthogonal ha hb (Ne.symm e)⟩)
    obtain ⟨D, hd, rfl⟩ := ih (hs.perp b) ha'
    refine ⟨insert b D, Cascade.step hb' ?_, Finset.insert_comm _ _ _⟩
    change Cascade R.C R.coroot ((S.filter (fun x => R.pair x a = 0)).filter (fun x => R.pair x b = 0)) D
    rw [Finset.filter_comm]
    exact hd

theorem ReflClosed.extract_layer {R : CartanSystem n} (hs : R.ReflClosed S)
    (h : Cascade R.C R.coroot S K) {H : Finset (Fin n → ℤ)} (hh : ∀ x ∈ H, Highest S x) :
    R.ReflClosed (R.orthogonalTo S H) ∧
      ∃ D, Cascade R.C R.coroot (R.orthogonalTo S H) D ∧ K = H ∪ D := by
  induction H using Finset.induction_on generalizing S K with
  | empty => rw [orthogonalTo_empty]; exact ⟨hs, K, h, (Finset.empty_union _).symm⟩
  | @insert a H ha ih =>
    rw [orthogonalTo_insert]
    have haH := hh a (Finset.mem_insert_self _ _)
    obtain ⟨D, hd, rfl⟩ := hs.extract h haH
    have hH : ∀ x ∈ H, Highest (R.perp S a) x := fun x hx =>
      let hxH := hh x (Finset.mem_insert_of_mem hx)
      highest_restrict hxH (Finset.filter_subset _ _)
        (Finset.mem_filter.mpr ⟨hxH.1, hs.highest_orthogonal haH hxH (fun e => ha (e ▸ hx))⟩)
    obtain ⟨hs', E, he, rfl⟩ := ih (hs.perp a) hd hH
    exact ⟨hs', E, he, (Finset.insert_union _ _ _).symm⟩

theorem ReflClosed.insert_layer {R : CartanSystem n} (hs : R.ReflClosed S)
    {H : Finset (Fin n → ℤ)} (hh : ∀ x ∈ H, Highest S x)
    (h : Cascade R.C R.coroot (R.orthogonalTo S H) K) :
    Cascade R.C R.coroot S (H ∪ K) := by
  induction H using Finset.induction_on generalizing S with
  | empty => rw [Finset.empty_union]; rwa [orthogonalTo_empty] at h
  | @insert a H ha ih =>
    rw [orthogonalTo_insert] at h
    rw [Finset.insert_union]
    have haH := hh a (Finset.mem_insert_self _ _)
    refine Cascade.step haH (ih (hs.perp a) ?_ h)
    intro x hx
    have hxH := hh x (Finset.mem_insert_of_mem hx)
    exact highest_restrict hxH (Finset.filter_subset _ _)
      (Finset.mem_filter.mpr ⟨hxH.1, hs.highest_orthogonal haH hxH (fun e => ha (e ▸ hx))⟩)

theorem ReflClosed.after_layer {R : CartanSystem n} (hs : R.ReflClosed S)
    {H : Finset (Fin n → ℤ)} (hh : ∀ x ∈ H, Highest S x) :
    R.ReflClosed (R.orthogonalTo S H) := by
  induction H using Finset.induction_on generalizing S with
  | empty => rwa [orthogonalTo_empty]
  | @insert a H ha ih =>
    rw [orthogonalTo_insert]
    have haH := hh a (Finset.mem_insert_self _ _)
    refine ih (hs.perp a) fun x hx => ?_
    have hxH := hh x (Finset.mem_insert_of_mem hx)
    exact highest_restrict hxH (Finset.filter_subset _ _)
      (Finset.mem_filter.mpr ⟨hxH.1, hs.highest_orthogonal haH hxH (fun e => ha (e ▸ hx))⟩)

theorem ReflClosed.next_strict {R : CartanSystem n} (hs : R.ReflClosed S) (hne : S.Nonempty) :
    R.orthogonalTo S (R.highestLayer S) ⊂ S := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, ⟨_, hb⟩, -⟩ := hs.unique_highest_in_component ha
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have hmem : b ∈ R.highestLayer S := by
    classical
    exact Finset.mem_filter.mpr ⟨hb.1, hb⟩
  have he := (Finset.mem_filter.mp (h hb.1)).2 b hmem
  rw [R.pair_self_two (hs.sub hb.1)] at he
  contradiction

/-- Sequential cascade and simultaneous componentwise cascade coincide. -/
theorem ReflClosed.cascade_iff_componentCascade {R : CartanSystem n} (hs : R.ReflClosed S) :
    Cascade R.C R.coroot S K ↔ R.ComponentCascade S K := by
  have hlayer : ∀ (T : Finset (Fin n → ℤ)), R.ReflClosed T →
      ∀ x ∈ R.highestLayer T, Highest T x := fun T hT x hx => by
    classical
    exact hT.highest_iff_componentHighest.mpr (Finset.mem_filter.mp hx).2
  constructor
  · intro h
    induction S using Finset.strongInductionOn generalizing K
    next S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · have hK : K = ∅ := Finset.Subset.antisymm h.subset (Finset.empty_subset _)
        subst K; exact .empty
      obtain ⟨hs', D, hd, rfl⟩ := hs.extract_layer h (hlayer S hs)
      exact .round hne (ih _ (hs.next_strict hne) hs' hd)
  · intro h
    induction h with
    | empty => exact .empty
    | round _ _ ih =>
      exact hs.insert_layer (hlayer _ hs) (ih (hs.after_layer (hlayer _ hs)))

/-- The Kostant cascade of `R` is unique and coincides with the componentwise cascade. -/
theorem componentCascade_valid : R.ComponentCascade R.posRoots R.cascade :=
  R.posRoots_reflClosed.cascade_iff_componentCascade.mp R.cascade_valid

theorem cascade_unique {K : Finset (Fin n → ℤ)} (h : Cascade R.C R.coroot R.posRoots K) :
    K = R.cascade :=
  (R.posRoots_reflClosed.cascade_iff_componentCascade.mp h).unique R.componentCascade_valid

theorem cascade_perpendicular {S K : Finset (Fin n → ℤ)} (c : Cascade R.C R.coroot S K)
    (hs : S ⊆ R.posRoots) (ha : a ∈ K) (hb : b ∈ K) (hne : a ≠ b) :
    R.pair a b = 0 := by
  induction c with
  | empty => simp at ha
  | @step S K u high rest ih =>
    have hp : ∀ x ∈ K, R.pair x u = 0 := fun x hx => (Finset.mem_filter.mp (rest.subset hx)).2
    have hsub := (Finset.filter_subset (fun b => cartanPair R.C b (R.coroot u) = 0) S).trans hs
    rcases Finset.mem_insert.mp ha with rfl | haK
    · have hb' := (Finset.mem_insert.mp hb).resolve_left hne.symm
      exact (R.pair_zero_iff (hs high.1) (hsub (rest.subset hb'))).mpr (hp _ hb')
    rcases Finset.mem_insert.mp hb with rfl | hbK
    · exact hp _ haK
    · exact ih hsub haK hbK

theorem w₀_pair_cascade (ha : a ∈ R.cascade) (x : Fin n → ℤ) :
    R.pair (R.w₀ x) a = -R.pair x a := by
  unfold w₀ reflectSum pair
  rw [cartanPair_sub_left, cartanPair_sum_left, Finset.sum_eq_single a]
  · rw [cartanPair_smul_left]
    change cartanPair R.C x (R.coroot a) - cartanPair R.C x (R.coroot a) * R.pair a a = _
    rw [R.pair_self_two (R.cascade_valid.subset ha)]
    ring
  · intro b hb hne
    rw [cartanPair_smul_left]
    change cartanPair R.C x (R.coroot b) * R.pair b a = 0
    rw [R.cascade_perpendicular R.cascade_valid (Finset.Subset.refl _) hb ha hne, mul_zero]
  · intro h; exact (h ha).elim

/-- The cascade reflection product `w₀` is an involution. -/
theorem w₀_involutive (x : Fin n → ℤ) : R.w₀ (R.w₀ x) = x := by
  have he : ∑ b ∈ R.cascade, cartanPair R.C (R.w₀ x) (R.coroot b) • b =
      -(∑ b ∈ R.cascade, cartanPair R.C x (R.coroot b) • b) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    change R.pair (R.w₀ x) b • b = -(R.pair x b • b)
    rw [R.w₀_pair_cascade hb, neg_smul]
  change R.w₀ x - ∑ b ∈ R.cascade, cartanPair R.C (R.w₀ x) (R.coroot b) • b = x
  rw [he]
  unfold w₀ reflectSum
  abel

private theorem step_reflectSum (ha : a ∈ R.posRoots)
    (hc : ∀ b ∈ K, R.pair b a = 0) (x : Fin n → ℤ) :
    reflectSum R.C R.coroot (insert a K) x = R.rootRefl a (reflectSum R.C R.coroot K x) ∧
      R.pair (reflectSum R.C R.coroot (insert a K) x) a = -R.pair x a := by
  have h2 := R.pair_self_two ha
  have hn : a ∉ K := fun h => by have := hc a h; omega
  have hz : R.pair (reflectSum R.C R.coroot K x) a = R.pair x a := by
    unfold reflectSum pair
    rw [cartanPair_sub_left, cartanPair_sum_left,
      Finset.sum_eq_zero fun b hb => by
        rw [cartanPair_smul_left]; change _ * R.pair b a = 0; rw [hc b hb, mul_zero],
      sub_zero]
  have hm : reflectSum R.C R.coroot (insert a K) x = R.rootRefl a (reflectSum R.C R.coroot K x) := by
    rw [rootRefl, hz]
    unfold reflectSum
    rw [Finset.sum_insert hn]
    unfold pair
    abel
  refine ⟨hm, ?_⟩
  rw [hm]
  unfold rootRefl pair
  rw [cartanPair_sub_left, cartanPair_smul_left]
  change R.pair (reflectSum R.C R.coroot K x) a -
    R.pair (reflectSum R.C R.coroot K x) a * R.pair a a = -R.pair x a
  rw [hz, h2]
  ring

private theorem reflClosed_reflectSum {S T K : Finset (Fin n → ℤ)} (hs : R.ReflClosed S)
    (c : Cascade R.C R.coroot T K) (ht : T ⊆ S) (hb : b ∈ S) :
    reflectSum R.C R.coroot K b ∈ S ∨ -reflectSum R.C R.coroot K b ∈ S := by
  induction c with
  | empty => exact Or.inl (by simp [reflectSum, hb])
  | @step T K a high rest ih =>
    have ha := ht high.1
    have hp : ∀ x ∈ K, R.pair x a = 0 := fun x hx => (Finset.mem_filter.mp (rest.subset hx)).2
    rw [(R.step_reflectSum (hs.sub ha) hp b).1]
    rcases ih ((Finset.filter_subset _ _).trans ht) with h | h
    · exact hs.closed a ha _ h
    · have he := hs.closed a ha _ h
      rw [R.rootRefl_neg, neg_neg] at he
      exact he.symm

private theorem reflClosed_reflectSum_neg {S K : Finset (Fin n → ℤ)} (hs : R.ReflClosed S)
    (c : Cascade R.C R.coroot S K) (hb : b ∈ S) : -reflectSum R.C R.coroot K b ∈ S := by
  induction c with
  | empty => simp at hb
  | @step S K a high rest ih =>
    have hp : ∀ x ∈ K, R.pair x a = 0 := fun x hx => (Finset.mem_filter.mp (rest.subset hx)).2
    by_cases hz : R.pair b a = 0
    · have hn : a ∉ K := fun h => by
        have := R.pair_self_two (hs.sub high.1)
        have := hp a h
        omega
      have he : reflectSum R.C R.coroot (insert a K) b = reflectSum R.C R.coroot K b := by
        unfold reflectSum
        rw [Finset.sum_insert hn]
        change b - (R.pair b a • a + _) = _
        rw [hz, zero_smul, zero_add]
      rw [he]
      exact (Finset.mem_filter.mp (ih (hs.perp a) (Finset.mem_filter.mpr ⟨hb, hz⟩))).1
    · apply (R.reflClosed_reflectSum hs (.step high rest) (Finset.Subset.refl _) hb).resolve_left
      intro hm
      have h1 := hs.highest_nonneg high hb
      have h2 := hs.highest_nonneg high hm
      rw [(R.step_reflectSum (hs.sub high.1) hp b).2] at h2
      omega

/-- The cascade reflection product `w₀` reverses all positive roots. -/
theorem w₀_neg_posRoots (ha : a ∈ R.posRoots) : -R.w₀ a ∈ R.posRoots :=
  R.reflClosed_reflectSum_neg R.posRoots_reflClosed R.cascade_valid ha

end CartanSystem
end
end CharTwo.DegreeTable
