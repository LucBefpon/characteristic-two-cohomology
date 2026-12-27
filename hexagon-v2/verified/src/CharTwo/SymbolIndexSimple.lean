import CharTwo.SymbolIndexCascade
import CharTwo.LocalRootVector

/-!
# Comparison with the simple-root conventions

Use indecomposable positive roots as simple roots in each subsystem.
Their nonnegative integral combinations give the same order, and the
simple coroot inequalities suffice for dominance even on a lattice
with central directions.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {S T C : Finset F.P} {a b c : F.P}

open Classical in
def simpleRoots (S : Finset F.P) : Finset F.P :=
  S.filter (fun a => ∀ b ∈ S, ∀ c ∈ S, b + c ≠ a)

theorem mem_simpleRoots :
    a ∈ simpleRoots S ↔ a ∈ S ∧ ∀ b ∈ S, ∀ c ∈ S, b + c ≠ a := by
  classical
  exact Finset.mem_filter

theorem PositiveHeights.simple_closure (hp : d.PositiveHeights) (hs : S ⊆ d.roots) :
    AddSubmonoid.closure (S : Set F.P) = AddSubmonoid.closure (simpleRoots S : Set F.P) := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr ?_)
    (AddSubmonoid.closure_mono (fun _ h => (mem_simpleRoots.mp h).1))
  have aux (n : ℕ) (x : F.P) (hx : x ∈ S) (hn : d.height x ≤ n) :
      x ∈ AddSubmonoid.closure (simpleRoots S : Set F.P) := by
    induction n generalizing x with
    | zero => have := hp _ (hs hx); omega
    | succ n ih =>
      by_cases h : ∀ b ∈ S, ∀ c ∈ S, b + c ≠ x
      · exact AddSubmonoid.subset_closure (mem_simpleRoots.mpr ⟨hx,h⟩)
      push Not at h
      obtain ⟨b,hb,c,hc,rfl⟩ := h
      have := hp _ (hs hb)
      have := hp _ (hs hc)
      rw [d.height_add] at hn
      exact AddSubmonoid.add_mem _ (ih _ hb (by omega)) (ih _ hc (by omega))
  exact fun x hx => aux (d.height x).toNat x hx (by omega)

theorem Subsystem.highest_simple (s : d.Subsystem S) (hp : d.PositiveHeights) [Infinite K] :
    Highest S a ↔ a ∈ S ∧ ∀ b ∈ d.component S a, a-b ∈
      AddSubmonoid.closure (simpleRoots (d.component S a) : Set F.P) := by
  rw [s.highest_iff hp,ComponentHighest,← hp.simple_closure (s.component a).sub]

variable [Infinite K]

theorem index_metric_add (d : F.Data) (x y z : F.P) :
    d.metric (x+y) z = d.metric x z + d.metric y z := by
  simp only [metric,map_add,add_pair,Finset.sum_add_distrib]

theorem metric_nonneg_iff (ha : a ∈ d.roots) (x : F.P) :
    0 ≤ d.metric a x ↔ 0 ≤ Lattice.pair x (d.coroot a) := by
  have ht := d.metric_pos ((d.positive a).mp ha).1
  conv_rhs => rw [← mul_nonneg_iff_of_pos_right ht,d.metric_pair ha]
  rw [d.metric_symm]
  omega

theorem PositiveHeights.dominant_simple (hp : d.PositiveHeights) (x : F.P) :
    d.Dominant x ↔ ∀ a ∈ simpleRoots d.roots, 0 ≤ Lattice.pair x (d.coroot a) := by
  refine ⟨fun h _ ha => h _ (mem_simpleRoots.mp ha).1,fun h a ha => ?_⟩
  apply (metric_nonneg_iff ha x).mp
  have hc : a ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
    rw [← hp.simple_closure (Finset.Subset.refl _)]
    exact AddSubmonoid.subset_closure ha
  clear ha
  induction hc using AddSubmonoid.closure_induction with
  | mem b hb => exact (metric_nonneg_iff (mem_simpleRoots.mp hb).1 x).mpr (h _ hb)
  | zero => simp [metric]
  | add y z _ _ hy hz => rw [d.index_metric_add]; exact add_nonneg hy hz

theorem Subsystem.positive_difference (s : d.Subsystem S) (ha : a ∈ S) (hb : b ∈ S)
    (hne : a ≠ b) (hp : 0 < Lattice.pair b (d.coroot a)) :
    b - a ∈ S ∨ a - b ∈ S := by
  have hq := (d.pair_positive_iff (s.sub hb) (s.sub ha)).mp hp
  by_cases e : Lattice.pair b (d.coroot a) = 1
  · have h := s.signed a ha b hb
    rwa [reflection_apply,e,one_smul,neg_sub] at h
  by_cases f : Lattice.pair a (d.coroot b) = 1
  · have h := s.signed b hb a ha
    rw [reflection_apply,f,one_smul,neg_sub] at h
    exact h.symm
  have h₁ := d.metric_pair (s.sub ha) b
  have h₂ := d.metric_pair (s.sub hb) a
  have hka := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair b (d.coroot a) by omega)
    (d.metric_nonneg a)
  have hkb := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair a (d.coroot b) by omega)
    (d.metric_nonneg b)
  have hd := d.metric_pos (sub_ne_zero.mpr hne)
  rw [metric_sub,d.metric_symm a (a-b),metric_sub,d.metric_symm b (a-b),metric_sub] at hd
  omega

theorem Subsystem.simple_difference (s : d.Subsystem S) (ha : a ∈ simpleRoots S) (hb : b ∈ S)
    (hne : a ≠ b) (hp : 0 < Lattice.pair b (d.coroot a)) : b - a ∈ S := by
  obtain ⟨ha,hh⟩ := mem_simpleRoots.mp ha
  exact (s.positive_difference ha hb hne hp).resolve_right fun h =>
    hh _ h _ hb (sub_add_cancel _ _)

theorem Subsystem.simple_obtuse (s : d.Subsystem S) (ha : a ∈ simpleRoots S)
    (hb : b ∈ simpleRoots S) (hne : a ≠ b) : Lattice.pair b (d.coroot a) ≤ 0 := by
  by_contra! hp
  have hh := s.simple_difference ha (mem_simpleRoots.mp hb).1 hne hp
  exact (mem_simpleRoots.mp hb).2 _ hh _ (mem_simpleRoots.mp ha).1 (sub_add_cancel _ _)

theorem RootSupport.simple_reflects (h : d.RootSupport) (hd : d.NoDouble)
    (ha : a ∈ simpleRoots d.roots) (hb : b ∈ d.roots) (hne : a ≠ b) :
    d.rootReflection a b ∈ d.roots := by
  have h₁ := (mem_simpleRoots.mp ha).1
  have hp := h.positive a h₁
  have aux (n : ℕ) (b : F.P) (hb : b ∈ d.roots) (hne : a ≠ b) (hn : d.height b ≤ n) :
      d.rootReflection a b ∈ d.roots := by
    induction n generalizing b with
    | zero => have := h.positive b hb; omega
    | succ n ih =>
      by_contra hh
      have hm := (h.signed a h₁ b hb).resolve_left hh
      have hdif := h.subsystem.simple_difference ha hb hne (h.signed.reflected_positive h₁ hb hm)
      have e : a ≠ b-a := by
        intro he
        exact hd a h₁ (by rw [← sub_eq_iff_eq_add.mp he.symm]; exact hb)
      have hi : d.height (b-a) ≤ n := by
        rw [height,sub_pair]
        unfold height at *
        omega
      have hx := ih _ hdif e hi
      rw [map_sub,d.reflection_neg a h₁,sub_neg_eq_add] at hx
      exact (mem_simpleRoots.mp ha).2 _ hm _ hx (neg_add_cancel_left _ _)
  exact aux (d.height b).toNat b hb hne (by omega)

theorem RootSupport.height_simple (h : d.RootSupport) (hd : d.NoDouble)
    (ha : a ∈ simpleRoots d.roots) : d.height a = 2 := by
  have h₁ := (mem_simpleRoots.mp ha).1
  let f (b : F.P) := Lattice.pair a (d.coroot b)
  have he : ∑ b ∈ d.roots, (f b + f (d.orient a b)) = 4 := by
    rw [Finset.sum_eq_single_of_mem a h₁]
    · rw [orient,d.reflection_neg a h₁,ite_eq_right (h.signed.asymmetric h₁),neg_neg]
      unfold f
      rw [(d.reflection a h₁).1]
      decide
    intro b hb hne
    have hp := h.simple_reflects hd ha hb (Ne.symm hne)
    have hf := (d.reflectionSymmetry a h₁).pair hb hp rfl a
    change Lattice.pair (d.rootReflection a a) _ = _ at hf
    rw [d.reflection_neg a h₁,neg_pair] at hf
    unfold f
    rw [orient,ite_eq_left hp]
    omega
  rw [Finset.sum_add_distrib,h.signed.orient_sum h₁ f] at he
  rw [d.height_sum]
  unfold f at he
  omega

end
end CharTwo.AffineGroup.Flag.Data
