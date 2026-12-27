import CharTwo.SymbolIndexComponent

/-!
# Highest roots of irreducible components

For a positive subsystem, maximality in the positive-root order is
equivalent to being the greatest root in one's irreducible component.
This holds at every stage of the perpendicular recursion.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {S T C : Finset F.P} {a b c : F.P}

theorem highest_restrict (h : Highest S a) (ht : T ⊆ S) (ha : a ∈ T) :
    Highest T a := by
  refine ⟨ha,fun b hb hba => h.2 b (ht hb) ?_⟩
  exact AddSubmonoid.closure_mono (Finset.coe_subset.mpr ht) hba


/-- A path in a reflection subsystem implies a common nonorthogonal root.
One reflection suffices to shorten each successive edge of a path. -/
theorem Linked.common (h : d.Linked S a b) (s : d.Subsystem S) :
    ∃ x ∈ S, Lattice.pair x (d.coroot a) ≠ 0 ∧ Lattice.pair x (d.coroot b) ≠ 0 := by
  induction h with
  | refl ha =>
    have e := (d.reflection a (s.sub ha)).1.trans_ne (by decide : (2 : ℤ) ≠ 0)
    exact ⟨a,ha,e,e⟩
  | @step b c prev hc edge ih =>
    obtain ⟨x,hx,hxa,hxb⟩ := ih
    by_cases hxc : Lattice.pair x (d.coroot c) = 0
    · by_cases hba : Lattice.pair b (d.coroot a) = 0
      · have hy : Lattice.pair (d.rootReflection b x) (d.coroot a) ≠ 0 := by
          rw [reflection_apply,sub_pair,smul_pair,hba,mul_zero,sub_zero]
          exact hxa
        have hz : Lattice.pair (d.rootReflection b x) (d.coroot c) ≠ 0 := by
          rw [reflection_apply,sub_pair,smul_pair,hxc,zero_sub]
          exact neg_ne_zero.mpr (mul_ne_zero hxb edge)
        rcases s.signed b prev.right x hx with h|h
        · exact ⟨_,h,hy,hz⟩
        · exact ⟨_,h,by rw [neg_pair]; exact neg_ne_zero.mpr hy,
            by rw [neg_pair]; exact neg_ne_zero.mpr hz⟩
      exact ⟨b,prev.right,hba,edge⟩
    exact ⟨x,hx,hxa,hxc⟩

variable [Infinite K]

theorem Grade.difference (g : d.Grade S a) (hb : b ∈ S) (hne : b ≠ a)
    (hp : Lattice.pair b (d.coroot a) ≠ 0) : a - b ∈ S := by
  have he : Lattice.pair b (d.coroot a) = 1 := by
    have := g.nonneg hb
    have := g.one hb hne
    omega
  have hr := g.sys.signed a g.high.1 b hb
  rw [reflection_apply,he,one_smul] at hr
  rcases hr with h|h
  · have hh := g.nonneg h
    rw [sub_pair,he,g.two] at hh
    omega
  rwa [neg_sub] at h

theorem Grade.orthogonal (g : d.Grade S a) (h : Highest S b) (hne : b ≠ a) :
    Lattice.pair b (d.coroot a) = 0 := by
  by_contra he
  exact hne (h.2 a g.high.1 (AddSubmonoid.subset_closure (g.difference h.1 hne he))).symm

theorem Grade.linked_unique (g : d.Grade S a) (h : Highest S b) (hab : d.Linked S a b) :
    b = a := by
  by_contra hne
  obtain ⟨x,hx,hxa,hxb⟩ := hab.common g.sys
  have gab : d.Grade S b := ⟨g.sys,h⟩
  have he := gab.orthogonal g.high (Ne.symm hne)
  have hx' : x ≠ a := fun e => hxb (e ▸ he)
  have hp := gab.nonneg (g.difference hx hx' hxa)
  have hq := gab.nonneg hx
  rw [sub_pair,he] at hp
  omega

theorem Subsystem.highest_component (s : d.Subsystem S) :
    Highest S a ↔ Highest (d.component S a) a := by
  refine ⟨fun h => highest_restrict h (d.component_subset _ _) (d.component_self h.1),fun h => ?_⟩
  have g : d.Grade (d.component S a) a := ⟨s.component a,h⟩
  have ha := d.component_subset _ _ h.1
  have hp (b : F.P) (hb : b ∈ S) (hn : b ∉ d.component S a) :
      Lattice.pair b (d.coroot a) = 0 :=
    (d.pair_zero_iff (s.sub ha) (s.sub hb)).mp (component_orthogonal h.1 hb hn)
  have hpos (b : F.P) (hb : b ∈ S) : 0 ≤ Lattice.pair b (d.coroot a) := by
    by_cases hn : b ∈ d.component S a
    · exact g.nonneg hn
    exact (hp b hb hn).ge
  refine ⟨ha,fun b hb hba => ?_⟩
  have hm := (closure_degree _ _ hpos hba).1
  rw [sub_pair,g.two] at hm
  by_contra hne
  by_cases h' : b ∈ d.component S a
  · have := g.one h' hne
    omega
  rw [hp b hb h'] at hm
  omega

omit [Infinite K] in
theorem PositiveHeights.strict (hp : d.PositiveHeights) (hs : S ⊆ d.roots)
    (h : a - b ∈ AddSubmonoid.closure (S : Set F.P)) (hne : a ≠ b) :
    d.height b < d.height a := by
  have aux (x : F.P) (hx : x ∈ AddSubmonoid.closure (S : Set F.P)) :
      x = 0 ∨ 0 < d.height x := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact Or.inr (hp x (hs hx))
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      rcases hx with rfl|hx
      · rwa [zero_add]
      rcases hy with rfl|hy
      · rw [add_zero]; exact Or.inr hx
      exact Or.inr (by rw [d.height_add]; exact add_pos hx hy)
  have he := (aux _ h).resolve_left (sub_ne_zero.mpr hne)
  unfold height at *
  rw [sub_pair] at he
  exact sub_pos.mp he

omit [Infinite K] in
theorem PositiveHeights.above (hp : d.PositiveHeights) (hs : S ⊆ d.roots) (hb : b ∈ S) :
    ∃ a, Highest S a ∧ a - b ∈ AddSubmonoid.closure (S : Set F.P) := by
  classical
  let R := AddSubmonoid.closure (S : Set F.P)
  let U := S.filter (fun a => a-b ∈ R)
  have hu : U.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,by rw [sub_self]; exact R.zero_mem⟩⟩
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image U d.height hu
  obtain ⟨ha,hab⟩ := Finset.mem_filter.mp ha
  refine ⟨a,⟨ha,fun x hx hxa => ?_⟩,hab⟩
  by_contra hne
  have hxb : x - b ∈ R := by
    simpa only [sub_add_sub_cancel] using R.add_mem hxa hab
  exact (not_lt.mpr (hm x (Finset.mem_filter.mpr ⟨hx,hxb⟩))) (hp.strict hs hxa hne)

/-- Greatest for the order generated by the positive roots of the component. -/
def ComponentHighest (d : F.Data) (S : Finset F.P) (a : F.P) : Prop :=
  a ∈ S ∧ ∀ b ∈ d.component S a,
    a - b ∈ AddSubmonoid.closure (d.component S a : Set F.P)

theorem Subsystem.highest_iff (s : d.Subsystem S) (hp : d.PositiveHeights) :
    Highest S a ↔ d.ComponentHighest S a := by
  constructor
  · intro h
    refine ⟨h.1, fun b hb => ?_⟩
    obtain ⟨z,hz,hzb⟩ := hp.above (s.component a).sub hb
    have he := s.component_eq hz.1
    have hzs : Highest S z := s.highest_component.mpr (by rwa [he])
    have g : d.Grade S a := ⟨s,h⟩
    exact g.linked_unique hzs (mem_component.mp hz.1) ▸ hzb
  · intro h
    refine s.highest_component.mpr ⟨d.component_self h.1,fun b hb hba => ?_⟩
    by_contra hne
    exact (hp.strict (s.component a).sub hba hne).asymm
      (hp.strict (s.component a).sub (h.2 b hb) (Ne.symm hne))

theorem Subsystem.unique_greatest (s : d.Subsystem S) (hp : d.PositiveHeights) (ha : a ∈ S) :
    ∃! b : F.P, b ∈ d.component S a ∧ d.ComponentHighest S b := by
  obtain ⟨b,hb,-⟩ := hp.above (s.component a).sub (d.component_self ha)
  have he := s.component_eq hb.1
  have hbs : Highest S b := s.highest_component.mpr (by rwa [he])
  have g : d.Grade S b := ⟨s,hbs⟩
  refine ⟨b,⟨hb.1,(s.highest_iff hp).mp hbs⟩,?_⟩
  intro c hc
  exact g.linked_unique ((s.highest_iff hp).mpr hc.2) (mem_component.mp (by rw [he]; exact hc.1))

end
end CharTwo.AffineGroup.Flag.Data
