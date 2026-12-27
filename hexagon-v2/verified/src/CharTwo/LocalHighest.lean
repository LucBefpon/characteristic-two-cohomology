import CharTwo.SymbolCascadeMixed

/-!
# The five grades at each highest-root step

The finite invariant positive form gives the sharp pairing bound on
the remaining positive roots. Passing to the perpendicular subsystem
preserves the actual Lie-weight support bound. No reduced-root-system
axiom is needed for these facts.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {S : Finset F.P} {a b : F.P}

def perp (d : F.Data) (S : Finset F.P) (a : F.P) :=
  S.filter (fun b => Lattice.pair b (d.coroot a) = 0)

def spanRoots (S : Finset F.P) : Submodule ℤ F.P := Submodule.span ℤ (S : Set F.P)

theorem root_in {b : F.P} (h : b ∈ S) : b ∈ spanRoots S := Submodule.subset_span h

structure Subsystem (d : F.Data) (S : Finset F.P) : Prop where
  sub : S ⊆ d.roots
  signed : d.SignedOn S
  support : ∀ {c : F.P}, c ∈ spanRoots S → c ≠ 0 → ∀ {v : G.lie}, v ≠ 0 →
    F.T.Weight c v → c ∈ S ∨ -c ∈ S

theorem RootSupport.subsystem (h : d.RootSupport) : d.Subsystem d.roots :=
  ⟨Finset.Subset.refl _,h.signed,by intro _ _ hn _ hv hw; exact h _ hn _ hv hw⟩

theorem Subsystem.perp (s : d.Subsystem S) (a : F.P) : d.Subsystem (d.perp S a) := by
  refine ⟨(Finset.filter_subset _ _).trans s.sub,s.signed.perp a,?_⟩
  intro c hc hn v hv hw
  have hs : c ∈ spanRoots S ∧ Lattice.pair c (d.coroot a) = 0 := by
    clear hn hw
    induction hc using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
      exact ⟨root_in hb,hb'⟩
    | zero => exact ⟨(spanRoots S).zero_mem,zero_pair _⟩
    | add x y _ _ hx hy => exact ⟨(spanRoots S).add_mem hx.1 hy.1,by rw [add_pair,hx.2,hy.2,zero_add]⟩
    | smul k x _ hx => exact ⟨(spanRoots S).smul_mem k hx.1,by rw [smul_pair,hx.2,mul_zero]⟩
  exact (s.support hs.1 hn hv hw).imp (fun h => Finset.mem_filter.mpr ⟨h,hs.2⟩)
    (fun h => Finset.mem_filter.mpr ⟨h,by rw [neg_pair,hs.2,neg_zero]⟩)

structure Grade (d : F.Data) (S : Finset F.P) (a : F.P) : Prop where
  sys : d.Subsystem S
  high : Highest S a

namespace Grade
variable (g : d.Grade S a)
include g

theorem root : a ∈ d.roots := g.sys.sub g.high.1

theorem two : Lattice.pair a (d.coroot a) = 2 := (d.reflection a g.root).1

theorem nonneg {b : F.P} (hb : b ∈ S) : 0 ≤ Lattice.pair b (d.coroot a) :=
  g.sys.signed.highest_nonneg g.sys.sub g.high b hb

variable [Infinite K]

theorem one {b : F.P} (hb : b ∈ S) (hne : b ≠ a) : Lattice.pair b (d.coroot a) ≤ 1 := by
  by_contra! hk
  have hbr := g.sys.sub hb
  have hl : Lattice.pair a (d.coroot b) = 1 := by
    have hp := (d.pair_positive_iff hbr g.root).mp (by omega)
    by_contra hn
    have h₁ := d.metric_pair g.root b
    have h₂ := d.metric_pair hbr a
    have ha := d.metric_nonneg a
    have hb' := d.metric_nonneg b
    have hka := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair b (d.coroot a) by omega) ha
    have hkb := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair a (d.coroot b) by omega) hb'
    have hd := d.metric_pos (sub_ne_zero.mpr hne)
    rw [metric_sub,d.metric_symm b (b-a),metric_sub,d.metric_symm a (b-a),metric_sub] at hd
    omega
  have he : a-b ∈ S := by
    have hr := g.sys.signed b hb a g.high.1
    rw [reflection_apply,hl,one_smul] at hr
    rcases hr with h | h
    · exact h
    · rw [neg_sub] at h
      exact (hne (g.high.2 _ hb (AddSubmonoid.subset_closure h))).elim
  have h₀ := g.nonneg he
  rw [sub_pair,g.two] at h₀
  have h₂ : Lattice.pair b (d.coroot a) = 2 := by omega
  have hr := g.sys.signed a g.high.1 b hb
  rw [reflection_apply,h₂] at hr
  rcases hr with h | h
  · have h₁ := g.nonneg h
    rw [sub_pair,smul_pair,h₂,g.two] at h₁
    omega
  · rw [neg_sub,show (2:ℤ) = 1+1 from rfl,add_smul,one_smul] at h
    have hh := g.high.2 _ h (by
      rw [sub_right_comm,add_sub_cancel_right]
      exact AddSubmonoid.subset_closure he)
    exact hne (sub_eq_iff_eq_add.mp hh |>.symm |> add_left_cancel)

theorem le_two {b : F.P} (hb : b ∈ S) : Lattice.pair b (d.coroot a) ≤ 2 := by
  by_cases hn : b = a
  · exact hn ▸ g.two.le
  exact (g.one hb hn).trans (by decide)

theorem bounds {c : F.P} (hc : c ∈ spanRoots S) {v : G.lie} (hv : v ≠ 0)
    (hw : F.T.Weight c v) : -2 ≤ Lattice.pair c (d.coroot a) ∧ Lattice.pair c (d.coroot a) ≤ 2 := by
  by_cases hz : c = 0
  · rw [hz,zero_pair]
    exact ⟨by decide,by decide⟩
  rcases g.sys.support hc hz hv hw with h | h
  · exact ⟨(show (-2:ℤ) ≤ 0 by decide).trans (g.nonneg h),g.le_two h⟩
  · have h₀ := g.nonneg h
    have h₂ := g.le_two h
    rw [neg_pair] at h₀ h₂
    omega

theorem mixed {b : F.P} (hb : b ∈ d.perp S a) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    {v : G.lie} (hw : F.T.Weight (m • a + n • b) v) : v = 0 := by
  obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hb
  have hne : m • a + n • b ≠ 0 := by
    intro he
    have hh := congrArg (fun x => Lattice.pair x (d.coroot a)) he
    rw [add_pair,smul_pair,smul_pair,g.two,hp,zero_pair] at hh
    omega
  have hs : m • a + n • b ∈ spanRoots S := (spanRoots S).add_mem
    ((spanRoots S).smul_mem m (root_in g.high.1)) ((spanRoots S).smul_mem n (root_in hb))
  by_contra hv
  rcases g.sys.support hs hne hv hw with h | h
  · exact g.sys.signed.no_mix_highest g.sys.sub g.high hb hp hm hn h
  · rw [neg_add,← neg_smul,← neg_smul] at h
    exact g.sys.signed.no_mix_highest g.sys.sub g.high hb hp
      (neg_ne_zero.mpr hm) (neg_ne_zero.mpr hn) h

end Grade
end
end CharTwo.AffineGroup.Flag.Data
