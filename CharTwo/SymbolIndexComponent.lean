import CharTwo.LocalHighest

/-!
# Irreducible components in a perpendicular root subsystem

The nonorthogonality graph is defined using integral pairings, or
equivalently the invariant positive form. Its components are exactly
the maximal nonempty sets admitting no orthogonal decomposition.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {S T C : Finset F.P} {a b c : F.P}

/-- A chain of nonorthogonal roots, all in the indicated positive subsystem. -/
inductive Linked (d : F.Data) (S : Finset F.P) (a : F.P) : F.P → Prop
  | refl (ha : a ∈ S) : Linked d S a a
  | step {b c : F.P} (prev : Linked d S a b) (hc : c ∈ S)
      (edge : Lattice.pair b (d.coroot c) ≠ 0) : Linked d S a c

theorem Linked.left (h : d.Linked S a b) : a ∈ S := by
  induction h with
  | refl ha => exact ha
  | step _ _ _ ih => exact ih

theorem Linked.right (h : d.Linked S a b) : b ∈ S := by
  cases h with
  | refl ha => exact ha
  | step _ hc _ => exact hc

theorem Linked.trans (h : d.Linked S a b) (h' : d.Linked S b c) : d.Linked S a c := by
  induction h' with
  | refl => exact h
  | step _ hc e ih => exact ih.step hc e

open Classical
def component (d : F.Data) (S : Finset F.P) (a : F.P) : Finset F.P :=
  S.filter (fun b => d.Linked S a b)

theorem mem_component : b ∈ d.component S a ↔ d.Linked S a b :=
  Finset.mem_filter.trans ⟨And.right,fun h => ⟨h.right,h⟩⟩

theorem component_subset (d : F.Data) (S : Finset F.P) (a : F.P) :
    d.component S a ⊆ S := Finset.filter_subset _ _

theorem component_self (d : F.Data) (ha : a ∈ S) : a ∈ d.component S a :=
  mem_component.mpr (.refl ha)

/-- Nonempty with no partition into two nonempty mutually orthogonal subsets. -/
def IndecomposableRoots (d : F.Data) (T : Finset F.P) : Prop :=
  T.Nonempty ∧ ∀ R ⊆ T, R.Nonempty →
    (∀ a ∈ R, ∀ b ∈ T, b ∉ R → Lattice.pair a (d.coroot b) = 0) → R = T

theorem component_maximal (h : d.IndecomposableRoots T) (ht : T ⊆ S) (ha : a ∈ T) :
    T ⊆ d.component S a := by
  have he : T ∩ d.component S a = T := by
    apply h.2 _ Finset.inter_subset_left ⟨a,Finset.mem_inter.mpr ⟨ha,d.component_self (ht ha)⟩⟩
    intro x hx y hy hn
    by_contra hne
    have hx' := mem_component.mp (Finset.mem_inter.mp hx).2
    exact hn (Finset.mem_inter.mpr ⟨hy,mem_component.mpr (hx'.step (ht hy) hne)⟩)
  exact he ▸ (Finset.inter_subset_right (s₁ := T) (s₂ := d.component S a))

theorem component_orthogonal {x y : F.P} (hx : x ∈ d.component S a)
    (hy : y ∈ S) (hn : y ∉ d.component S a) : Lattice.pair x (d.coroot y) = 0 := by
  by_contra he
  exact hn (mem_component.mpr ((mem_component.mp hx).step hy he))

theorem Subsystem.mem_of_span_component (s : d.Subsystem S) (hb : b ∈ S)
    (h : b ∈ spanRoots (d.component S a)) : b ∈ d.component S a := by
  by_contra hn
  have aux (x : F.P) (hx : x ∈ spanRoots (d.component S a)) :
      Lattice.pair x (d.coroot b) = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact component_orthogonal hx hb hn
    | zero => exact zero_pair _
    | add x y _ _ hx hy => rw [add_pair,hx,hy,zero_add]
    | smul k x _ hx => rw [smul_pair,hx,mul_zero]
  have hz := aux b h
  rw [(d.reflection b (s.sub hb)).1] at hz
  contradiction

theorem Subsystem.component (s : d.Subsystem S) (a : F.P) :
    d.Subsystem (d.component S a) := by
  refine ⟨(d.component_subset _ _).trans s.sub,?_,?_⟩
  · intro x hx y hy
    have hxy : d.rootReflection x y ∈ spanRoots (d.component S a) := by
      rw [reflection_apply]
      exact Submodule.sub_mem _ (root_in hy) (Submodule.smul_mem _ _ (root_in hx))
    rcases s.signed x (d.component_subset _ _ hx) y (d.component_subset _ _ hy) with h|h
    · exact Or.inl (s.mem_of_span_component h hxy)
    · exact Or.inr (s.mem_of_span_component h (Submodule.neg_mem _ hxy))
  intro c hc hn v hv hw
  have hm : spanRoots (d.component S a) ≤ spanRoots S :=
    Submodule.span_mono (Finset.coe_subset.mpr (d.component_subset _ _))
  rcases s.support (hm hc) hn hv hw with h|h
  · exact Or.inl (s.mem_of_span_component h hc)
  · exact Or.inr (s.mem_of_span_component h (Submodule.neg_mem _ hc))

variable [Infinite K]

theorem orthogonal_metric (hb : b ∈ d.roots) (x : F.P) :
    Lattice.pair x (d.coroot b) = 0 ↔ d.metric x b = 0 := by
  rw [← mul_eq_zero_iff_right (d.metric_pos ((d.positive b).mp hb).1).ne',d.metric_pair hb]
  omega

theorem Linked.symm (h : d.Linked S a b) (s : d.Subsystem S) : d.Linked S b a := by
  induction h with
  | refl ha => exact .refl ha
  | step prev hc edge ih =>
    exact ((Linked.refl hc).step prev.right
      (mt (d.pair_zero_iff (s.sub hc) (s.sub prev.right)).mp edge)).trans ih

theorem Subsystem.component_eq (s : d.Subsystem S) (hb : b ∈ d.component S a) :
    d.component S b = d.component S a := by
  have h := mem_component.mp hb
  exact Finset.ext fun _ => mem_component.trans <|
    Iff.trans ⟨fun e => h.trans e,fun e => (h.symm s).trans e⟩ mem_component.symm

theorem Subsystem.indecomposable (s : d.Subsystem S) (ha : a ∈ S) :
    d.IndecomposableRoots (d.component S a) := by
  refine ⟨⟨a,d.component_self ha⟩,fun R hr hne hcut => Finset.Subset.antisymm hr ?_⟩
  obtain ⟨b,hb⟩ := hne
  have hab := mem_component.mp (hr hb)
  intro c hc
  have hbc := (hab.symm s).trans (mem_component.mp hc)
  clear hc
  induction hbc with
  | refl => exact hb
  | step prev hc edge ih =>
    by_contra hn
    exact edge (hcut _ ih _ (mem_component.mpr (hab.trans (prev.step hc edge))) hn)

end
end CharTwo.AffineGroup.Flag.Data
