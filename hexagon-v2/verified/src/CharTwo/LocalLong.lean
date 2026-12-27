import CharTwo.LocalHighestResidue

/-!
# The long-root residual bound

Every highest root has rank and residual cohomology as in the long-root
lemma. Only the lower-rank induction input on the indicated Levi subspace
is needed for the bound. For a dominant root the absence of any other
pairing at least two already suffices for it to be highest.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A W I J : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}

def lowerD (d : F.Data) (a : F.P) := (d.perp d.roots a).card + (d.r - 1)

namespace Grade

theorem of_pairings (s : d.RootSupport) (ha : a ∈ d.roots) (hd : d.Dominant a)
    (hl : ∀ b ∈ d.roots, b ≠ a → Lattice.pair b (d.coroot a) ≤ 1) : d.Grade d.roots a := by
  refine ⟨s.subsystem,ha,?_⟩
  intro b hb hu
  have ht : ∀ x ∈ AddSubmonoid.closure (d.roots : Set F.P),
      0 ≤ Lattice.pair x (d.coroot a) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem c hc =>
      by_cases he : Lattice.pair a (d.coroot c) = 0
      · rw [(d.pair_zero_iff hc ha).mpr he]
      exact ((d.pair_positive_iff hc ha).mpr (lt_of_le_of_ne (hd _ hc) (Ne.symm he))).le
    | zero => rw [zero_pair]
    | add x y _ _ hx hy => rw [add_pair];exact add_nonneg hx hy
  by_contra hn
  have he := ht _ hu
  rw [sub_pair,(d.reflection _ ha).1] at he
  have hh := hl _ hb hn
  omega

theorem of_longest (s : d.RootSupport) (ha : a ∈ d.roots) (hd : d.Dominant a)
    (hl : ∀ b ∈ d.roots, d.metric b b ≤ d.metric a a) : d.Grade d.roots a := by
  apply of_pairings s ha hd
  intro b hb hn
  by_contra! he
  have hp := d.metric_pair ha b
  have hh := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair b (d.coroot a) by omega)
    (d.metric_nonneg a)
  have hn' := d.metric_pos (sub_ne_zero.mpr hn)
  rw [metric_sub,d.metric_symm b (b-a),metric_sub,d.metric_symm a (b-a),metric_sub,
    d.metric_symm a b] at hn'
  have h₀ := hl b hb
  omega

variable (g : d.Grade d.roots a)
include g

theorem count : d.roots.card = (d.firstRoots a).card + (d.perp d.roots a).card + 1 := by
  have he : d.roots = insert a (d.firstRoots a ∪ d.perp d.roots a) := by
    ext b
    rw [Finset.mem_insert,Finset.mem_union]
    exact ⟨g.partition,fun h => h.elim (fun h' => h'.symm ▸ g.root)
      fun h' => h'.elim (fun h₁ => (Finset.mem_filter.mp h₁).1)
        (fun h₂ => (Finset.mem_filter.mp h₂).1)⟩
  have hn : a ∉ d.firstRoots a ∪ d.perp d.roots a := by
    simp only [firstRoots,perp,Finset.mem_union,Finset.mem_filter,g.two]
    omega
  have hdis : Disjoint (d.firstRoots a) (d.perp d.roots a) := by
    rw [Finset.disjoint_left]
    intro b h₁ h₂
    exact one_ne_zero ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  nth_rw 1 [he]
  rw [Finset.card_insert_of_notMem hn,Finset.card_union_of_disjoint hdis]

theorem dimension (hr : d.cascade.card = d.r) :
    d.D = (d.firstRoots a).card + 2 + d.lowerD a := by
  obtain ⟨b,hb,_⟩ := highest_in_cascade d.recursion ⟨a,g.root⟩
  have h₀ := Finset.card_pos.mpr (show d.cascade.Nonempty from ⟨b,hb⟩)
  rw [D,N,g.count,lowerD]
  omega

end Grade

namespace CorootBasis
variable [CharP K 2] [Algebra.FiniteType K A] {p : d.RootGroups} [Fintype I] [Fintype J]
    [AddCommGroup W] [Module K W] {P : Law K W J}
    (B : d.CorootBasis I) (g : d.Grade d.roots a)
    (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (s : G.Smooth)
    (f : G.SubspaceModel P (B.levi p a))

include g h ht f

theorem long_bound (hr : d.cascade.card = d.r) (ih : P.Domain (d.lowerD a)) :
    ResidualBound s (p.vectors a) (p.vectors_square g.root) d.D := by
  by_cases he : B.Even a
  · obtain ⟨e,he'⟩ := B.even_extension g h ht s f he
    apply ResidualBound.of_domain (ih.zero_sum he')
    change Module.finrank K (p.operatorAt g.root).image + _ ≤ _
    rw [B.rank_even g h ht he,Module.finrank_self,g.dimension hr]
    omega
  obtain ⟨e⟩ := B.odd_cohom g h ht s f he
  apply ResidualBound.of_domain (ih.of_equiv e)
  change Module.finrank K (p.operatorAt g.root).image + _ ≤ _
  rw [B.rank_odd g h ht he,g.dimension hr]

end CorootBasis
end
end CharTwo.AffineGroup.Flag.Data
