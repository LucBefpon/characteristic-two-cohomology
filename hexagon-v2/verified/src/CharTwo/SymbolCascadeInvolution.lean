import CharTwo.SymbolCascadeSigns

/-!
# Involution and reversal of heights before identifying the longest element

The ordered cascade acts by pairwise orthogonal integral reflections.
Its character action is involutive and carries the defining height to
its negative, including for characters with a central component.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  {S C : Finset F.P} {a b : F.P}

theorem perpendicular (c : Cascade d.coroot S C) (hs : S ⊆ d.roots)
    (ha : a ∈ C) (hb : b ∈ C) (hn : a ≠ b) : Lattice.pair a (d.coroot b) = 0 := by
  induction c with
  | empty => simp at ha
  | @step S C u high rest ih =>
    have hp (x : F.P) (hx : x ∈ C) := (Finset.mem_filter.mp (rest.subset hx)).2
    have hsub := (Finset.filter_subset (fun b : F.P => Lattice.pair b (d.coroot u) = 0) S).trans hs
    rcases Finset.mem_insert.mp ha with rfl|haC
    · have hb' := (Finset.mem_insert.mp hb).resolve_left hn.symm
      exact (d.pair_zero_iff (hs high.1) (hsub (rest.subset hb'))).mpr (hp _ hb')
    rcases Finset.mem_insert.mp hb with rfl|hbC
    · exact hp _ haC
    · exact ih hsub haC hbC

theorem cascade_pair (ha : a ∈ d.cascade) (x : F.P) :
    Lattice.pair (d.cascadeAction x) (d.coroot a) = -Lattice.pair x (d.coroot a) := by
  rw [d.cascadeAction_apply,sub_pair,sum_pair,Finset.sum_eq_single a]
  · rw [smul_pair,(d.reflection a (d.recursion.subset ha)).1]
    omega
  · intro b hb hn
    rw [smul_pair,d.perpendicular d.recursion (Finset.Subset.refl _) hb ha hn,mul_zero]
  · exact fun h => (h ha).elim

theorem cascade_involution (x : F.P) : d.cascadeAction (d.cascadeAction x) = x := by
  have he : ∑ b ∈ d.cascade, Lattice.pair (d.cascadeAction x) (d.coroot b) • b =
      -(∑ b ∈ d.cascade, Lattice.pair x (d.coroot b) • b) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [d.cascade_pair hb,neg_smul]
  rw [d.cascadeAction_apply (d.cascadeAction x),he,d.cascadeAction_apply,sub_neg_eq_add,sub_add_cancel]

omit [Infinite K] in
theorem cascade_normalizes : d.cascadeAction ∈ F.normalizerMaps := by
  unfold cascadeAction actionList
  apply Submonoid.list_prod_mem
  intro f hf
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
  exact d.reflection_normalizes _ (d.recursion.subset a.property)

def cascadeSymmetry : d.Symmetry where
  s := d.cascadeAction
  square := d.cascade_involution
  conjugates _ hb := F.normalizerMaps.mul_mem
    (F.normalizerMaps.mul_mem d.cascade_normalizes (d.reflection_normalizes _ hb))
    d.cascade_normalizes

variable {d} (h : d.Signed)
include h

theorem Signed.cascade_coroot (x : F.P) (ha : a ∈ d.roots) :
    Lattice.pair (-d.cascadeAction x) (d.coroot (-d.cascadeAction a)) = Lattice.pair x (d.coroot a) :=
  d.cascadeSymmetry.neg.pair ha (h.cascade_negative ha) rfl x

theorem Signed.height (x : F.P) : d.height (d.cascadeAction x) = -d.height x := by
  have he : d.height x = d.height (-d.cascadeAction x) := by
    rw [d.height_sum,d.height_sum]
    apply Finset.sum_bij (fun a _ => -d.cascadeAction a)
    · exact fun _ ha => h.cascade_negative ha
    · intro a _ b _ he
      exact Function.Involutive.injective d.cascade_involution (neg_injective he)
    · exact fun b hb => ⟨_,h.cascade_negative hb,by rw [map_neg,d.cascade_involution,neg_neg]⟩
    · exact fun a ha => (h.cascade_coroot x ha).symm
  have hn : d.height (-d.cascadeAction x) = -d.height (d.cascadeAction x) := neg_pair _ _
  exact neg_eq_iff_eq_neg.mp (hn.symm.trans he.symm)

end
end CharTwo.AffineGroup.Flag.Data
