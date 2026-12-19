import CharTwo.CascadeGauss

/-!
# The ordered product of reflections

An ordering extracted from the recursion has exactly the triangular
vanishing needed to expand 1 minus the product. Orthogonality in the
other direction follows later from its action as the longest element.
-/
namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

theorem Lattice.Cascade.order {r : ℕ} {y : Lattice r → Lattice r} {S C : Finset (Lattice r)}
    (c : Cascade y S C) {D : Finset (Lattice r)} (h : C ⊆ D) :
    ∃ l : List D, (∀ a : D, a ∈ l ↔ a.val ∈ C) ∧
      l.Pairwise (fun a b => Lattice.pair b.val (y a.val) = 0) := by
  induction c with
  | empty => exact ⟨[],by simp⟩
  | @step S C a high rest ih =>
    obtain ⟨l,hl,hp⟩ := ih ((Finset.subset_insert _ _).trans h)
    let j : D := ⟨a,h (Finset.mem_insert_self _ _)⟩
    refine ⟨j :: l,fun b => ?_,List.pairwise_cons.mpr ⟨?_,hp⟩⟩
    · rw [List.mem_cons,hl,Finset.mem_insert,Subtype.ext_iff]
    · exact fun b hb => (Finset.mem_filter.mp (rest.subset ((hl b).mp hb))).2

namespace AffineGroup.Flag.Data
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)

abbrev Ordered (l : List d.cascade) : Prop :=
  l.Pairwise (fun a b => Lattice.pair b.val (d.coroot a.val) = 0)

def order : List d.cascade := (d.recursion.order (Finset.Subset.refl _)).choose

theorem order_mem (a : d.cascade) : a ∈ d.order :=
  ((d.recursion.order (Finset.Subset.refl _)).choose_spec.1 a).mpr a.property

theorem order_finset : d.order.toFinset = d.cascade.attach := by
  ext a
  simp [d.order_mem]

theorem ordered : d.Ordered d.order := (d.recursion.order (Finset.Subset.refl _)).choose_spec.2

theorem ordered_nodup {l : List d.cascade} (h : d.Ordered l) : l.Nodup := by
  apply List.Pairwise.imp _ h
  intro a b hab he
  subst b
  rw [(d.reflection a.val (d.recursion.subset a.property)).1] at hab
  contradiction

/-- The character endomorphism attached to a list, first reflection on the left. -/
def actionList (l : List d.cascade) : Module.End ℤ F.P :=
  (l.map fun i => d.rootReflection i.val).prod

theorem actionList_apply {l : List d.cascade} (ho : d.Ordered l) (a : F.P) :
    d.actionList l a = a - ∑ i ∈ l.toFinset, Lattice.pair a (d.coroot i.val) • i.val := by
  induction l with
  | nil => simp [actionList]
  | cons i l ih =>
    have hi := (List.pairwise_cons.mp ho).1
    have hn := (List.nodup_cons.mp (d.ordered_nodup ho)).1
    change d.rootReflection i.val (d.actionList l a) = _
    have hz : ∑ j ∈ l.toFinset,
        Lattice.pair (Lattice.pair a (d.coroot j.val) • j.val) (d.coroot i.val) = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [smul_pair,hi j (List.mem_toFinset.mp hj),mul_zero])
    rw [d.reflection_apply,ih (List.pairwise_cons.mp ho).2,sub_pair,sum_pair,hz,
      sub_zero,List.toFinset_cons,Finset.sum_insert (fun h => hn (List.mem_toFinset.mp h)),
      add_comm,sub_add_eq_sub_sub]

def cascadeAction : Module.End ℤ F.P := d.actionList d.order

theorem cascadeAction_apply (a : F.P) :
    d.cascadeAction a = a - ∑ b ∈ d.cascade, Lattice.pair a (d.coroot b) • b := by
  rw [cascadeAction,d.actionList_apply d.ordered a,d.order_finset,
    Finset.sum_attach d.cascade (fun b => Lattice.pair a (d.coroot b) • b)]

theorem expansion_iff : d.Expansion ↔ d.cascadeAction = d.w₀.toLinearMap := by
  constructor
  · intro h
    apply LinearMap.ext
    intro a
    rw [d.cascadeAction_apply,← h a,sub_sub_cancel]
    rfl
  · intro h a
    rw [← sub_sub_cancel a (∑ b ∈ d.cascade, Lattice.pair a (d.coroot b) • b),
      ← d.cascadeAction_apply,h]
    rfl

namespace RootGroups
variable {d} (p : d.RootGroups)

abbrev member (i : d.cascade) := p.root i.val (d.recursion.subset i.property)

def nList (l : List d.cascade) : G.Point K := (l.map fun i => (p.member i).n).prod

abbrev n := p.nList d.order

theorem implements_list (l : List d.cascade) : F.Implements (p.nList l) (d.actionList l) := by
  induction l with
  | nil => exact Implements.one
  | cons i l ih => exact (p.member i).implements.mul ih

theorem implements : F.Implements p.n d.cascadeAction := p.implements_list d.order

theorem expansion [Infinite K] (h : F.Implements p.n d.w₀.toLinearMap) : d.Expansion :=
  d.expansion_iff.mpr (p.implements.unique h)

end RootGroups
end AffineGroup.Flag.Data
end
end CharTwo
