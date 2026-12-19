import CharTwo.SymbolIndexHighest
import CharTwo.SymbolIndexCoroot

/-!
# The simultaneous componentwise Kostant cascade

One round takes the greatest root of every irreducible component.
The next round operates on the roots perpendicular to the whole
round. We compare that recursion with the one-root-at-a-time
predicate in the statement of Theorem B, in both directions.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {S T C : Finset F.P} {a b c : F.P}

open Classical

def highestLayer (d : F.Data) (S : Finset F.P) : Finset F.P :=
  S.filter (d.ComponentHighest S)

theorem mem_highestLayer : a ∈ d.highestLayer S ↔ d.ComponentHighest S a :=
  Finset.mem_filter.trans ⟨And.right,fun h => ⟨h.1,h⟩⟩

def orthogonalTo (d : F.Data) (S H : Finset F.P) : Finset F.P :=
  S.filter (fun b => ∀ a ∈ H, Lattice.pair b (d.coroot a) = 0)

theorem orthogonalTo_insert (d : F.Data) (S H : Finset F.P) (a : F.P) :
    d.orthogonalTo S (insert a H) = d.orthogonalTo (d.perp S a) H := by
  ext b
  simp only [orthogonalTo,perp,Finset.mem_filter,Finset.forall_mem_insert,and_assoc]

theorem orthogonalTo_empty (d : F.Data) (S : Finset F.P) : d.orthogonalTo S ∅ = S := by
  simp [orthogonalTo]

/-- The recursion choosing *all* greatest roots at each step. -/
inductive ComponentCascade (d : F.Data) : Finset F.P → Finset F.P → Prop
  | empty : ComponentCascade d ∅ ∅
  | round {S C : Finset F.P} (hs : S.Nonempty)
      (rest : ComponentCascade d (d.orthogonalTo S (d.highestLayer S)) C) :
      ComponentCascade d S (d.highestLayer S ∪ C)

theorem ComponentCascade.unique {D : Finset F.P} (h : d.ComponentCascade S C)
    (k : d.ComponentCascade S D) : C = D := by
  induction h generalizing D with
  | empty =>
    cases k with
    | empty => rfl
    | round h => exact (Finset.not_nonempty_empty h).elim
  | round h _ ih =>
    cases k with
    | empty => exact (Finset.not_nonempty_empty h).elim
    | round _ rest => rw [ih rest]

variable [Infinite K]

theorem Subsystem.layer (s : d.Subsystem S) (hp : d.PositiveHeights) :
    ∀ a ∈ d.highestLayer S, Highest S a :=
  fun _ ha => (s.highest_iff hp).mpr (mem_highestLayer.mp ha)

/-- Any currently highest root can be taken first. Orthogonal
choices can be exchanged without changing the residual subsystem. -/
theorem Subsystem.extract (s : d.Subsystem S) (h : Cascade d.coroot S C) (ha : Highest S a) :
    ∃ D, Cascade d.coroot (d.perp S a) D ∧ C = insert a D := by
  induction h with
  | empty => exact (Finset.notMem_empty a ha.1).elim
  | @step S C b hb rest ih =>
    by_cases e : a = b
    · subst b
      exact ⟨C,rest,rfl⟩
    have ga : d.Grade S a := ⟨s,ha⟩
    have gb : d.Grade S b := ⟨s,hb⟩
    have ha' : Highest (d.perp S b) a :=
      highest_restrict ha (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨ha.1,gb.orthogonal ha e⟩)
    have hb' : Highest (d.perp S a) b :=
      highest_restrict hb (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨hb.1,ga.orthogonal hb (Ne.symm e)⟩)
    obtain ⟨D,hd,rfl⟩ := ih (s.perp b) ha'
    refine ⟨insert b D,Cascade.step hb' ?_,Finset.insert_comm _ _ _⟩
    unfold Data.perp at hd ⊢
    rw [Finset.filter_comm]
    exact hd

theorem Subsystem.extract_layer (s : d.Subsystem S) (h : Cascade d.coroot S C)
    {H : Finset F.P} (hh : ∀ x ∈ H, Highest S x) :
    d.Subsystem (d.orthogonalTo S H) ∧
      ∃ D, Cascade d.coroot (d.orthogonalTo S H) D ∧ C = H ∪ D := by
  induction H using Finset.induction_on generalizing S C with
  | empty =>
    rw [orthogonalTo_empty]
    exact ⟨s,C,h,(Finset.empty_union _).symm⟩
  | @insert a H ha ih =>
    rw [orthogonalTo_insert]
    have ga : d.Grade S a := ⟨s,hh a (Finset.mem_insert_self _ _)⟩
    obtain ⟨D,hd,rfl⟩ := s.extract h ga.high
    have hH (x : F.P) (hx : x ∈ H) : Highest (d.perp S a) x := by
      have h' := hh x (Finset.mem_insert_of_mem hx)
      exact highest_restrict h' (Finset.filter_subset _ _)
        (Finset.mem_filter.mpr ⟨h'.1,ga.orthogonal h' (fun e => ha (e ▸ hx))⟩)
    obtain ⟨s',E,he,rfl⟩ := ih (s.perp a) hd hH
    exact ⟨s',E,he,(Finset.insert_union _ _ _).symm⟩

theorem Subsystem.insert_layer (s : d.Subsystem S) {H : Finset F.P}
    (hh : ∀ x ∈ H, Highest S x) (h : Cascade d.coroot (d.orthogonalTo S H) C) :
    Cascade d.coroot S (H ∪ C) := by
  induction H using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.empty_union]
    rwa [orthogonalTo_empty] at h
  | @insert a H ha ih =>
    rw [orthogonalTo_insert] at h
    rw [Finset.insert_union]
    have ga : d.Grade S a := ⟨s,hh a (Finset.mem_insert_self _ _)⟩
    refine Cascade.step ga.high (ih (s.perp a) ?_ h)
    intro x hx
    have h' := hh x (Finset.mem_insert_of_mem hx)
    exact highest_restrict h' (Finset.filter_subset _ _)
      (Finset.mem_filter.mpr ⟨h'.1,ga.orthogonal h' (fun e => ha (e ▸ hx))⟩)

theorem Subsystem.after_layer (s : d.Subsystem S) (hp : d.PositiveHeights)
    (H : Finset F.P) (hh : H ⊆ d.highestLayer S) : d.Subsystem (d.orthogonalTo S H) := by
  induction H using Finset.induction_on generalizing S with
  | empty => rwa [orthogonalTo_empty]
  | @insert a H ha ih =>
    rw [orthogonalTo_insert]
    have ga : d.Grade S a := ⟨s,s.layer hp _ (hh (Finset.mem_insert_self _ _))⟩
    refine ih (s.perp a) ?_
    intro x hx
    have h' := s.layer hp _ (hh (Finset.mem_insert_of_mem hx))
    exact mem_highestLayer.mpr (((s.perp a).highest_iff hp).mp
      (highest_restrict h' (Finset.filter_subset _ _)
        (Finset.mem_filter.mpr ⟨h'.1,ga.orthogonal h' (fun e => ha (e ▸ hx))⟩)))

theorem Subsystem.next_strict (s : d.Subsystem S) (hp : d.PositiveHeights)
    (hs : S.Nonempty) : d.orthogonalTo S (d.highestLayer S) ⊂ S := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,⟨_,hb⟩,-⟩ := s.unique_greatest hp ha
  refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
  have he := (Finset.mem_filter.mp (h hb.1)).2 b (mem_highestLayer.mpr hb)
  rw [(d.reflection b (s.sub hb.1)).1] at he
  contradiction

theorem Subsystem.cascade_iff (s : d.Subsystem S) (hp : d.PositiveHeights) :
    Cascade d.coroot S C ↔ d.ComponentCascade S C := by
  constructor
  · intro h
    induction S using Finset.strongInductionOn generalizing C
    next S ih =>
      rcases S.eq_empty_or_nonempty with e|hs
      · subst S
        have he : C = ∅ := Finset.Subset.antisymm h.subset (Finset.empty_subset _)
        subst C
        exact .empty
      obtain ⟨s',D,hd,rfl⟩ := s.extract_layer h (s.layer hp)
      exact .round hs (ih _ (s.next_strict hp hs) s' hd)
  · intro h
    induction h with
    | empty => exact .empty
    | round _ _ ih =>
      exact s.insert_layer (s.layer hp) (ih (s.after_layer hp _ (Finset.Subset.refl _)))

theorem RootSupport.component_cascade (h : d.RootSupport) :
    d.ComponentCascade d.roots d.cascade :=
  (h.subsystem.cascade_iff h.positive).mp d.recursion

theorem RootSupport.cascade_eq (h : d.RootSupport) (e : F.Data) : d.cascade = e.cascade := by
  have aux {S C : Finset F.P} (c : Cascade e.coroot S C) (hs : S ⊆ d.roots) :
      Cascade d.coroot S C := by
    induction c with
    | empty => exact .empty
    | step hi _ ih =>
      refine Cascade.step hi ?_
      rw [d.coroot_eq e (hs hi.1)]
      exact ih ((Finset.filter_subset _ _).trans hs)
  have he : Cascade d.coroot d.roots e.cascade := by
    rw [d.roots_eq e]
    exact aux e.recursion (d.roots_eq e).symm.subset
  exact h.component_cascade.unique ((h.subsystem.cascade_iff h.positive).mp he)

end
end CharTwo.AffineGroup.Flag.Data
