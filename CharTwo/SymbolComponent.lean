import CharTwo.SymbolBorelTransport

/-!
# The identity component of a subgroup on field-valued points

The union of the connected subsets through 1 is a subgroup, closed
whenever the original subgroup is closed. Maximality of a Borel
therefore controls connected families in any solvable closed
subgroup containing it.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {B C : Subgroup (G.Point K)} {S T U V : Set (G.Point K)} {x : G.Point K}

theorem closed_of_test
    (h : ∀ x : G.Point K, (∀ a : A, (∀ y ∈ S, y.eval a = 0) → x.eval a = 0) → x ∈ S) :
    G.Closed S := by
  intro x hx
  have h' := mt (h x) hx
  push Not at h'
  obtain ⟨a,ha,hn⟩ := h'
  exact ⟨fun y => y.eval a,⟨1,fun _ => a,fun _ => 1,fun y => by simp⟩,hn,ha⟩

theorem Closed.translate_pull (h : G.Closed S) (g : G.Point K) :
    G.Closed ((fun x => g⁻¹ * x) ⁻¹' S) := by
  apply closed_of_test
  intro x hx
  apply h.test
  intro a ha
  have h1 (b : G.Point K) : b.eval (G.regularL g a) = (g⁻¹*b).eval a := G.regular_left a g b
  rw [← h1]
  exact hx _ fun b hb => (h1 b).trans (ha _ hb)

theorem Connected.translate_image (h : G.Connected S) (g : G.Point K) :
    G.Connected ((fun x => g⁻¹ * x) '' S) := by
  refine ⟨h.1.image _,fun U V hu hv hc hd => ?_⟩
  have h' := h.2 _ _ (hu.translate_pull g) (hv.translate_pull g)
  refine (h' (fun x hx => hc ⟨x,hx,rfl⟩) ?_).imp
    Set.image_subset_iff.mpr Set.image_subset_iff.mpr
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨hx,h1⟩,h2⟩
  have hm : g⁻¹*x ∈ ((fun y => g⁻¹*y) '' S ∩ U) ∩ V := ⟨⟨⟨_,hx,rfl⟩,h1⟩,h2⟩
  exact Set.notMem_empty _ (hd ▸ hm)

theorem Connected.focus (h : G.Connected S) (hu : G.Closed U) (hv : G.Closed V)
    (hc : T ⊆ U ∪ V) (hd : T ∩ U ∩ V = ∅) (hs : S ⊆ T) (hx : x ∈ S) (hU : x ∈ U) :
    S ⊆ U := by
  have hdisj : S ∩ U ∩ V = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨⟨hz,hu⟩,hv⟩
    exact Set.notMem_empty _ (hd ▸ (show z ∈ T ∩ U ∩ V from ⟨⟨hs hz,hu⟩,hv⟩))
  exact (h.2 U V hu hv (hs.trans hc) hdisj).resolve_right fun hf =>
    Set.notMem_empty _ (hdisj ▸ (show x ∈ S ∩ U ∩ V from ⟨⟨hx,hU⟩,hf hx⟩))

theorem Connected.glue (h : G.Connected S) (k : G.Connected T) (hs : x ∈ S) (ht : x ∈ T) :
    G.Connected (S ∪ T) := by
  refine ⟨⟨x,Or.inl hs⟩,fun U V hu hv hc hd => ?_⟩
  rcases hc (Or.inl hs) with hU|hV
  · exact Or.inl (Set.union_subset
      (h.focus hu hv hc hd Set.subset_union_left hs hU)
      (k.focus hu hv hc hd Set.subset_union_right ht hU))
  · rw [Set.union_comm U V] at hc
    rw [Set.inter_right_comm] at hd
    exact Or.inr (Set.union_subset
      (h.focus hv hu hc hd Set.subset_union_left hs hV)
      (k.focus hv hu hc hd Set.subset_union_right ht hV))

def SamePiece (B : Subgroup (G.Point K)) (x : G.Point K) : Prop :=
  ∃ S ⊆ (B : Set (G.Point K)), G.Connected S ∧ 1 ∈ S ∧ x ∈ S

theorem SamePiece.one (B : Subgroup (G.Point K)) : SamePiece B 1 := by
  refine ⟨{1},Set.singleton_subset_iff.mpr B.one_mem,⟨Set.singleton_nonempty _,?_⟩,rfl,rfl⟩
  intro U V _ _ h _
  exact (h (Set.mem_singleton 1)).imp Set.singleton_subset_iff.mpr Set.singleton_subset_iff.mpr

theorem SamePiece.inv_mul {y : G.Point K} (hx : SamePiece B x) (hy : SamePiece B y) :
    SamePiece B (x⁻¹*y) := by
  obtain ⟨S,hS,hs,h1,hx⟩ := hx
  obtain ⟨T,hT,ht,h2,hy⟩ := hy
  refine ⟨_,?_,(hs.glue ht h1 h2).translate_image x,⟨x,Or.inl hx,inv_mul_cancel _⟩,
    ⟨y,Or.inr hy,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  exact B.mul_mem (B.inv_mem (hS hx)) (Set.union_subset hS hT hz)

theorem SamePiece.inv (hx : SamePiece B x) : SamePiece B x⁻¹ := by
  simpa only [mul_one] using hx.inv_mul (SamePiece.one B)

def neutral (B : Subgroup (G.Point K)) : Subgroup (G.Point K) where
  carrier := {x | SamePiece B x}
  one_mem' := SamePiece.one B
  inv_mem' := SamePiece.inv
  mul_mem' := fun {_ _} hx hy => by
    simpa only [Set.mem_ofPred_eq,inv_inv] using (SamePiece.inv hx).inv_mul hy

theorem neutral_le (B : Subgroup (G.Point K)) : neutral B ≤ B := by
  rintro x ⟨_,hs,_,_,hx⟩
  exact hs hx

theorem subset_neutral (hS : S ⊆ (B : Set (G.Point K))) (hc : G.Connected S) (h1 : 1 ∈ S) :
    S ⊆ (neutral B : Set (G.Point K)) :=
  fun _ hx => ⟨S,hS,hc,h1,hx⟩

theorem neutral_connected (B : Subgroup (G.Point K)) :
    G.Connected (neutral B : Set (G.Point K)) := by
  refine ⟨⟨1,(neutral B).one_mem⟩,fun U V hu hv hc hd => ?_⟩
  rcases hc (neutral B).one_mem with hU|hV
  · left
    rintro x ⟨S,hS,hs,h1,hx⟩
    exact hs.focus hu hv hc hd (subset_neutral hS hs h1) h1 hU hx
  · right
    rw [Set.union_comm U V] at hc
    rw [Set.inter_right_comm] at hd
    rintro x ⟨S,hS,hs,h1,hx⟩
    exact hs.focus hv hu hc hd (subset_neutral hS hs h1) h1 hV hx

theorem Connected.insert_limit (h : G.Connected S)
    (hx : ∀ a : A, (∀ y ∈ S, y.eval a = 0) → x.eval a = 0) :
    G.Connected (insert x S) := by
  refine ⟨Set.insert_nonempty _ _,fun U V hu hv hc hd => ?_⟩
  have hd' : S ∩ U ∩ V = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨⟨hz,hU⟩,hV⟩
    exact Set.notMem_empty _ (hd ▸ (show z ∈ insert x S ∩ U ∩ V from
      ⟨⟨Set.mem_insert_of_mem _ hz,hU⟩,hV⟩))
  have add (T : Set (G.Point K)) (hT : G.Closed T) (hs : S ⊆ T) : insert x S ⊆ T :=
    Set.insert_subset (hT.test (fun a ha => hx a (fun z hz => ha z (hs hz)))) hs
  exact (h.2 _ _ hu hv ((Set.subset_insert x S).trans hc) hd').imp (add _ hu) (add _ hv)

theorem neutral_closed (h : G.Closed (B : Set (G.Point K))) :
    G.Closed (neutral B : Set (G.Point K)) := by
  apply closed_of_test
  intro x hx
  have hh : x ∈ B := h.test (fun a ha => hx a (fun z hz => ha z (neutral_le B hz)))
  exact ⟨_,Set.insert_subset hh (neutral_le B),(neutral_connected B).insert_limit hx,
    Set.mem_insert_of_mem _ (neutral B).one_mem,Set.mem_insert _ _⟩

end
end CharTwo.AffineGroup
