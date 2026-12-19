import CharTwo.VertexStraighten

/-!
# The simultaneous kernel on a cyclic module

If the full product does not kill the generator, the simultaneous
kernel is the line of that product. Choose the lightest word of
nonzero coefficient, breaking ties by maximal length. Multiplication
by its complement detects exactly that coefficient.
-/

noncomputable section
namespace CharTwo.Vertex.Positive
set_option autoImplicit false

variable {K R ι : Type} [Field K] [Ring R] [Algebra K R] [DecidableEq ι] [Fintype ι]
    {E : ι → R} {h : ι → ℤ}

omit [Fintype ι] in
theorem wt_list (h : ι → ℤ) (S : Finset ι) : wt h S.toList = ∑ i ∈ S, h i := by
  rw [wt,← List.sum_toFinset h S.nodup_toList,S.toList_toFinset]

namespace Relations
variable (r : Relations K E h)
include r

theorem complement (S : Finset ι) :
    word E Sᶜ.toList * word E S.toList = word E Finset.univ.toList := by
  rw [← word_append]
  apply r.top
  · refine List.nodup_append'.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,
      List.disjoint_left.mpr (fun i hi hj => ?_)⟩
    exact (Finset.mem_compl.mp (Finset.mem_toList.mp hi)) (Finset.mem_toList.mp hj)
  rw [List.toFinset_append,Finset.toList_toFinset,Finset.toList_toFinset,
    Finset.union_comm,Finset.union_compl]

theorem orthogonal (S T : Finset ι) (hne : T ≠ S)
    (hle : ∑ i ∈ S, h i ≤ ∑ i ∈ T, h i)
    (hcard : ∑ i ∈ S, h i = ∑ i ∈ T, h i → T.card ≤ S.card) :
    word E Sᶜ.toList * word E T.toList = 0 := by
  rw [← word_append]
  have he : wt h (Sᶜ.toList ++ T.toList) = ∑ i ∈ Sᶜ, h i + ∑ i ∈ T, h i := by
    rw [wt_append,wt_list,wt_list]
  have hs := Finset.sum_compl_add_sum S h
  rcases hle.eq_or_lt with heq|hlt
  · have hw : ∑ i, h i ≤ wt h (Sᶜ.toList ++ T.toList) := by rw [he,← heq,hs]
    refine r.top_duplicate (fun hnd => ?_) hw ?_
    · have hf := r.full hnd hw
      rw [List.toFinset_append,Finset.toList_toFinset,Finset.toList_toFinset] at hf
      apply hne
      ext i
      constructor
      · intro hi
        by_contra hn
        exact List.disjoint_left.mp (List.nodup_append'.mp hnd).2.2
          (Finset.mem_toList.mpr (Finset.mem_compl.mpr hn)) (Finset.mem_toList.mpr hi)
      intro hi
      have : i ∈ Sᶜ ∪ T := by rw [hf];exact Finset.mem_univ _
      exact (Finset.mem_union.mp this).resolve_left (fun hj => Finset.mem_compl.mp hj hi)
    · rw [List.length_append,Finset.length_toList,Finset.length_toList]
      have := hcard heq
      have := Finset.card_compl_add_card S
      omega
  apply r.overweight
  rw [he,← hs]
  exact add_lt_add_right hlt _

end Relations

variable {V : Type} [AddCommGroup V] [Module K V]
    {D : ι → Module.End K V} {x y : V}

def cyclic (D : ι → Module.End K V) (x : V) : Submodule K V :=
  Submodule.span K (Set.range fun l : List ι => word D l x)

omit [Fintype ι] [DecidableEq ι] in
theorem cyclic_word (D : ι → Module.End K V) (x : V) (l : List ι) :
    word D l x ∈ cyclic D x := Submodule.subset_span ⟨l,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem cyclic_self (D : ι → Module.End K V) (x : V) : x ∈ cyclic D x :=
  cyclic_word D x []

omit [Fintype ι] [DecidableEq ι] in
theorem cyclic_step (hy : y ∈ cyclic D x) (i : ι) : D i y ∈ cyclic D x := by
  induction hy using Submodule.span_induction with
  | mem z h =>
    obtain ⟨l,rfl⟩ := h
    exact cyclic_word D x (i :: l)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [map_add];exact Submodule.add_mem _ ih ik
  | smul _ _ _ ih => rw [map_smul];exact Submodule.smul_mem _ _ ih

omit [Fintype ι] [DecidableEq ι] in
theorem word_kill (hy : ∀ i, D i y = 0) (l : List ι) (hl : l ≠ []) : word D l y = 0 := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l i _ =>
    rw [word_append,mul_apply_eq_comp,show word D [i] = D i from List.prod_singleton,
      hy,map_zero]

namespace Relations
variable (r : Relations K D h)
include r

theorem coefficients (hy : y ∈ cyclic D x) :
    ∃ c : Finset ι → K, ∑ S, c S • word D S.toList x = y := by
  rw [← Submodule.mem_span_range_iff_exists_fun K (v := fun S : Finset ι => word D S.toList x)]
  refine (show cyclic D x ≤ _ from ?_) hy
  rw [cyclic,Submodule.span_le]
  rintro _ ⟨l,rfl⟩
  let W := Submodule.span K (Set.range fun S : Finset ι => word D S.toList x)
  exact r.span (W.comap (LinearMap.applyₗ x))
    (fun S => Submodule.subset_span ⟨S,rfl⟩) l

theorem socle (hx : word D Finset.univ.toList x ≠ 0)
    (hy : y ∈ cyclic D x) (hk : ∀ i, D i y = 0) :
    ∃ c : K, c • word D Finset.univ.toList x = y := by
  classical
  obtain ⟨c,hc⟩ := r.coefficients hy
  by_cases hz : ∀ S ≠ Finset.univ, c S = 0
  · rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _) (fun S _ h => by
      rw [hz S h,zero_smul])] at hc
    exact ⟨_,hc⟩
  push Not at hz
  obtain ⟨B,hB,hB'⟩ := hz
  let supp := Finset.univ.filter (fun S => c S ≠ 0)
  have hm S : S ∈ supp ↔ c S ≠ 0 := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  let f (S : Finset ι) := ∑ i ∈ S, h i
  obtain ⟨M,hM,hmin⟩ := supp.exists_min_image f ⟨B,(hm _).mpr hB'⟩
  let tie := supp.filter (fun S => f S = f M)
  obtain ⟨S,hS,hmax⟩ := tie.exists_max_image Finset.card ⟨M,Finset.mem_filter.mpr ⟨hM,rfl⟩⟩
  obtain ⟨hs,he⟩ := Finset.mem_filter.mp hS
  have hn : S ≠ Finset.univ := by
    intro he'
    have hb : ∑ i, h i ≤ wt h B.toList := by
      rw [wt_list]
      exact (show f Finset.univ ≤ f B by rw [← he',he];exact hmin B ((hm B).mpr hB'))
    have := r.full B.nodup_toList hb
    rw [Finset.toList_toFinset] at this
    contradiction
  have hne : Sᶜ.toList ≠ [] := fun h => hn ((Finset.compl_eq_empty_iff S).mp
    (Finset.toList_eq_nil.mp h))
  have hc' := word_kill hk Sᶜ.toList hne
  rw [← hc,map_sum,Finset.sum_eq_single_of_mem S (Finset.mem_univ _)] at hc'
  · rw [map_smul,← mul_apply_eq_comp,r.complement] at hc'
    exact (smul_ne_zero ((hm S).mp hs) hx hc').elim
  intro T _ hts
  by_cases ht : c T = 0
  · rw [ht,zero_smul,map_zero]
  have ht' := (hm _).mpr ht
  have hm' : f S ≤ f T := he.trans_le (hmin T ht')
  have ht'' (e : f S = f T) : T.card ≤ S.card :=
    hmax _ (Finset.mem_filter.mpr ⟨ht',e.symm.trans he⟩)
  rw [map_smul,← mul_apply_eq_comp,r.orthogonal S T hts hm' ht'',LinearMap.zero_apply,smul_zero]

end Relations
end CharTwo.Vertex.Positive
