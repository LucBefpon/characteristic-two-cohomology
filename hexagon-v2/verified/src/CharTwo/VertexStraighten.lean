import CharTwo.VertexGallery

/-!
# Square-free words in positive operators

In a positively weighted family, interchanging factors leaves the
weight unchanged and introduces only shorter words. Consequently the
top product is independent of the order, all larger weights vanish,
and all products span the same space as a finite family of products
without repetition.
-/

noncomputable section
namespace CharTwo.Vertex.Positive
set_option autoImplicit false

variable {K R ι : Type} [Field K] [Ring R] [Algebra K R]
    {E : ι → R} {h : ι → ℤ} {l m : List ι}

def word (E : ι → R) (l : List ι) : R := (l.map E).prod

def wt (h : ι → ℤ) (l : List ι) : ℤ := (l.map h).sum

structure Relations (K : Type) [Field K] [Algebra K R] (E : ι → R) (h : ι → ℤ) : Prop where
  pos : ∀ i, 0 < h i
  square : ∀ i, E i * E i = 0
  exchange : ∀ i j, E i * E j - E j * E i = 0 ∨
    ∃ (k : ι) (c : K), h k = h i+h j ∧ E i * E j - E j * E i = c • E k

theorem word_append (E : ι → R) (l m : List ι) : word E (l++m) = word E l * word E m := by
  rw [word,List.map_append,List.prod_append]
  rfl

theorem word_cons (E : ι → R) (i : ι) (l : List ι) : word E (i::l) = E i * word E l := rfl

theorem wt_append (h : ι → ℤ) (l m : List ι) : wt h (l++m) = wt h l + wt h m := by
  rw [wt,List.map_append,List.sum_append]
  rfl

theorem wt_cons (h : ι → ℤ) (i : ι) (l : List ι) : wt h (i::l) = h i + wt h l := rfl

theorem wt_perm (h : ι → ℤ) (hp : l.Perm m) : wt h l = wt h m := (hp.map _).sum_eq

theorem duplicate (hl : ¬ l.Nodup) : ∃ i t, l.Perm (i::i::t) := by
  classical
  induction l with
  | nil => exact (hl List.nodup_nil).elim
  | cons i l ih =>
    by_cases hi : i ∈ l
    · exact ⟨i,_,(List.perm_cons_erase hi).cons _⟩
    obtain ⟨j,t,ht⟩ := ih (fun h => hl (List.nodup_cons.mpr ⟨hi,h⟩))
    exact ⟨j,i::t,((ht.cons i).trans (List.Perm.swap j i _)).trans
      ((List.Perm.swap j i t).cons j)⟩

namespace Relations
variable (r : Relations K E h) (J : Submodule K R)
include r

theorem exchange_context (hp : l.Perm m) (p : List ι)
    (hr : ∀ t : List ι, t.length < (p++l).length → wt h t = wt h (p++l) → word E t ∈ J) :
    word E (p++l) - word E (p++m) ∈ J := by
  induction hp generalizing p with
  | nil => rw [sub_self];exact J.zero_mem
  | cons i _ ih =>
    simpa only [List.append_assoc,List.singleton_append] using ih (p++[i])
      (by simpa only [List.append_assoc,List.singleton_append] using hr)
  | swap i j l =>
    rw [word_append,word_append,word_cons,word_cons,word_cons,word_cons,
      ← mul_sub,← mul_assoc,← mul_assoc,← sub_mul]
    rcases r.exchange j i with he | ⟨k,c,hk,he⟩
    · rw [he,zero_mul,mul_zero]
      exact J.zero_mem
    rw [he,smul_mul_assoc,mul_smul_comm]
    apply J.smul_mem
    rw [← word_cons,← word_append]
    apply hr
    · simp only [List.length_append,List.length_cons]
      omega
    rw [wt_append,wt_append,wt_cons,wt_cons,wt_cons,hk,add_assoc]
  | trans h₁ _ ih ik =>
    rw [← sub_add_sub_cancel _ (word E (p ++ _)) _]
    refine J.add_mem (ih _ hr) (ik _ ?_)
    rw [List.length_append,← h₁.length_eq,← List.length_append,← wt_perm h (h₁.append_left p)]
    exact hr

theorem permute (hp : l.Perm m)
    (hr : ∀ t : List ι, t.length < l.length → wt h t = wt h l → word E t ∈ J) :
    word E l - word E m ∈ J := r.exchange_context J hp [] hr

theorem reduce (hl : ¬ l.Nodup)
    (hr : ∀ t : List ι, t.length < l.length → wt h t = wt h l → word E t ∈ J) :
    word E l ∈ J := by
  obtain ⟨i,t,ht⟩ := duplicate hl
  have hh := r.permute J ht hr
  rwa [word_cons _ i,word_cons _ i,← mul_assoc,r.square,zero_mul,sub_zero] at hh

variable [DecidableEq ι]

theorem span (hs : ∀ S : Finset ι, word E S.toList ∈ J) (l : List ι) : word E l ∈ J := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hl : l.Nodup
    · have hp : l.Perm l.toFinset.toList := by
        apply (List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).mpr
        simp
      have he := r.permute J hp (fun t ht _ => ih t ht)
      have := J.add_mem he (hs l.toFinset)
      rwa [sub_add_cancel] at this
    exact r.reduce J hl (fun t ht _ => ih t ht)

variable [Fintype ι]

theorem full (hl : l.Nodup) (hw : ∑ i, h i ≤ wt h l) : l.toFinset = Finset.univ := by
  by_contra hn
  have hne : l.toFinsetᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty,ne_eq,Finset.compl_eq_empty_iff]
    exact hn
  have hp : 0 < ∑ i ∈ l.toFinsetᶜ, h i := Finset.sum_pos (fun i _ => r.pos i) hne
  have hh := Finset.sum_compl_add_sum l.toFinset h
  rw [List.sum_toFinset h hl] at hh
  unfold wt at hw
  omega

theorem too_short (l : List ι) (hw : ∑ i, h i ≤ wt h l)
    (ht : l.length < Fintype.card ι) : word E l = 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hl : l.Nodup
    · have := List.toFinset_card_of_nodup hl
      rw [r.full hl hw,Finset.card_univ] at this
      omega
    exact r.reduce ⊥ hl (fun t ht' he => ih t ht' (he.symm ▸ hw) (ht'.trans ht))

theorem overweight (l : List ι) (hw : ∑ i, h i < wt h l) : word E l = 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hl : l.Nodup
    · have := List.sum_toFinset h hl
      rw [r.full hl hw.le] at this
      exact (hw.ne this).elim
    exact r.reduce ⊥ hl (fun t ht he => ih t ht (he.symm ▸ hw))

theorem top_perm (hp : l.Perm m) (hw : ∑ i, h i ≤ wt h l)
    (ht : l.length ≤ Fintype.card ι) : word E l = word E m := by
  apply sub_eq_zero.mp
  exact r.permute ⊥ hp (fun t ht' he => r.too_short _ (he.symm ▸ hw) (ht'.trans_le ht))

theorem top_duplicate (hl : ¬ l.Nodup) (hw : ∑ i, h i ≤ wt h l)
    (ht : l.length ≤ Fintype.card ι) : word E l = 0 :=
  r.reduce ⊥ hl (fun _ ht' he => r.too_short _ (he.symm ▸ hw) (ht'.trans_le ht))

theorem top (hl : l.Nodup) (hu : l.toFinset = Finset.univ) :
    word E l = word E Finset.univ.toList := by
  apply r.top_perm
  · apply (List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).mpr
    simp only [← List.mem_toFinset,hu,Finset.toList_toFinset,implies_true]
  · rw [wt,← List.sum_toFinset h hl,hu]
  rw [← List.toFinset_card_of_nodup hl,hu,Finset.card_univ]

end Relations
end CharTwo.Vertex.Positive
