import PhaseTwo.ManuscriptLinearFlags

/-! # Section 12, order and strict bounds for the complementary columns -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


def pos (x : Pair n) := x.1.image f
def neg (x : Pair n) := x.2ᶜ.image f
def topCol (n : ℕ) := (univ : Sets n).image f
def extra (l : Pairs n) : ℕ := (l.map fun x => x.1.card-1).sum
def ordinary (l : Pairs n) : List (Col n) := (l.map neg).reverse ++ (l.map pos)
def tableau (l : Pairs n) := List.replicate (extra l) (topCol n) ++ ordinary l

variable {l : Pairs n}

theorem Ordered.bounds (h : Ordered l) {x : Pair n} (hx : x ∈ l) :
    0 < x.1.card ∧ x.1.card = x.2.card ∧ x.1.card ≤ n/2 := by
  obtain ⟨hp,he⟩ := h.sizes x hx
  have hb := (h.mixed x hx).bound
  rw [lhs,rhs,(merged_spec _ _).1] at hb
  exact ⟨hp,he,by omega⟩

theorem Ordered.strict (h : Ordered l) {I : Col n} (hi : I ∈ ordinary l) :
    0 < I.card ∧ I.card < n := by
  simp only [ordinary,List.mem_append,List.mem_reverse,List.mem_map] at hi
  rcases hi with (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · have := h.bounds hx
    rw [neg,card_image_of_injective _ finj,card_compl,Fintype.card_fin]
    omega
  have := h.bounds hx
  rw [pos,card_image_of_injective _ finj]
  omega

theorem Ordered.positive (h : Ordered l) : ∀ I ∈ tableau l, 0 < I.card := by
  intro I hi
  rcases List.mem_append.mp hi with hr|ho
  · obtain ⟨ht,rfl⟩ := List.mem_replicate.mp hr
    rw [topCol,card_image_of_injective _ finj,card_univ,Fintype.card_fin]
    cases l with
    | nil => simp [extra] at ht
    | cons x l =>
      have := h.bounds (x := x) List.mem_cons_self
      omega
  exact (h.strict ho).1

theorem Ordered.pos_order (h : Ordered l) : (l.map pos).Pairwise Before := by
  rw [List.pairwise_map]
  exact (List.pairwise_map.mp h.left).imp fun hv => same hv

theorem Ordered.neg_order (h : Ordered l) : (l.map neg).reverse.Pairwise Before := by
  rw [List.pairwise_reverse,List.pairwise_map]
  exact (List.pairwise_map.mp h.right).imp fun hv => opposite hv

theorem Ordered.normal (h : Ordered l) : (ordinary l).Pairwise Before := by
  refine List.pairwise_append.mpr ⟨h.neg_order,h.pos_order,?_⟩
  intro I hi J hj
  cases l with
  | nil => simp at hi
  | cons x l =>
    have ha : Before (neg x) (pos x) := bridge (h.mixed x List.mem_cons_self)
    have hb : Before I (neg x) := by
      have ht := List.mem_reverse.mp hi
      rcases List.mem_cons.mp ht with rfl|hm
      · exact first _ _ (Subset.refl _)
      exact (List.pairwise_cons.mp (List.pairwise_reverse.mp h.neg_order)).1 _ hm
    have hc : Before (pos x) J := by
      rcases List.mem_cons.mp hj with rfl|hm
      · exact first _ _ (Subset.refl _)
      exact (List.pairwise_cons.mp h.pos_order).1 _ hm
    exact hb.trans (ha.trans hc)

theorem columns_f (l : Pairs n) (I : Col n) (hi : I ∈ tableau l) :
    ∃ J : Sets n, I = J.image f := by
  simp only [tableau,ordinary,List.mem_append,List.mem_replicate,List.mem_reverse,List.mem_map] at hi
  rcases hi with ⟨_,rfl⟩|(⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;> exact ⟨_,rfl⟩

theorem Ordered.chain (h : Ordered l) : (tableau l).Pairwise Before := by
  refine List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (.inr (first _ _ (Subset.refl _))),h.normal,?_⟩
  intro I hi J hj
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hi
  obtain ⟨T,rfl⟩ := columns_f l J (List.mem_append.mpr (.inr hj))
  exact first _ _ (subset_univ _)

end
end PhaseTwo.ManuscriptLate.LinearCone
