import PhaseTwo.ManuscriptLatePfColumns

/-! # Proposition 12.1, ordering the rows of a Pfaffian tableau -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {m d w : ℕ} {M : AddSubgroup R} {z : R} {A B D I H U : Col n}
variable {L L' Q T : Text n}

theorem valid_pair : Valid [I,H] ↔ 0 < I.card ∧ 0 < H.card := by simp [Valid]

theorem Counter.heights (h : Counter P v M [I,H]) : H.card ≤ I.card := by
  by_contra! hn
  have hH : H.card ≤ 2*n := by simpa using card_le_univ H
  have hb : Better (duplicate [I,H]) (duplicate [H,I]) := by
    refine .inr ⟨by simp [Weight,add_comm],.inr ⟨by simp [score,duplicate,add_comm],fun l => ?_⟩⟩
    change (2*n-H.card) :: _ < (2*n-I.card) :: _
    exact List.Lex.rel (show 2*n-H.card < 2*n-I.card by omega)
  have ht := h.accepts _ (valid_pair.mpr (valid_pair.mp h.legal).symm) (by simp [Boxes,add_comm]) hb
  exact h.bad (by simpa only [val_two,mul_comm] using ht)

variable [CharP R 2]

theorem Counter.across (h : Counter P v M [I,H]) (hp : Alternating P) : Before I H := by
  obtain ⟨hi,hh⟩ := valid_pair.mp h.legal
  have hc := h.heights
  by_contra hn
  obtain ⟨q⟩ := fault hc hn
  obtain ⟨h1,h2,h3⟩ := q.sizes
  let g (J : Col n) := shuffleFactor P v q.A q.T.card J *
    shuffleFactor P v q.B q.V.card (q.pool \ J)
  have hs : (∑ J ∈ q.pool.powerset, g J) ∈ M := by
    have hz := h.tall hc
    have hw := q.weights
    have ht : Target P v M I.card (q.pool.card + q.A.card + q.B.card)
        (mass q.pool + mass q.A + mass q.B) 1 := by
      convert hz using 1 <;> omega
    simpa only [one_mul] using shuffle hp q.T.card q.V.card q.taller ht
  have he : g q.T = valAt P v [I,H] := by
    rw [val_two]
    unfold g
    rw [q.rest,factor_good _ _ q.dA,factor_good _ _ q.dB,q.left,q.right]
  apply h.bad
  rw [← he]
  refine force (g := g) q.source hs ?_
  intro J hJ hnJ hg
  unfold g at hg ⊢
  obtain ⟨ht,hd⟩ := factor_info (left_ne_zero_of_mul hg)
  obtain ⟨hv,hb⟩ := factor_info (right_ne_zero_of_mul hg)
  have hl : (q.A ∪ J).card = I.card := by rw [card_union_of_disjoint hd,ht,h1]
  have hr : (q.B ∪ (q.pool \ J)).card = H.card := by rw [card_union_of_disjoint hb,hv,h2]
  have hm := q.preserve hJ hd hb
  have hw := q.cheaper hJ hd hl hnJ
  rw [← ht,← hv,factor_good _ _ hd,factor_good _ _ hb,← val_two]
  refine h.accepts _ (valid_pair.mpr ⟨by rwa [hl],by rwa [hr]⟩)
    (by simp [Boxes,hl,hr]) (.inr ⟨by simp [Weight,hm],.inr ⟨by simp [score,duplicate,hl,hr],?_⟩⟩)
  intro l
  simp only [duplicate,List.map_cons,List.map_nil,record,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.cons_append,hl]
  exact List.Lex.cons (List.Lex.rel hw)

theorem Counter.ordered (h : Counter P v M L) (hp : Alternating P) : L.IsChain Before := by
  induction L generalizing M with
  | nil => simp
  | cons I L ih =>
    cases L with
    | nil => simp
    | cons H L =>
      obtain ⟨Q,hQ⟩ := Counter.focus (L := [I,H]) (Q := []) (T := L)
        (P := P) (v := v) (M := M) (by simpa using h)
      obtain ⟨Q',hQ'⟩ := Counter.focus (L := H::L) (Q := [I]) (T := [])
        (P := P) (v := v) (M := M) (by simpa using h)
      exact List.isChain_cons_cons.mpr ⟨hQ.across hp,ih hQ'⟩

theorem straighten {alt : Bool} (hc : Cuts r alt P v)
    (hm : ∀ L, Standard r alt L → valAt P v L ∈ M) (hl : Valid L) : valAt P v L ∈ M := by
  by_contra hn
  obtain ⟨T,ht⟩ := counter hl hn
  apply ht.bad
  refine hm _ ⟨ht.legal,?_,List.isChain_iff_pairwise.mp (ht.ordered hc.alt)⟩
  intro I hi
  obtain ⟨N,hN⟩ := ht.single hi
  exact hN.good hc

end
end PhaseTwo.ManuscriptLate.Pf
