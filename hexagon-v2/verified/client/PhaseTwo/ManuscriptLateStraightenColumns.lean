import PhaseTwo.ManuscriptLateStraighten
import PhaseTwo.ManuscriptLateTableauFault

/-! # Proposition 12.1, admissibility and ordering by height -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
variable {Z : Matrix (Letter n) (Letter n) R} {P : AddSubgroup R} {w : Word n}

@[simp] theorem value_one : value Z [(I,H)] = minor Z I H := by simp [value]
@[simp] theorem value_two : value Z [(I,H),(J,L)] = minor Z I H * minor Z J L := by simp [value]

theorem single_bad (h : Worst Z P [(I,H)]) : minor Z I H ∉ P :=
  fun he => h.bad (by rwa [value_one])

theorem bound (h : Worst Z P [(I,H)]) (hr : Cut r Z) : I.card ≤ r := by
  by_contra! hn
  exact single_bad h (by rw [hr _ _ hn]; exact P.zero_mem)

theorem heights (h : Worst Z P [(I,H),(J,L)]) : J.card ≤ I.card := by
  by_contra! hn
  have hJ : J.card ≤ 2*n := by simpa using card_le_univ J
  have hb : Better [(I,H),(J,L)] [(J,L),(I,H)] := by
    refine .inr ⟨by simp [content,add_comm],.inr ⟨by simp [score,add_comm],fun l => ?_⟩⟩
    change (2*n-J.card) :: _ < (2*n-I.card) :: _
    exact List.Lex.rel (show 2*n-J.card < 2*n-I.card by omega)
  have ht := h.accepts _ (double_legal.mpr h.two.symm) (by simp [degree,add_comm]) hb
  exact h.bad (by simpa only [value_two,mul_comm] using ht)

theorem force {δ : Type} [DecidableEq δ] {S : Finset δ} {a : δ} {g : δ → R}
    (ha : a ∈ S) (hs : ∑ b ∈ S, g b ∈ P)
    (h : ∀ b ∈ S, b ≠ a → g b ≠ 0 → g b ∈ P) : g a ∈ P := by
  have ht : ∑ b ∈ S.erase a, g b ∈ P := P.sum_mem fun b hb => by
    obtain ⟨he,hm⟩ := mem_erase.mp hb
    by_cases hn : g b = 0
    · rw [hn]; exact P.zero_mem
    exact h b hm he hn
  rw [← sum_erase_add _ _ ha] at hs
  exact (P.add_mem_cancel_left ht).mp hs

variable [CharP R 2]

theorem column_good (h : Worst Z P [(I,H)]) (hs : Z.transpose = Z)
    (hz : Z.transpose * sympJ R n * Z = 0) : Admissible I ∧ Admissible H := by
  obtain ⟨hi,hc⟩ : 0 < I.card ∧ I.card = H.card := h.one
  constructor
  · by_contra hn
    obtain ⟨S,g,hg,hh⟩ := improve Z hz hn hc
    apply single_bad h
    rw [hg]
    apply P.sum_mem
    intro a ha
    by_cases he : g a = 0
    · rw [he]; exact P.zero_mem
    obtain ⟨I',hc',hm,he'⟩ := hh a ha he
    rw [he',← value_one]
    exact h.accepts [(I',H)] (single_legal.mpr ⟨hc' ▸ hi,hc'.trans hc⟩)
      (by simp [degree,hc']) (.inl (by simp [content,hm]))
  by_contra hn
  obtain ⟨S,g,hg,hh⟩ := improve Z hz hn hc.symm
  apply single_bad h
  rw [symmetric Z hs,hg]
  apply P.sum_mem
  intro a ha
  by_cases he : g a = 0
  · rw [he]; exact P.zero_mem
  obtain ⟨H',hc',hm,he'⟩ := hh a ha he
  rw [he',symmetric Z hs,← value_one]
  exact h.accepts [(I,H')] (single_legal.mpr ⟨hi,hc.trans hc'.symm⟩)
    rfl (.inl (by simp [content,hm]))

theorem Worst.good (h : Worst Z P w) (hs : Z.transpose = Z)
    (hz : Z.transpose * sympJ R n * Z = 0) (hr : Cut r Z) :
    ∀ I ∈ columns w, Admissible I ∧ I.card ≤ r := by
  intro I hI
  obtain ⟨⟨A,B⟩,hm,he⟩ := List.mem_flatMap.mp hI
  obtain ⟨Q,hQ⟩ := h.single hm
  have ha := column_good hQ hs hz
  have hb := bound hQ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨ha.1,hb⟩
  exact ⟨ha.2,hQ.one.2 ▸ hb⟩

end
end PhaseTwo.ManuscriptLate.Minors
