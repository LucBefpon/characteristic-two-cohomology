import PhaseTwo.ManuscriptLatePfOrder

/-! # Proposition 12.1, allowable columns in a maximal counterexample -/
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

structure Cuts (r : ℕ) (isAlt : Bool) (P : Mat n R) (v : Letter n → R) : Prop
    extends MatrixRelations P v where
  rank : ∀ I : Col n, r < I.card → (extended P v).atSet I = 0
  alternating : isAlt = true → v = 0

structure Standard (r : ℕ) (alt : Bool) (L : Text n) : Prop where
  valid : Valid L
  allowed : ∀ I ∈ L, Admissible I ∧ I.card ≤ r ∧ (alt = true → Even I.card)
  ordered : L.Pairwise Before

variable {alt : Bool}

theorem score_ge (hi : I ∈ L) : 3 ^ I.card ≤ score (duplicate L) := by
  induction L with
  | nil => simp at hi
  | cons H L ih =>
    change 3 ^ I.card ≤ 3 ^ H.card + score (duplicate L)
    rcases List.mem_cons.mp hi with rfl|ht
    · exact Nat.le_add_right _ _
    exact (ih ht).trans (Nat.le_add_left _ _)

theorem Counter.tall (h : Counter P v M [I,H]) (hh : H.card ≤ I.card) :
    Target P v M I.card (I.card + H.card) (mass I + mass H) 1 := by
  rintro L hl he hw ⟨J,hj,hh'⟩
  rw [one_mul]
  refine h.accepts _ hl (by simp [Boxes] at he ⊢; exact he) (.inr ⟨?_,.inl ?_⟩)
  · rw [dup_weight,dup_weight,hw]
    simp [Weight]
  simpa only [score,duplicate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    using (larger_score hh hh').trans_le (score_ge hj)

variable [CharP R 2]

theorem MatrixRelations.long (h : MatrixRelations P v) (I : Col n) (hi : n < I.card) :
    (extended P v).atSet I = 0 := by
  obtain ⟨S,g,hg,hh⟩ := h.improve (I := I) (fun he => hi.not_ge he.bound)
  rw [hg]
  apply sum_eq_zero
  intro J hJ
  by_contra hne
  obtain ⟨I',hc,hlt,hg'⟩ := hh J hJ hne
  exact hne (hg'.trans (h.long I' (hc ▸ hi)))
termination_by mass (univ : Col n) - mass I
decreasing_by have := mass_le I'; omega

theorem MatrixRelations.full (h : MatrixRelations P v) : Cuts n false P v :=
  ⟨h,h.long,fun he => by contradiction⟩

theorem Counter.good (h : Counter P v M [I]) (hc : Cuts r alt P v) :
    Admissible I ∧ I.card ≤ r ∧ (alt = true → Even I.card) := by
  have hb := h.bad
  rw [val_one] at hb
  have hn : (extended P v).atSet I ≠ 0 := fun he => hb (he ▸ M.zero_mem)
  have hi : 0 < I.card := h.legal I (List.mem_singleton_self _)
  refine ⟨?_,le_of_not_gt (fun he => hn (hc.rank I he)),?_⟩
  · by_contra hh
    obtain ⟨S,g,hg,hg'⟩ := hc.improve hh
    apply hb
    rw [hg]
    refine M.sum_mem fun J hj => ?_
    by_cases hz : g J = 0
    · rw [hz]; exact M.zero_mem
    obtain ⟨I',he,hm,he'⟩ := hg' J hj hz
    rw [he',← val_one]
    refine h.accepts _ (valid_cons.mpr ⟨he ▸ hi,by simp [Valid]⟩)
      (by simp [Boxes,he]) (.inl ?_)
    rw [dup_weight,dup_weight]
    simp [Weight,hm]
  intro ha
  rcases Nat.even_or_odd I.card with he|ho
  · exact he
  apply False.elim
  apply hn
  rw [extended,hc.alternating ha,show line (0 : Letter n → R) = 0 from line_zero,zero_mul,
    add_zero,(vector_solves hc.alt).odd ho]

end
end PhaseTwo.ManuscriptLate.Pf
