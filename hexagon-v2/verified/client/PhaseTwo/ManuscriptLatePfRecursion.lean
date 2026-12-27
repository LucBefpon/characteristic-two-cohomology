import PhaseTwo.ManuscriptLatePfScalar

/-! # Identification with the public recursive characteristic-two Pfaffian -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Matrix α α R} {W : Grass α R}

theorem Solves.recursive (h : Solves P W) (h0 : W.atSet ∅ = 1)
    (g : Fin (2*n) → α) (hg : Function.Injective g) :
    W.atSet (univ.image g) = pfaffian (P.submatrix g g) := by
  induction n with
  | zero =>
    have he : univ.image g = ∅ := by simp
    rw [he,h0,pfaffian]
  | succ n ih =>
    let a : Fin (2*n+1) → α := fun i => g i.succ
    have ha : Function.Injective a := hg.comp (Fin.succ_injective _)
    have hu : univ.image g = insert (g 0) (univ.image a) := by
      have hi : (univ : Finset (Fin (2*(n+1)))) = insert 0 (univ.image Fin.succ) := by
        rw [Fin.image_succ_univ,compl_singleton,insert_erase (mem_univ _)]
      rw [hi,image_insert,image_image]
      rfl
    have hx : g 0 ∉ univ.image a := by
      intro he
      obtain ⟨i,_,hi⟩ := mem_image.mp he
      exact Fin.succ_ne_zero i (hg hi)
    rw [hu,h.expand _ hx,sum_image ha.injOn,pfaffian]
    refine sum_congr rfl fun j _ => ?_
    have hd : (univ.image a).erase (a j) = univ.image (a ∘ j.succAbove) := by
      rw [← image_erase ha,← compl_singleton,← Fin.image_succAbove_univ,image_image]
    rw [hd,ih _ (ha.comp Fin.succAbove_right_injective)]
    rfl

theorem recursive [CharP R 2] {P : Mat n R} (h : Alternating P) :
    pfaffian P = (vector P).atSet univ := by
  have he := (vector_solves h).recursive (n := n) (vector_empty P) id Function.injective_id
  rw [image_id] at he
  exact he.symm

theorem generic (K : Type) [Field K] (n : ℕ) : Alternating (spGenP K n) := by
  constructor
  · intro i j
    simp only [spGenP,Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  intro i
  simp [spGenP]

omit [DecidableEq α] in
theorem Alternating.map (h : Alternating P) (φ : R →+* S) : Alternating (P.map φ) := by
  constructor
  · intro i j
    rw [Matrix.map_apply,Matrix.map_apply,h.symm]
  intro i
  rw [Matrix.map_apply,h.diag,map_zero]

end
end PhaseTwo.ManuscriptLate.Pf
