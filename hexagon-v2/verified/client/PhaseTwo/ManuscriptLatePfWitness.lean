import PhaseTwo.ManuscriptLatePfPoint

/-! # Proposition 12.1, the principal minors on the ordinary test family -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Z : Mat n R} {I H : Col n} [CharP R 2]

theorem scalar_vanish [IsReduced R] (h : Alternating P) (hp : P * sympJ R n * P = 0)
    (j : ℕ) (hj : 1 ≤ j) : scalar P j = 0 := by
  have he : ((j+j).choose j : R) = 0 := by
    cases j with
    | zero => omega
    | succ j =>
      rw [show j.succ + j.succ = (j+j+1)+1 by omega,Nat.choose_succ_succ,
        ← Nat.choose_symm (show j ≤ j+j+1 by omega),show j+j+1-j = j+1 by omega,
        Nat.cast_add,CharTwo.add_self_eq_zero]
  apply IsNilpotent.eq_zero
  exact ⟨2,by rw [pow_two,scalar_mul h hp,he,zero_mul]⟩

theorem point_entry (hs : Z.transpose = Z) (alt : Bool)
    (he : alt = true → Even I.card) :
    (extended (pointP Z) (pointV Z alt)).atSet I = minor Z I I := by
  cases alt
  · exact principal hs I
  have hx : pointV Z true = 0 := rfl
  rw [hx,← principal hs,extended,extended,plus,plus,even_zero (point_alt hs) _ _ (he rfl),
    even_zero (point_alt hs) _ _ (he rfl)]

theorem point_cuts [IsReduced R] (hs : Z.transpose = Z) (hz : Z * sympJ R n * Z = 0)
    (hr : Cut r Z) (alt : Bool) :
    Cuts r alt (pointP Z) (pointV Z alt) := by
  have ha := point_alt hs
  have hp := point_matrix hs hz
  refine ⟨⟨ha,?_,hp,fun j hj _ => scalar_vanish ha hp j hj⟩,?_,?_⟩
  · cases alt
    · exact point_vector hs hz
    exact Matrix.mulVec_zero _
  · intro I hi
    by_cases he : alt = true → Even I.card
    · exact (point_entry hs alt he).trans (hr _ _ hi)
    push Not at he
    obtain ⟨ha',hh⟩ := he
    rw [ha',pointV,ite_eq_left rfl,extended,show line (0 : Letter n → R) = 0 from line_zero,zero_mul,
      add_zero,(vector_solves ha).odd hh]
  exact fun h => by rw [h]; rfl

theorem word_entry (hs : Z.transpose = Z) (alt : Bool) (L : Text n)
    (he : ∀ I ∈ L, alt = true → Even I.card) :
    valAt (pointP Z) (pointV Z alt) L = value Z (duplicate L) := by
  induction L with
  | nil => rfl
  | cons I L ih =>
    rw [val_cons,point_entry hs alt (he I List.mem_cons_self),
      ih (fun J hj => he J (List.mem_cons_of_mem _ hj))]
    rfl

end
end PhaseTwo.ManuscriptLate.Pf
