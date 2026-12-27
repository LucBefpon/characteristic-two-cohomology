import PhaseTwo.ManuscriptLatePfBundle

/-! # Proposition 12.1, the larger columns in a straightening identity -/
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

abbrev Text (n : ℕ) := List (Col n)
def Boxes (L : Text n) : ℕ := (L.map card).sum
def Weight (L : Text n) : ℕ := (L.map mass).sum
def Valid (L : Text n) : Prop := ∀ I ∈ L, 0 < I.card
def Tall (m : ℕ) (L : Text n) : Prop := ∃ I ∈ L, m < I.card
def valAt (P : Mat n R) (v : Letter n → R) (L : Text n) : R :=
  (L.map (fun I => (extended P v).atSet I)).prod

def Target (P : Mat n R) (v : Letter n → R) (M : AddSubgroup R) (m d w : ℕ) (z : R) : Prop :=
  ∀ L : Text n, Valid L → Boxes L = d → Weight L = w → Tall m L → z * valAt P v L ∈ M

def wt (i : Letter n) : ℕ := (2*n+1) ^ (idx i).val

theorem mass_insert {i : Letter n} (hi : i ∉ I) : mass (insert i I) = wt i + mass I :=
  sum_insert hi

theorem mass_erase {i : Letter n} (hi : i ∈ I) : wt i + mass (I.erase i) = mass I := by
  rw [← mass_insert (notMem_erase _ _),insert_erase hi]

@[simp] theorem wt_singleton (i : Letter n) : mass {i} = wt i := sum_singleton _ _
@[simp] theorem valid_cons {L : Text n} : Valid (I::L) ↔ 0 < I.card ∧ Valid L := by
  simp [Valid]
@[simp] theorem val_cons (P : Mat n R) (v : Letter n → R) (I : Col n) (L : Text n) :
    valAt P v (I::L) = (extended P v).atSet I * valAt P v L := rfl

theorem Target.zero : Target P v M m d w 0 := by
  intro L _ _ _ _
  rw [zero_mul]
  exact M.zero_mem

theorem Target.prefix (h : Target P v M m d w z)
    {d' w' : ℕ} (hi : 0 < I.card) (hd : I.card + d' = d) (hw : mass I + w' = w) :
    Target P v M m d' w' (z * (extended P v).atSet I) := by
  intro L hl he hf ht
  obtain ⟨J,hj,hj'⟩ := ht
  rw [mul_assoc,← val_cons]
  exact h _ (valid_cons.mpr ⟨hi,hl⟩)
    ((congrArg (I.card + ·) he).trans hd) ((congrArg (mass I + ·) hf).trans hw)
    ⟨J,List.mem_cons_of_mem _ hj,hj'⟩

variable [CharP R 2]

theorem Target.linear (h : Target P v M m d w z) (hp : Alternating P)
    (b : Bool) (i : Letter n) {d' w' : ℕ} (hd : 1 + d' = d) (hw : wt i + w' = w) :
    Target P v M m d' w' (z * if b then v i else 0) := by
  cases b
  · simp only [Bool.false_eq_true,ite_false,mul_zero]
    exact Target.zero
  simpa only [ite_true,one_extended hp] using h.prefix (I := {i}) (d' := d') (w' := w')
    (by simp) (by rwa [card_singleton]) (by rwa [wt_singleton])

theorem Target.quad (h : Target P v M m d w z) (hp : Alternating P)
    (i j : Letter n) {d' w' : ℕ} (hd : 2 + d' = d) (hw : wt i + wt j + w' = w) :
    Target P v M m d' w' (z * P i j) := by
  by_cases he : i = j
  · rw [he,hp.diag,mul_zero]; exact Target.zero
  rw [← two_extended hp v he]
  exact h.prefix (by rw [card_pair he]; decide) (by rwa [card_pair he])
    (by rwa [mass_insert (by simpa using he),wt_singleton])

end
end PhaseTwo.ManuscriptLate.Pf
