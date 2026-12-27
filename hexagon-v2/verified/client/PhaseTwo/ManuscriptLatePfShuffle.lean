import PhaseTwo.ManuscriptLatePfShuffling

/-! # Proposition 12.1, the exchange identity at a row violation -/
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
variable [CharP R 2]

def shuffleFactor (P : Mat n R) (v : Letter n → R) (A : Col n) (j : ℕ) (I : Col n) : R :=
  (slice j (cut A (extended P v))).atSet I

theorem shuffle (h : Alternating P) (j k : ℕ) (hu : m < U.card)
    (hz : Target P v M m (U.card + A.card + B.card) (mass U + mass A + mass B) z) :
    z * (∑ J ∈ U.powerset,
      shuffleFactor P v A j J * shuffleFactor P v B k (U \ J)) ∈ M := by
  have hx (b c : Bool) :
      z * (slice j (cut A (bundle P v b)) * slice k (cut B (bundle P v c))).atSet U ∈ M := by
    have hh := shuffle_fixed (D := ∅) (A := A) (B := B) (z := z) (M := M) (v := v)
      h b c j k hu (by simpa [show mass (∅ : Col n) = 0 by simp [mass]] using hz)
    rwa [rows_empty,one_mul] at hh
  change z * (slice j (cut A (extended P v)) * slice k (cut B (extended P v))).atSet U ∈ M
  rw [show extended P v = bundle P v false + bundle P v true from rfl,cut_add,cut_add,
    slice_add,slice_add,add_mul,mul_add,mul_add,plus,plus,plus,mul_add,mul_add,mul_add]
  exact M.add_mem (M.add_mem (hx false false) (hx false true))
    (M.add_mem (hx true false) (hx true true))

omit [CharP R 2] in
theorem factor_good (P : Mat n R) (v : Letter n → R) (h : Disjoint A I) :
    shuffleFactor P v A I.card I = (extended P v).atSet (A ∪ I) := by
  rw [shuffleFactor,slice_apply,ite_eq_left rfl,cut_apply,ite_eq_left h]

omit [CharP R 2] in
theorem factor_info {j : ℕ} (h : shuffleFactor P v A j I ≠ 0) :
    I.card = j ∧ Disjoint A I := by
  rw [shuffleFactor,slice_apply,cut_apply] at h
  split_ifs at h <;> first | exact ⟨by assumption,by assumption⟩ | contradiction

end
end PhaseTwo.ManuscriptLate.Pf
