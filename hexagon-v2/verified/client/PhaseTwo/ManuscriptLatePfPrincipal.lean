import PhaseTwo.ManuscriptLatePfSpan
import PhaseTwo.ManuscriptLateSymmetricDomain

/-! # Proposition 12.1, the principal minors in characteristic two

Two Laplace expansions cancel in transposed pairs away from the
diagonal. This gives the same recursion as the extended Pfaffian.
-/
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

theorem sum_diag (S : Finset α) (u : α → α → R) (h : ∀ i j, u i j = u j i) :
    (∑ i ∈ S, ∑ j ∈ S, u i j) = ∑ i ∈ S, u i i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    simp only [sum_insert hi,sum_add_distrib,ih]
    have he : ∑ j ∈ S, u j i = ∑ j ∈ S, u i j := sum_congr rfl fun j _ => h j i
    rw [he,add_assoc,← add_assoc (∑ j ∈ S, u i j),CharTwo.add_self_eq_zero,zero_add]

theorem principal_step (hs : Z.transpose = Z) {i : Letter n} (hi : i ∉ I) :
    minor Z (insert i I) (insert i I) =
      Z i i * minor Z I I + ∑ j ∈ I, Z i j ^ 2 * minor Z (I.erase j) (I.erase j) := by
  rw [minor_insert _ _ _ hi,sum_insert hi,erase_insert hi]
  congr 1
  let u := fun j k => Z i j * (Z k i * minor Z (I.erase k) (I.erase j))
  have h (j k) : u j k = u k j := by
    have he (a b) : Z a b = Z b a := (congrArg (fun Y => Y b a) hs)
    unfold u
    rw [he k i,he j i,Minors.symmetric Z hs (I.erase j)]
    ring
  refine Eq.trans (b := ∑ j ∈ I, ∑ k ∈ I, u j k) ?_ ?_
  · refine sum_congr rfl fun j hj => ?_
    have hn : i ≠ j := fun h => hi (h ▸ hj)
    rw [erase_insert_of_ne hn,minor_append _ _ _ (fun h => hi (mem_of_mem_erase h)),mul_sum]
  rw [sum_diag _ _ h]
  refine sum_congr rfl fun j _ => ?_
  have he : Z j i = Z i j := congrArg (fun Y => Y i j) hs
  unfold u
  rw [he,pow_two,mul_assoc]

def pointP (Z : Mat n R) : Mat n R := Matrix.of fun i j => Z i j ^ 2 + Z i i * Z j j

def pointV (Z : Mat n R) (alt : Bool) : Letter n → R := if alt then 0 else Z.diag

theorem point_alt (hs : Z.transpose = Z) : Alternating (pointP Z) := by
  constructor
  · intro i j
    have he : Z j i = Z i j := congrArg (fun Y => Y i j) hs
    simp only [pointP,Matrix.of_apply,he,mul_comm (Z i i)]
  intro i
  simp [pointP,pow_two,CharTwo.add_self_eq_zero]

theorem point_lower (hs : Z.transpose = Z) (i : Letter n) :
    lower i (extended (pointP Z) Z.diag) =
      C (Z i i) * extended (pointP Z) Z.diag +
        line (fun j => Z i j ^ 2) * extended (pointP Z) Z.diag := by
  have hl : line (pointP Z i) = line (fun j => Z i j ^ 2) + C (Z i i) * line Z.diag := by
    rw [line_mul,line_add]
    rfl
  have hz : line Z.diag * (C (Z i i) * line Z.diag * vector (pointP Z)) = 0 := by
    rw [← mul_assoc,mul_left_comm _ (C _),line_square,mul_zero,zero_mul]
  rw [extended,lower_add,lower_line,(vector_solves (point_alt hs)) i,hl,add_mul,
    mul_add (line Z.diag),hz,add_zero,Matrix.diag_apply]
  ring

theorem principal (hs : Z.transpose = Z) (I : Col n) :
    (extended (pointP Z) Z.diag).atSet I = minor Z I I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp [extended,plus,vector_empty,laplace,minor_empty]
    have he := congrArg (fun X => X.atSet (I.erase i)) (point_lower hs i)
    rw [lower_apply,ite_eq_right (notMem_erase _ _),plus,C_mul,laplace] at he
    rw [← insert_erase hi,he,principal_step hs (notMem_erase _ _),ih _ (erase_ssubset hi)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset hi))]

end
end PhaseTwo.ManuscriptLate.Pf
