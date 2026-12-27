import PhaseTwo.ManuscriptLatePfShift

/-! # Proposition 12.1, coefficient comparison with the polynomial in the paper -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}

theorem line_single (a : α) (t : R) (X : Grass α R) (s : Finset α) (ha : a ∈ s) :
    (line (Pi.single a t)*X).atSet s = t * X.atSet (s.erase a) := by
  rw [laplace]
  simp [Pi.single_apply,ite_mul,ha]

theorem pairs_compl (A : Finset (Fin n)) : pairs Aᶜ = (pairs A)ᶜ := by ext; simp

theorem jsum_at (t : R) (A : Finset (Fin n)) (X : Grass (Letter n) R) :
    ((∏ k ∈ A, jsum t k)*X).atSet univ = t ^ A.card * X.atSet (pairs Aᶜ) := by
  induction A using Finset.induction_on generalizing X with
  | empty => simp [pairs]
  | insert i A hi ih =>
    have he : e i ∈ pairs Aᶜ := by simp [idx_e,hi]
    have hf : f i ∈ (pairs Aᶜ).erase (e i) := by simp [idx_f,hi,(e_ne_f i i).symm]
    rw [prod_insert hi,mul_comm (jsum t i),mul_assoc,ih,jsum,Grass.pair,mul_assoc,
      line_single _ _ _ _ he,line_single _ _ _ _ hf,one_mul,card_insert_of_notMem hi,pow_succ,
      mul_assoc,pairs_compl,pairs_compl,pairs_insert,compl_insert,compl_insert,erase_right_comm]

variable [CharP R 2]

theorem pf_polynomial (h : Alternating P) :
    spPfaffPoly n P =
      ∑ A : Finset (Fin n), Polynomial.C ((vector P).atSet (pairs A)) *
        Polynomial.X ^ (n-A.card) := by
  rw [spPfaffPoly,recursive (jalt _ (h.map Polynomial.C)),shifted (h.map Polynomial.C),
    prod_one_add,sum_mul,Grass.sum]
  refine sum_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) (by simp) (by simp)
    (by simp) (by simp) ?_
  intro A _
  rw [jsum_at,← vector_map h,card_compl,Fintype.card_fin,mul_comm]
  have hh := card_le_univ A
  rw [Fintype.card_fin] at hh
  rw [Nat.sub_sub_self hh]

theorem pf_coeff (h : Alternating P) (hr : r ≤ n) :
    (spPfaffPoly n P).coeff (n-r) = scalar P r := by
  rw [pf_polynomial h,Polynomial.finsetSum_coeff,scalar,subset_filter,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  have hh := card_le_univ A
  rw [Fintype.card_fin] at hh
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | omega

theorem generic_coeff [CharP K 2] (hr : r ≤ n) :
    spPfaffCoeff K n r = scalar (spGenP K n) r :=
  pf_coeff (generic K n) hr

theorem scalar_map (h : Alternating P) [CharP S 2] (φ : R →+* S) (r : ℕ) :
    φ (scalar P r) = scalar (P.map φ) r := by
  simp only [scalar,map_sum,vector_map h]

end
end PhaseTwo.ManuscriptLate.Pf
