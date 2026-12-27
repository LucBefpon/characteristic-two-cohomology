import PhaseTwo.ManuscriptLinearRecover
import PhaseTwo.ManuscriptLinearFamily

/-! # Section 12, leading coefficients for a polynomial triangular frame -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


open MvPolynomial

variable (K)
def basisMatrix (n : ℕ) : Sq n (Family n K) :=
  (Frame.weighted (Frame.input (letters K))).submatrix f id

def scale (n : ℕ) : Fin n → Family n K := dimWeight (fun _ => 1) (n/2)
def test (n : ℕ) := family (basisMatrix K n) (scale K n)

theorem test_square (n : ℕ) : test K n * test K n = 0 := by
  apply family_square
  intro i hi
  simp [scale,dimWeight,not_lt.mpr hi]

variable [CharP K 2]

theorem initial_frame (I : Sets n) :
    Initial (minor (basisMatrix K n) I (front n I.card))
      (columnDegree (I.image f)) (monomial (mark (I.image f)) 1) := by
  have hi := Frame.flag_lead (letters K) (single_good I)
  rw [card_image_of_injective _ finj] at hi
  unfold columnLead letters at hi
  rw [← monomial_sum_one] at hi
  have hm := renumber (Frame.weighted (Frame.input (letters K)))
    f id finj Function.injective_id I (front n I.card)
  rw [image_id] at hm
  rw [basisMatrix,← hm]
  exact hi

theorem initial_det (n : ℕ) : Initial (basisMatrix K n).det
    (columnDegree (topCol n)) (monomial (mark (topCol n)) 1) := by
  have hh := initial_frame K (univ : Sets n)
  have he : front n n = univ := by ext i; simp [mem_front]
  rw [card_univ,Fintype.card_fin,he,whole] at hh
  exact hh

theorem basis_det (n : ℕ) : (basisMatrix K n).det ≠ 0 := by
  intro h
  have hi := initial_det K n
  rw [h] at hi
  have hc := congrArg (fun p : Coordinates n K => p.coeff (mark (topCol n))) hi.of_zero
  simp at hc

omit [CharP K 2] in
theorem initial_power {p : Family n K} {m : ℕ} {c : Exponent n}
    (h : Initial p m (monomial c 1)) (d : ℕ) :
    Initial (p^d) (d*m) (monomial (d • c) 1) := by
  induction d with
  | zero => simpa using (Initial.one (R := Coordinates n K))
  | succ d ih =>
    have hi := ih.mul h
    rw [monomial_mul_monomial,one_mul] at hi
    rwa [pow_succ,Nat.succ_mul,succ_nsmul]

theorem lead (I J : Sets n) (hi : I.card = J.card) (hb : I.card ≤ n/2) :
    Initial (expansion (basisMatrix K n) (scale K n) I J)
      (tileDegree (I.image f) (Jᶜ.image f))
      (monomial (mark (I.image f) + mark (Jᶜ.image f)) 1) := by
  have ht : I.card ≤ n := hb.trans (Nat.div_le_self _ _)
  unfold expansion
  refine Initial.selected (mem_univ (front n I.card)) ?_ ?_
  · have hs := dim_front (R := Coordinates n K) (fun _ => 1) ht hb
    rw [prod_const_one] at hs
    have h := (initial_frame K I).mul (hs.mul (initial_frame K Jᶜ))
    rw [one_mul,monomial_mul_monomial,one_mul] at h
    rw [rev_comp ht,tileDegree,card_image_of_injective _ finj,
      show n-I.card = Jᶜ.card by rw [card_compl,Fintype.card_fin,hi]]
    exact h
  intro A _ hn
  by_cases he : A.card = I.card
  case neg => rw [minor_wrong _ _ _ (Ne.symm he),zero_mul]; exact Initial.zero _
  have he' := card_image_of_injective I (finj (n := n))
  rw [mul_left_comm]
  exact (dim_initial (R := Coordinates n K) (fun _ => 1) (n/2) A).shift _
    (degree_separation (single_good I) (single_good Jᶜ) (he.trans he'.symm) (by rwa [he']))

end
end PhaseTwo.ManuscriptLate.LinearCone
