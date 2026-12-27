import PhaseTwo.ManuscriptLateLeadingMinor

/-! # Proposition 12.1, the lowest coefficient in the Cauchy–Binet sum

The gap in the diagonal weights is larger than the total contribution
of any two admissible columns. The first available column set therefore
supplies the only summand at the indicated degree.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open CharTwo.ExtensionA204.ConcreteExamples Polynomial
variable {n r m : ℕ} {I H : Col n}

def gap (n : ℕ) := n * (n * (2*n)) + n * (n * (2*n)) + 1

def shapeDegree (n m : ℕ) := gap n * ∑ j ∈ front n m, j.val

def tileDegree (I H : Col n) :=
  columnDegree I + (shapeDegree n I.card + columnDegree H)

def tileLead (u : Letter n → ℕ → R) (v : ℕ → R) (I H : Col n) :=
  columnLead u I * ((∏ j ∈ range I.card, v j) * columnLead u H)

def dimWeight (v : ℕ → R) (r : ℕ) (j : Fin n) : Polynomial R :=
  X^(gap n*j.val) * C (if j.val < r then v j.val else 0)

def frameGram (u : Letter n → ℕ → R) (v : ℕ → R) (r : ℕ) :=
  gram (Frame.weighted (Frame.input u)) (dimWeight v r)

theorem dim_initial (v : ℕ → R) (r : ℕ) (J : Finset (Fin n)) :
    Initial (∏ j ∈ J, dimWeight v r j) (gap n * ∑ j ∈ J, j.val)
      (∏ j ∈ J, if j.val < r then v j.val else 0) := by
  rw [mul_sum]
  exact Initial.prod fun j _ => Initial.pure _ _

theorem dim_front (v : ℕ → R) (hm : m ≤ n) (hr : m ≤ r) :
    Initial (∏ j ∈ front n m, dimWeight v r j) (shapeDegree n m) (∏ j ∈ range m, v j) := by
  have he : ∏ j ∈ front n m, (if j.val < r then v j.val else 0) = ∏ j ∈ range m, v j := by
    rw [← front_val hm,prod_image Fin.val_injective.injOn]
    exact prod_congr rfl fun _ hj => ite_eq_left ((mem_front.mp hj).trans_le hr)
  rw [← he]
  exact dim_initial v r _

theorem degree_separation {J : Finset (Fin n)} (hi : Admissible I) (hh : Admissible H)
    (hc : J.card = I.card) (hne : J ≠ front n I.card) :
    tileDegree I H < gap n * ∑ k ∈ J, k.val := by
  have hm := Nat.mul_le_mul_left (gap n) (front_min hi.bound hc hne)
  rw [Nat.mul_succ] at hm
  have hlt : columnDegree I + columnDegree H < gap n := by
    have := column_bound hi
    have := column_bound hh
    unfold gap
    omega
  unfold tileDegree shapeDegree
  omega

variable [CharP R 2]

theorem gram_initial (u : Letter n → ℕ → R) (v : ℕ → R) (hi : Admissible I) (hh : Admissible H)
    (hc : I.card = H.card) (hr : I.card ≤ r) :
    Initial (minor (frameGram u v r) I H) (tileDegree I H) (tileLead u v I H) := by
  rw [frameGram,gram_minor]
  refine Initial.selected (mem_univ (front n I.card)) ?_ ?_
  · have h' := Frame.flag_lead u hh
    rw [← hc] at h'
    exact (Frame.flag_lead u hi).mul ((dim_front v hi.bound hr).mul h')
  intro J _ hne
  by_cases hj : J.card = I.card
  case neg => rw [minor_wrong _ _ _ (Ne.symm hj),zero_mul]; exact Initial.zero _
  rw [mul_left_comm]
  exact (dim_initial v r J).shift _ (degree_separation hi hh hj hne)

theorem frame_equations (u : Letter n → ℕ → R) (v : ℕ → R) (r : ℕ)
    (he : ∀ i : Fin n, u (e i) i.val = 1) :
    (frameGram u v r).transpose = frameGram u v r ∧
      frameGram u v r * sympJ (Polynomial R) n * frameGram u v r = 0 ∧ Cut r (frameGram u v r) := by
  refine ⟨gram_transpose _ _,gram_isotropic _ _ (Frame.weighted_isotropic _ he),
    gram_cut _ _ ?_⟩
  intro j hj
  simp [dimWeight,hj.not_gt]

end
end PhaseTwo.ManuscriptLate.Minors
