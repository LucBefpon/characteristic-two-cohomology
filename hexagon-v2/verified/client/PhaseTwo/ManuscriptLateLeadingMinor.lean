import PhaseTwo.ManuscriptLateColumnPositions

/-! # Proposition 12.1, the initial coefficient of a flag minor -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open CharTwo.ExtensionA204.ConcreteExamples Polynomial
variable {n r m : ℕ} {I H : Col n}

def columnDegree (I : Col n) : ℕ := ∑ a ∈ I, (n - position I a) * a.val

def columnLead (u : Letter n → ℕ → R) (I : Col n) : R := ∏ a ∈ I, u a (position I a)

theorem column_bound (h : Admissible I) : columnDegree I ≤ n * (n * (2*n)) := by
  calc
    _ ≤ ∑ _a ∈ I, n * (2*n) := sum_le_sum fun a _ => Nat.mul_le_mul
      (Nat.sub_le n _) a.isLt.le
    _ = I.card * (n * (2*n)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ h.bound

theorem order_sum (I : Col n) (g : Letter n → ℕ) :
    ∑ i : Fin I.card, g (I.orderEmbOfFin rfl i) = ∑ a ∈ I, g a := by
  rw [← sum_image (I.orderEmbOfFin rfl).injective.injOn,image_orderEmbOfFin_univ]

theorem order_prod (I : Col n) (g : Letter n → R) :
    ∏ i : Fin I.card, g (I.orderEmbOfFin rfl i) = ∏ a ∈ I, g a := by
  rw [← prod_image (I.orderEmbOfFin rfl).injective.injOn,image_orderEmbOfFin_univ]

namespace Frame

def input (u : Letter n → ℕ → R) (a : Letter n) (i : Fin n) := u a i.val

variable [CharP R 2]

theorem flag_lead (u : Letter n → ℕ → R) (hi : Admissible I) :
    Initial (minor (weighted (input u)) I (front n I.card)) (columnDegree I) (columnLead u I) := by
  let a := I.orderEmbOfFin rfl
  let b := Fin.castLE hi.bound
  have hu (i) : b i ≤ idx (a i) := by
    have hh := hi.position_le (orderEmbOfFin_mem I rfl i)
    rw [position_order] at hh
    exact hh
  have h := diagonal a b a.strictMono (Fin.strictMono_castLE hi.bound) (input u) hu
  have he : minor (weighted (input u)) I (front n I.card) =
      ((weighted (input u)).submatrix a b).det := by
    rw [← determinant _ a.injective (Fin.strictMono_castLE hi.bound).injective]
    rw [show univ.image a = I from image_orderEmbOfFin_univ _ _,front_image]
  have hw : columnDegree I = ∑ i, weight (a i) (b i) := by
    rw [columnDegree,← order_sum]
    apply sum_congr rfl
    intro i _
    rw [position_order]
    rfl
  have hc : columnLead u I = ∏ i, input u (a i) (b i) := by
    rw [columnLead,← order_prod]
    apply prod_congr rfl
    intro i _
    rw [position_order]
    rfl
  rwa [he,hw,hc]

end Frame

end
end PhaseTwo.ManuscriptLate.Minors
