import CharTwo.VertexMatrixConeCoordinates

/-! # Theorem 12.6, second scalar Pfaffian contraction

The sum is over pairs of hyperbolic planes. A decomposable
alternating form contributes zero. The cross term with an isotropic
decomposable form vanishes when the rows pair to zero against its
second vector.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

abbrev Slot (n : ℕ) := Fin n × Bool
abbrev e (i : Fin n) : Slot n := (i,false)
abbrev f (i : Fin n) : Slot n := (i,true)
abbrev Form (n : ℕ) (R : Type) := Slot n → Slot n → R

def polar (x y : Slot n → R) : R :=
  ∑ i, (x (e i) * y (f i) + x (f i) * y (e i))

def wedge (x y : Slot n → R) : Form n R :=
  fun a b => x a * y b + x b * y a

def term (P : Form n R) (i j : Fin n) : R :=
  P (e i) (f i) * P (e j) (f j) + P (e i) (e j) * P (f i) (f j) +
    P (e i) (f j) * P (f i) (e j)

def contraction (P : Form n R) : R :=
  ∑ i, ∑ j, if i < j then term P i j else 0

theorem contraction_map (p : R →+* S) (P : Form n R) :
    p (contraction P) = contraction fun a b => p (P a b) := by
  simp only [contraction,term,map_sum,apply_ite p,map_zero,map_add,map_mul]

structure Alternating (P : Form n R) : Prop where
  symm : ∀ a b, P a b = P b a
  diag : ∀ a, P a a = 0

private theorem across (F : Fin n → Fin n → R) (hd : ∀ i, F i i = 0) :
    (∑ i, ∑ j, if i < j then F i j + F j i else 0) = ∑ i, ∑ j, F i j := by
  let X (i j : Fin n) := if i < j then F i j else 0
  let Y (i j : Fin n) := if j < i then F i j else 0
  have h (i j : Fin n) : (if i < j then F i j + F j i else 0) = X i j + Y j i := by
    unfold X Y
    split <;> simp
  have hh (i j : Fin n) : X i j + Y i j = F i j := by
    unfold X Y
    rcases lt_trichotomy i j with hl|rfl|hl
    · rw [ite_eq_left hl,ite_eq_right hl.not_gt,add_zero]
    · simp [hd]
    rw [ite_eq_right hl.not_gt,ite_eq_left hl,zero_add]
  simp only [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => Y j i)]
  simp only [← Finset.sum_add_distrib,hh]

private def cross (P : Form n R) (x y : Slot n → R) (i j : Fin n) : R :=
  P (e i) (f i) * (x (e j) * y (f j) + x (f j) * y (e j)) +
  (x (f i) * (P (e i) (e j) * y (f j) + P (e i) (f j) * y (e j)) +
   x (e i) * (P (f i) (e j) * y (f j) + P (f i) (f j) * y (e j)))

variable [CharP K 2]

private theorem wedge_term (x y : Slot n → K) (i j : Fin n) :
    term (wedge x y) i j = 0 := by
  calc
    _ = (2:K) * (x (e i) * x (e j) * y (f i) * y (f j) +
      x (e i) * x (f j) * y (f i) * y (e j) +
      x (f i) * x (e j) * y (e i) * y (f j) +
      x (f i) * x (f j) * y (e i) * y (e j) +
      x (e i) * x (f i) * y (e j) * y (f j) +
      x (e j) * x (f j) * y (e i) * y (f i)) := by unfold term wedge; ring
    _ = 0 := by rw [CharTwo.two_eq_zero,zero_mul]

private theorem cross_diag {P : Form n K} (h : Alternating P) (x y : Slot n → K)
    (i : Fin n) : cross P x y i i = 0 := by
  unfold cross
  rw [h.diag,h.diag,h.symm (f i) (e i)]
  convert CharTwo.add_self_eq_zero (P (e i) (f i) * (x (e i) * y (f i) + x (f i) * y (e i))) using 1
  ring

omit [CharP K 2] in
private theorem expand {P : Form n K} (h : Alternating P) (x y : Slot n → K)
    (c : K) (i j : Fin n) :
    term (c • P + wedge x y) i j = c^2 * term P i j + term (wedge x y) i j +
      c * (cross P x y i j + cross P x y j i) := by
  simp only [term,Pi.add_apply,Pi.smul_apply,smul_eq_mul,wedge,cross]
  rw [h.symm (e j) (e i),h.symm (e j) (f i),h.symm (f j) (e i),h.symm (f j) (f i)]
  ring

theorem contraction_add {P : Form n K} (h : Alternating P) (x y : Slot n → K)
    (c : K) (hp : polar x y = 0) (hr : ∀ a, polar (P a) y = 0) :
    contraction (c • P + wedge x y) = c^2 * contraction P := by
  have hx : ∑ i, ∑ j, cross P x y i j = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [cross,Finset.sum_add_distrib,← Finset.mul_sum]
    unfold polar at hp hr
    simp only [Finset.sum_add_distrib] at hp hr
    rw [hp,hr,hr]
    simp
  have he (i j : Fin n) :
      (if i < j then term (c • P + wedge x y) i j else 0) =
        c^2 * (if i < j then term P i j else 0) +
        c * (if i < j then cross P x y i j + cross P x y j i else 0) := by
    split <;> simp [expand h,wedge_term]
  simp only [contraction,he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [across _ (cross_diag h x y),hx,mul_zero,add_zero]

end
end PhaseTwo.ManuscriptLate.Orthogonal
