import PhaseTwo.ManuscriptLateSpinFrame

/-! # Corollary 12.4, scalar term in the restricted square of a bivector

The creation operators precede the annihilation operators. Thus the
scalar contribution from the even-dimensional space is the contraction
of the two diagonal alternating blocks. In odd dimension the terms
involving the radical vector add q(v).
-/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite

def scalar (P : Mat n R) :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then P (e i) (e j) * P (f i) (f j) else 0

def pair (P Q : Mat n R) :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then
    P (e i) (e j) * Q (f i) (f j) + P (f i) (f j) * Q (e i) (e j) else 0

def quadratic (P : Mat n R) (v : Vec n R) := scalar P + quad v

def wedge (z w : Vec n R) := Matrix.vecMulVec z w + Matrix.vecMulVec w z

theorem quadratic_map (P : Mat n R) (v : Vec n R) (φ : R →+* S) :
    φ (quadratic P v) = quadratic (P.map φ) (fun i => φ (v i)) := by
  rw [quadratic,quadratic,map_add,quad_map]
  simp [scalar,apply_ite φ]

theorem expand (P Q : Mat n R) (c : R) :
    scalar (P+c • Q) = scalar P + c * pair P Q + c^2 * scalar Q := by
  simp only [scalar,pair,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  split <;> ring

theorem off_diagonal (g : Fin n → Fin n → R) (hg : ∀ i, g i i = 0) :
    (∑ i, ∑ j, if i < j then g i j + g j i else 0) = ∑ i, ∑ j, g i j := by
  have h (i j) : (if i < j then g i j + g j i else 0) =
      (if i < j then g i j else 0) + (if i < j then g j i else 0) := by
    split <;> simp
  simp only [h,sum_add_distrib]
  rw [sum_comm (f := fun i j => if i < j then g j i else 0),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hh|rfl|hh
  · simp [hh,not_lt.mpr hh.le]
  · simp [hg]
  simp [hh,not_lt.mpr hh.le]

def first (x : Vec n R) := (E n R).mulVec (fun i => x (f i))
def second (x : Vec n R) := (F n R).mulVec (fun i => x (e i))

theorem first_e (x : Vec n R) (i : Fin n) : first x (e i) = x (f i) := by
  simp [first,Matrix.mulVec,dotProduct,E_entry,Pf.e_inj,ite_mul]

theorem first_f (x : Vec n R) (i : Fin n) : first x (f i) = 0 := by
  simp [first,Matrix.mulVec,dotProduct,E_entry,(e_ne_f _ _).symm]

theorem second_e (x : Vec n R) (i : Fin n) : second x (e i) = 0 := by
  simp [second,Matrix.mulVec,dotProduct,F_entry,e_ne_f]

theorem second_f (x : Vec n R) (i : Fin n) : second x (f i) = x (e i) := by
  simp [second,Matrix.mulVec,dotProduct,F_entry,Pf.f_inj,ite_mul]

theorem pieces (x : Vec n R) : first x + second x = (sympJ R n).mulVec x := by
  rw [← j_split,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    show (F n R).transpose.mulVec x = _ from funext (F_select x),
    show (E n R).transpose.mulVec x = _ from funext (E_select x)]
  rfl

theorem wedge_expansion (ha : Alternating P) (z w : Vec n R) :
    pair P (wedge z w) = first z ⬝ᵥ P.mulVec (first w) + second z ⬝ᵥ P.mulVec (second w) := by
  let g (i j : Fin n) := z (f i) * (P (e i) (e j) * w (f j)) + z (e i) * (P (f i) (f j) * w (e j))
  have hd (i) : g i i = 0 := by simp [g,ha.diag]
  have he : pair P (wedge z w) = ∑ i, ∑ j, if i < j then g i j + g j i else 0 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · simp only [g,wedge,Matrix.add_apply,Matrix.vecMulVec_apply]
      rw [ha.symm (e j) (e i),ha.symm (f j) (f i)]
      ring
    rfl
  rw [he,off_diagonal _ hd]
  simp only [Matrix.mulVec,dotProduct,Minors.sum_pair,first_e,first_f,second_e,second_f,
    zero_mul,mul_zero,add_zero,zero_add,g,mul_sum,sum_add_distrib,sum_const_zero]

theorem wedge_pair [CharP R 2] (ha : Alternating P) {z w : Vec n R}
    (hz : P.mulVec ((sympJ R n).mulVec z) = w) (hw : P.mulVec ((sympJ R n).mulVec w) = 0) :
    pair P (wedge z w) = quad w := by
  rw [← pieces,Matrix.mulVec_add] at hw
  have he : P.mulVec (second w) = P.mulVec (first w) := by
    apply add_left_cancel (a := P.mulVec (first w))
    rw [hw]
    exact funext fun _ => (CharTwo.add_self_eq_zero _).symm
  rw [wedge_expansion ha,he,← add_dotProduct,pieces,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose,ha.transpose,hz,dotProduct,Minors.sum_pair]
  simp only [first_e,first_f,mul_zero,add_zero,quad]

end
end PhaseTwo.ManuscriptLate.Spin
