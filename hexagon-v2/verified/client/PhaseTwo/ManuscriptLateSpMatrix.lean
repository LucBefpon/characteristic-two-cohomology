import PhaseTwo.ManuscriptLateSymplecticPairs
import CharTwo.ExampleSp4Coordinates

/-! # Theorem 12.6, the symplectic matrix functor in arbitrary rank

Use the interleaved form in the manuscript. In characteristic two the
form is symmetric and its own inverse. The matrix equations and inverse
formulas below work on all test algebras.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

abbrev M (n : ℕ) (R : Type) := Matrix (Letter n) (Letter n) R
abbrev Mat (n : ℕ) (R : Type) [CommRing R] :=
  {g : M n R // g.transpose * sympJ R n * g = sympJ R n}

theorem transpose (R : Type) [CommRing R] (n : ℕ) : (sympJ R n).transpose = sympJ R n := by
  ext i j
  simp only [Matrix.transpose_apply,sympJ,blockAlt,Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem square (R : Type) [CommRing R] (n : ℕ) : sympJ R n * sympJ R n = 1 := by
  ext i k
  let j : Fin (2*n) := ⟨2 * (i.val / 2) + 1 - i.val % 2,by omega⟩
  have hj : j.val / 2 = i.val / 2 ∧ j ≠ i := by
    simp only [j,ne_eq,Fin.ext_iff]
    omega
  rw [Matrix.mul_apply,Matrix.one_apply,Finset.sum_eq_single j]
  · simp only [sympJ,blockAlt,Matrix.of_apply]
    split_ifs <;> simp <;> omega
  · intro a _ ha
    have hh : ¬ (i.val / 2 = a.val / 2 ∧ i ≠ a) := by omega
    simp only [sympJ,blockAlt,Matrix.of_apply,ite_eq_right hh,zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem transport (f : R →+* S) (n : ℕ) : f.mapMatrix (sympJ R n) = sympJ S n := by
  ext i j
  change f (sympJ R n i j) = _
  simp only [sympJ,blockAlt,Matrix.of_apply]
  split <;> simp

theorem trans_map (f : R →+* S) (A : M n R) :
    f.mapMatrix A.transpose = (f.mapMatrix A).transpose := rfl

namespace Mat

def reverse (x : Mat n R) : M n R := sympJ R n * x.val.transpose * sympJ R n

theorem left (x : Mat n R) : reverse x * x.val = 1 := by
  rw [reverse,mul_assoc,mul_assoc,← mul_assoc x.val.transpose,x.property,square]

theorem right (x : Mat n R) : x.val * reverse x = 1 := by
  have hi := Matrix.inv_eq_left_inv (left x)
  rw [← hi]
  exact Matrix.mul_nonsing_inv x.val (Matrix.isUnit_det_of_left_inverse (left x))

theorem inverse (x : Mat n R) : (reverse x).transpose * sympJ R n * reverse x = sympJ R n := by
  calc
    _ = (reverse x).transpose * (x.val.transpose * sympJ R n * x.val) * reverse x := by
      rw [x.property]
    _ = sympJ R n := by
      rw [← mul_assoc,← mul_assoc,← Matrix.transpose_mul,right,Matrix.transpose_one,
        one_mul,mul_assoc,right,mul_one]

instance : Group (Mat n R) where
  one := ⟨1,by simp⟩
  mul x y := ⟨x.val * y.val,by
    calc
      _ = y.val.transpose * (x.val.transpose * sympJ R n * x.val) * y.val := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [x.property,y.property]⟩
  inv x := ⟨reverse x,inverse x⟩
  mul_assoc x y z := Subtype.ext (Matrix.mul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (Matrix.one_mul x.val)
  mul_one x := Subtype.ext (Matrix.mul_one x.val)
  inv_mul_cancel x := Subtype.ext (left x)

@[simp] theorem one : (1 : Mat n R).val = 1 := rfl
@[simp] theorem mul (x y : Mat n R) : (x*y).val = x.val * y.val := rfl

def map (n : ℕ) (f : R →+* S) : Mat n R →* Mat n S where
  toFun x := ⟨f.mapMatrix x.val,by
    have h := congrArg f.mapMatrix x.property
    rwa [map_mul,map_mul,trans_map,transport] at h⟩
  map_one' := Subtype.ext (map_one f.mapMatrix)
  map_mul' x y := Subtype.ext (map_mul f.mapMatrix x.val y.val)

end Mat

def matrices (K : Type) [Field K] (n : ℕ) : GroupFunctor K where
  obj R _ _ := Mat n R
  group _ _ _ := inferInstance
  map u := Mat.map n u.toRingHom
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

end
end PhaseTwo.ManuscriptLate.Sp
