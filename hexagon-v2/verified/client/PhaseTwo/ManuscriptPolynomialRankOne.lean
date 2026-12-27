import PhaseTwo.ManuscriptLateSpCoordinates
import CharTwo.SymbolSLCoordinates
import CharTwo.ChangeCoordinates

/-!
# Polynomiality at the identity orbit, the rank-one factor

With the interleaved form used in §12 the determinant-one and symplectic
conditions on a two by two matrix agree on every test algebra. The
resulting group scheme isomorphism preserves the matrix entries.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPolynomial

open CharTwo CharTwo.ExtensionA204.ConcreteExamples
open _root_.PhaseTwo.ManuscriptLate
set_option autoImplicit false
set_option maxHeartbeats 850000

variable (K : Type) [Field K] [CharP K 2]
variable {R : Type} [CommRing R] [Algebra K R]

include K in
theorem rankOne_form (x : Matrix (Fin 2) (Fin 2) R) :
    x.transpose * sympJ R 1 * x = sympJ R 1 ↔ x.det = 1 := by
  have ht : (1:R) + 1 = 0 := by
    simpa only [map_add,map_one,map_zero] using
      congrArg (algebraMap K R) (CharTwo.add_self_eq_zero (1:K))
  have ha (z : R) : z + z = 0 := by
    simpa only [mul_add,mul_one,mul_zero] using congrArg (z * ·) ht
  have hn (z : R) : -z = z := (eq_neg_of_add_eq_zero_left (ha z)).symm
  have hJ : sympJ R 1 = !![(0:R),1;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hJ]
  have h : x.transpose * !![(0:R),1;1,0] * x = !![0,x.det;x.det,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,sub_eq_add_neg,hn,
        mul_comm,add_comm,ha] <;> exact mul_comm _ _
  rw [h]
  constructor
  · intro he
    exact congrArg (fun a : Matrix (Fin 2) (Fin 2) R => a 0 1) he
  · intro he
    rw [he]

private def toSL : (Sp.matrices K 1).Hom (SL2.matrices K) where
  app _ _ _ :=
    { toFun := fun x => Matrix.SpecialLinearGroup.mk x.val ((rankOne_form K x.val).mp x.property)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  natural _ _ := rfl

private def toSp : (SL2.matrices K).Hom (Sp.matrices K 1) where
  app _ _ _ :=
    { toFun := fun x => ⟨x.val,(rankOne_form K x.val).mpr x.prop⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  natural _ _ := rfl

def rankOne : (Sp.group K 1).Isomorphism (SL2.group K) where
  hom := (Sp.coordinates K 1).induced (SL2.coordinates K) (toSL K)
  inv := (SL2.coordinates K).induced (Sp.coordinates K 1) (toSp K)
  left := by
    rw [← GroupFunctor.Coordinates.induced_comp]
    exact (Sp.coordinates K 1).induced_id
  right := by
    rw [← GroupFunctor.Coordinates.induced_comp]
    exact (SL2.coordinates K).induced_id

theorem rankOne_points (x : (Sp.group K 1).Point R) :
    (SL2.points K R ((rankOne K).hom.point x)).val = (Sp.points K 1 R x).val :=
  congrArg (fun m : SL2.Mat R => m.val)
    ((Sp.coordinates K 1).induced_point (SL2.coordinates K) (toSL K) x)

end PhaseTwo.ManuscriptPolynomial
