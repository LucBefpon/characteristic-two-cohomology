import PhaseTwo.ManuscriptEarlySpecialEntries
import PhaseTwo.ACPull

/-! # Translation by the identity and the canonical integration arcs -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open Polynomial

omit [IsAlgClosed K] [NeZero n] in
theorem matrix_square (x : Null (group K n)) :
    tangent K n x.val * tangent K n x.val = 0 := by
  rw [← tangent_square,x.property,map_zero]

def exponent (x : Null (group K n)) :
    {g : (group K n).Point K // g^2 = 1} :=
  ⟨(points K n K).symm (asInvolution (matrix_square K x)),by
    apply (points K n K).injective
    rw [pow_two,map_mul,map_one,MulEquiv.apply_symm_apply]
    exact Subtype.ext (involution (matrix_square K x))⟩

omit [IsAlgClosed K] [NeZero n] in
theorem exponent_val (x : Null (group K n)) :
    (points K n K (exponent K x).val).val = 1 + tangent K n x.val := by
  unfold exponent
  dsimp only
  rw [MulEquiv.apply_symm_apply]
  rfl

omit [IsAlgClosed K] [NeZero n] in
theorem exponent_act (g : (group K n).Point K) (x : Null (group K n)) :
    (exponent K (CharTwo.AstraSprint.Lines.tr x g)).val = g * (exponent K x).val * g⁻¹ := by
  apply (points K n K).injective
  apply Subtype.ext
  rw [exponent_val,map_mul,map_mul,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul,exponent_val]
  change 1 + tangent K n ((conjugate g⁻¹).tangent x.val) = _
  rw [lie_conj_inv,mul_add,add_mul,mul_one,← Matrix.SpecialLinearGroup.coe_mul,
    ← map_mul,mul_inv_cancel,map_one]
  rfl

def arcPoint (x : Null (group K n)) : (group K n).Point K[X] := by
  let Y := tangent K n x.val
  let Z := (X : K[X]) • (C : K →+* K[X]).mapMatrix Y
  have hs : Z * Z = 0 := by
    dsimp only [Z,Y]
    rw [smul_mul_assoc,mul_smul_comm,← map_mul,matrix_square,map_zero,smul_zero,smul_zero]
  have he : (1+Z)*(1+Z) = 1 := by
    rw [add_mul,one_mul,mul_add,mul_one,hs,add_zero,add_assoc,CharTwo.twice K,add_zero]
  exact (points K n K[X]).symm (.mk (1+Z) (det_one he))

omit [IsAlgClosed K] [NeZero n] in
theorem arcPoint_entry (x : Null (group K n)) (i j : I n) :
    (arcPoint K x).eval (entry K n i j) =
      (1 : MatrixN n K[X]) i j + X * C (tangent K n x.val i j) := by
  unfold arcPoint
  dsimp only
  rw [points_symm_eval]
  rfl

omit [IsAlgClosed K] [NeZero n] in
theorem arcPoint_at (x : Null (group K n)) (t : K) :
    Point.specializeAt t (arcPoint K x) = (exponent K (scale x t)).val := by
  apply Point.ext
  apply hom_ext
  intro i j
  rw [Point.specializeAt_eval,arcPoint_entry,← points_entry,exponent_val]
  change _ = (1 + tangent K n (t • x.val)) i j
  rw [map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    eval_add,eval_mul,eval_X,eval_C,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

omit [NeZero n] in
theorem arcs (x : Null (group K n)) :
    ∃ c : (group K n).Arc K, c.tangent = x.val ∧
      ∀ t, c.specialize t = (exponent K (scale x t)).val := by
  have hz : Point.specializeAt 0 (arcPoint K x) = 1 := by
    rw [arcPoint_at]
    apply (points K n K).injective
    apply Subtype.ext
    rw [exponent_val,map_one]
    change 1 + tangent K n ((0 : K) • x.val) = 1
    rw [zero_smul,map_zero,add_zero]
  have hh (t : K) : (Point.specializeAt t (arcPoint K x))⁻¹ = Point.specializeAt t (arcPoint K x) := by
    rw [arcPoint_at]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_two,(exponent K (scale x t)).property])
  refine ⟨(arcPoint K x).toArc hz hh,?_,arcPoint_at K x⟩
  apply tangent_injective
  ext i j
  rw [tangent_apply,Arc.tangent_apply]
  change ((arcPoint K x).eval (entry K n i j)).coeff 1 = _
  rw [arcPoint_entry,coeff_add,coeff_mul_C,coeff_X_one,one_mul,Matrix.one_apply]
  split
  · rw [coeff_one,ite_eq_right (by decide),zero_add]
  · rw [coeff_zero,zero_add]

end
end PhaseTwo.Manuscript.Special
