import CharTwo.SymbolPGLGeneralLinear
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Invertible matrices modulo scalar units

The quotient map from GL₂ is surjective on all local test algebras,
including fields. On a general ring the globally valid statement is
the faithfully flat local lifting theorem.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup
variable (K : Type) [Field K] [CharP K 2]
variable {R : Type} [CommRing R] [Algebra K R]

abbrev scalars (R : Type) [CommRing R] :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := R)).range

theorem kernel_scalars : (fromGL K R).ker = scalars R := by
  ext g
  rw [MonoidHom.mem_ker,fromGL_kernel]
  exact ⟨fun ⟨t,h⟩ => ⟨t,h.symm⟩,fun ⟨t,h⟩ => ⟨t,h.symm⟩⟩

theorem same_matrix (g h : GL2 R) :
    fromGL K R g = fromGL K R h ↔
      ∃ t : Rˣ, g = Matrix.GeneralLinearGroup.scalar (Fin 2) t * h := by
  rw [←mul_inv_eq_one,←map_inv,←map_mul,fromGL_kernel]
  exact exists_congr fun t => mul_inv_eq_iff_eq_mul

theorem pivot (z : (group K).Point R) (i : I) (hi : IsUnit (z.eval (q K i i))) :
    ∃ g : GL2 R, fromGL K R g = z := by
  let m : Matrix (Fin 2) (Fin 2) R := Matrix.of fun j k => z.eval (q K i (j,k))
  have hd : m.det = z.eval (q K i i) := by
    rw [Matrix.det_fin_two]
    change z.eval (q K i ia) * z.eval (q K i ie) -
      z.eval (q K i ib) * z.eval (q K i ic) = _
    rw [←map_mul,←map_mul,exchange K i ia,exchange K i ib,←map_sub,←mul_sub,
      show q K ia ie - q K ib ic = 1 from det K,mul_one]
  let g := Matrix.GeneralLinearGroup.mk' m (hd.symm ▸ hi : IsUnit m.det).invertible
  have hdet : detInv g * z.eval (q K i i) = 1 := by rw [←hd];exact detInv_det g
  refine ⟨g,Point.ext (hom_ext K fun j k => ?_)⟩
  rw [fromGL_q,ratio]
  change detInv g * (z.eval (q K i j) * z.eval (q K i k)) = _
  rw [←map_mul,exchange K i j,map_mul,←mul_assoc,hdet,one_mul]

theorem pivot_of_pair (z : (group K).Point R) (i j : I)
    (hi : IsUnit (z.eval (q K i j))) : ∃ g : GL2 R, fromGL K R g = z := by
  have he := hi.mul hi
  rw [←map_mul,exchange,map_mul] at he
  exact pivot K z i (isUnit_of_mul_isUnit_left he)

theorem local_surjective [IsLocalRing R] : Function.Surjective (fromGL K R) := by
  intro z
  have hd : z.eval (ae K) + -z.eval (bc K) = 1 := by
    rw [←sub_eq_add_neg,←map_sub,det,map_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hd with h|h
  · exact pivot_of_pair K z ia ie h
  exact pivot_of_pair K z ib ic (by simpa only [neg_neg] using h.neg)

variable (R)
include K in
theorem scalar_normal : (scalars R).Normal := by
  rw [←kernel_scalars K]
  infer_instance

def localQuotient [IsLocalRing R] :
    let := scalar_normal K R
    (GL2 R ⧸ scalars R) ≃* (group K).Point R := by
  let := scalar_normal K R
  exact (QuotientGroup.quotientMulEquivOfEq (kernel_scalars K (R := R)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (local_surjective K))

theorem localQuotient_mk [IsLocalRing R] (g : GL2 R) :
    localQuotient K R (QuotientGroup.mk g) = fromGL K R g := rfl

end
end CharTwo.PGL2
