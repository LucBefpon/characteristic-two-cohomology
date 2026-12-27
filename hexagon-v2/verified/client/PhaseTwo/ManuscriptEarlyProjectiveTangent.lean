import PhaseTwo.ManuscriptEarlyProjectiveDerivative

/-! # The tangent equations determine a matrix modulo scalars -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

open MvPolynomial
variable (K)

theorem tangent_injective : Function.Injective (tangent K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h (i j k l : I) : x.val.lin (entry K i j k l) = 0 := by
    rw [← tangent_apply,hx]; rfl
  apply Subtype.ext
  apply Dual.ext
  intro a
  change x.val.lin a = 0
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) a
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,
      ((mem_lie _).mp x.property).one,smul_zero]
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f t hf =>
    have he : x.val.lin (quotient K (X t)) = 0 := h t.1.1 t.2.1 t.2.2 t.1.2
    change x.val.lin (quotient K (f * X t)) = 0
    rw [map_mul,x.property,he,hf,mul_zero,mul_zero,add_zero]

def first (x : (group K).lie) : Mat K := Matrix.of fun i j => tangent K x (i,0) (j,0)

def second (x : (group K).lie) : Mat K :=
  Matrix.of fun k l => tangent K x (0,l) (0,k) -
    (1 : Mat K) k l * tangent K x (0,0) (0,0)

theorem decompose (x : (group K).lie) (i j k l : I) :
    tangent K x (i,l) (j,k) = first K x i j * (1 : Mat K) k l +
      (1 : Mat K) i j * second K x k l := by
  have hf := (genericPoint K).valid.flat i j k l 0 0 0 0
  change entry K i j k l * entry K 0 0 0 0 = entry K i j 0 0 * entry K 0 0 k l at hf
  have h := congrArg x.val.lin hf
  rw [x.property,x.property,counit,counit,counit,counit,Matrix.one_apply_eq,mul_one,mul_one,
    one_mul,one_mul] at h
  simp only [first,second,Matrix.of_apply,tangent_apply]
  apply add_left_cancel (a := (1 : Mat K) i j * (1 : Mat K) k l * x.val.lin (entry K 0 0 0 0))
  rw [h]
  ring

theorem trace_contract (x : (group K).lie) (i l : I) :
    first K x i l + second K x i l = 0 := by
  have hf := (genericPoint K).valid.left i l
  change ∑ j, entry K i j j l = (1 : Mat (Coord K)) i l at hf
  have hz : x.val.lin ((1 : Mat (Coord K)) i l) = 0 := by
    rw [Matrix.one_apply]
    split
    · exact ((mem_lie _).mp x.property).one
    · exact map_zero _
  rw [← hf,map_sum] at hz
  have hv : (first K x * (1 : Mat K)) i l + ((1 : Mat K) * second K x) i l = 0 := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    simp_rw [← decompose,tangent_apply]
    exact hz
  rwa [mul_one,one_mul] at hv

theorem tangent_first [CharP K 2] (x : (group K).lie) :
    tangent K x = derivative K (first K x) := by
  ext ⟨i,l⟩ ⟨j,k⟩
  have he : first K x k l = second K x k l := by
    rw [← sub_eq_zero,CharTwo.sub_eq_add,trace_contract]
  rw [decompose,derivative_apply,he]

end
end PhaseTwo.Manuscript.Projective
