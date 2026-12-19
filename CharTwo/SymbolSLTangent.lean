import CharTwo.SymbolSLInversion
import CharTwo.VertexMatrixConeJets
import CharTwo.TangentPoints

/-!
# Tangent coordinates h,u,v of SL₂

Over any test algebra, including a nonreduced one, the tangent matrices
are exactly [h,u;v,h]. Dual numbers give every such tangent vector. The
three matrix coordinates give independent variables on the Lie algebra.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest MvPolynomial Symbol.Jets
variable (K : Type) [Field K] [CharP K 2]
variable {R : Type} [CommRing R] [Algebra K R]

abbrev h := (group K).linearJet (a K)
abbrev u := (group K).linearJet (b K)
abbrev v := (group K).linearJet (c K)

theorem jet_e : (group K).linearJet (e K) = h K := by
  have hj := congrArg (group K).linearJet (det_relation K)
  rw [map_sub,linearJet_product,linearJet_product,ε_a,ε_e,
    ((group K).mem_m _).mp (b_mem K),((group K).mem_m _).mp (c_mem K),
    one_smul,one_smul,zero_smul,zero_smul,add_zero,sub_zero,linearJet_one] at hj
  exact sub_eq_zero.mp (by rw [h,CharTwo.sub_eq_add];exact hj)

theorem jet_ext {p q : (group K).Q →ₐ[K] R}
    (ha : p (h K) = q (h K)) (hb : p (u K) = q (u K)) (hc : p (v K) = q (v K)) : p = q := by
  have he (i j : Fin 2) : p ((group K).linearJet (entry K i j)) =
      q ((group K).linearJet (entry K i j)) := by
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact (congrArg p (jet_e K)).trans (ha.trans (congrArg q (jet_e K)).symm)
  apply (group K).vector_injective
  apply LinearMap.ext
  intro z
  rw [vector_apply,vector_apply]
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) z
  induction f using MvPolynomial.induction_on with
  | C r => rw [C_eq_algebraMap,AlgHom.commutes,linearJet_scalar,map_zero,map_zero]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    have hi : p ((group K).linearJet (quotient K (X i))) =
        q ((group K).linearJet (quotient K (X i))) := he i.1 i.2
    change p ((group K).linearJet (quotient K _)) = q ((group K).linearJet (quotient K _))
    rw [map_mul,linearJet_product,map_add,map_add,map_smul,map_smul,map_smul,map_smul,hi]
    exact congrArg (fun y => _ + _ • y) hf

def tangentMatrix (y : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![y 0,y 1;y 2,y 0]

include K in theorem tangent_det (y : Fin 3 → R) : (identityPlus (tangentMatrix y)).det = 1 := by
  let f := algebraMap R (Trunc R 2)
  let e := epsilon R
  change (1 + e • (tangentMatrix y).map f : Matrix (Fin 2) (Fin 2) (Trunc R 2)).det = 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,
    ite_true,Fin.zero_ne_one,one_ne_zero,ite_false,zero_add,smul_eq_mul]
  change (1+e*f (y 0))*(1+e*f (y 0))-e*f (y 1)*(e*f (y 2)) = 1
  rw [← pow_two,AffineGroup.add_sq K,one_pow,mul_pow,pow_two e,
    mul_mul_mul_comm e (f (y 1)),show e*e = 0 from epsilon_square R,
    zero_mul,add_zero,zero_mul,sub_zero]

def dual (y : Fin 3 → R) : Mat (Trunc R 2) :=
  .mk (identityPlus (tangentMatrix y)) (tangent_det K y)

def dualPoint (y : Fin 3 → R) : (group K).Point (Trunc R 2) :=
  ⟨evaluate K (dual K y)⟩

theorem dual_origin (y : Fin 3 → R) : Point.extend (origin K R) (dualPoint K y) = 1 := by
  apply Point.ext
  apply hom_ext
  intro i j
  change origin K R (evaluate K (dual K y) (entry K i j)) = _
  rw [eval_entry,Point.one_eval,counit]
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j)
    (origin_identityPlus (K := K) (tangentMatrix y))
  refine he.trans ?_
  change (1 : Matrix (Fin 2) (Fin 2) R) i j = algebraMap K R ((1 : Matrix _ _ K) i j)
  simp only [Matrix.one_apply,apply_ite (algebraMap K R),map_zero,map_one]

def atMatrix (y : Fin 3 → R) : (group K).Q →ₐ[K] R :=
  (group K).ofVector ((DualTest.slope K R).comp (dualPoint K y).eval.toLinearMap)

theorem atMatrix_entry (y : Fin 3 → R) (i j : Fin 2) :
    atMatrix K y ((group K).linearJet (entry K i j)) = tangentMatrix y i j := by
  have hder := slope_derives (dualPoint K y)
  rw [dual_origin] at hder
  rw [← vector_apply,atMatrix,vector_ofVector _ hder]
  change DualTest.slope K R (evaluate K (dual K y) (entry K i j)) = _
  rw [eval_entry]
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j)
    (slope_identityPlus (K := K) (tangentMatrix y))

theorem atMatrix_h (y : Fin 3 → R) : atMatrix K y (h K) = y 0 := atMatrix_entry K y 0 0
theorem atMatrix_u (y : Fin 3 → R) : atMatrix K y (u K) = y 1 := atMatrix_entry K y 0 1
theorem atMatrix_v (y : Fin 3 → R) : atMatrix K y (v K) = y 2 := atMatrix_entry K y 1 0

end
end CharTwo.SL2
