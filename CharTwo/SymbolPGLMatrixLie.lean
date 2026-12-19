import CharTwo.SymbolPGLTangent
import CharTwo.SymbolPGLGeneralLinear

/-!
# Tangent matrices modulo scalars

The coordinate ℓ is the trace of a representative tangent matrix.
This gives the diagonal (ℓ,0) convention in the manuscript on every
base algebra, and identifies the kernel as the scalar directions.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest Symbol.Jets
variable {R : Type} [CommRing R]

def infinitesimalGL (m : Matrix (Fin 2) (Fin 2) R) : GL2 (Trunc R 2) :=
  ⟨identityPlus m,identityPlus (-m),
    by rw [identityPlus_mul,add_neg_cancel,identityPlus_zero],
    by rw [identityPlus_mul,neg_add_cancel,identityPlus_zero]⟩

variable (K : Type) [Field K] [CharP K 2] [Algebra K R]

def matrixJet (m : Matrix (Fin 2) (Fin 2) R) :=
  fromGL K (Trunc R 2) (infinitesimalGL m)

theorem matrixJet_origin (m : Matrix (Fin 2) (Fin 2) R) :
    Point.extend (DualTest.origin K R) (matrixJet K m) = 1 := by
  rw [matrixJet,fromGL_natural]
  have he : Matrix.GeneralLinearGroup.map (DualTest.origin K R).toRingHom
      (infinitesimalGL m) = 1 := Units.ext (origin_identityPlus (K := K) m)
  rw [he,map_one]

def matrixVector (m : Matrix (Fin 2) (Fin 2) R) : B K →ₗ[K] R :=
  (DualTest.slope K R).comp (matrixJet K m).eval.toLinearMap

theorem matrix_derives (m : Matrix (Fin 2) (Fin 2) R) :
    DerivesAt (1 : (group K).Point R) (matrixVector K m) := by
  have h := slope_derives (matrixJet K m)
  rwa [matrixJet_origin] at h

omit [CharP K 2] in
theorem origin_M (m : Matrix (Fin 2) (Fin 2) R) (i : I) :
    DualTest.origin K R (M (infinitesimalGL m) i) = (1 : Matrix (Fin 2) (Fin 2) R) i.1 i.2 :=
  congrArg (fun n : Matrix (Fin 2) (Fin 2) R => n i.1 i.2) (origin_identityPlus (K := K) m)

omit [CharP K 2] in
theorem slope_M (m : Matrix (Fin 2) (Fin 2) R) (i : I) :
    DualTest.slope K R (M (infinitesimalGL m) i) = m i.1 i.2 :=
  congrArg (fun n : Matrix (Fin 2) (Fin 2) R => n i.1 i.2) (slope_identityPlus (K := K) m)

omit [CharP K 2] in
theorem origin_inv (m : Matrix (Fin 2) (Fin 2) R) :
    DualTest.origin K R (detInv (infinitesimalGL m)) = 1 := by
  change (DualTest.origin K R).toRingHom (identityPlus (-m)).det = 1
  rw [RingHom.map_det]
  change ((identityPlus (-m)).map (DualTest.origin K R)).det = 1
  rw [origin_identityPlus,Matrix.det_one]

theorem slope_inv (m : Matrix (Fin 2) (Fin 2) R) :
    DualTest.slope K R (detInv (infinitesimalGL m)) = m 0 0 + m 1 1 := by
  change DualTest.slope K R (identityPlus (-m)).det = _
  rw [Matrix.det_fin_two]
  change DualTest.slope K R (M (infinitesimalGL (-m)) ia * M (infinitesimalGL (-m)) ie -
    M (infinitesimalGL (-m)) ib * M (infinitesimalGL (-m)) ic) = _
  simp only [map_sub,DualTest.slope_mul,origin_M,slope_M,ia,ie,ib,ic,Matrix.neg_apply,
    Matrix.one_apply,Fin.zero_ne_one,one_ne_zero,ite_true,ite_false,one_mul,zero_mul,
    add_zero,sub_zero]
  have neg (r : R) : -r = r := neg_eq_of_add_eq_zero_left (twice K r)
  rw [neg,neg,add_comm]

theorem matrix_coordinate (m : Matrix (Fin 2) (Fin 2) R) (i : I) :
    matrixVector K m (q K ia i) = m i.1 i.2 +
      (1 : Matrix (Fin 2) (Fin 2) R) i.1 i.2 * m 1 1 := by
  change DualTest.slope K R ((fromGL K _ (infinitesimalGL m)).eval (q K ia i)) = _
  rw [fromGL_q,ratio,DualTest.slope_mul,origin_inv,DualTest.slope_mul,map_mul,
    slope_inv,origin_M,origin_M,slope_M,slope_M]
  change 1 * (1 * m i.1 i.2 + (1 : Matrix (Fin 2) (Fin 2) R) i.1 i.2 * m 0 0) +
    1 * (1 : Matrix (Fin 2) (Fin 2) R) i.1 i.2 * (m 0 0 + m 1 1) = _
  rw [one_mul,one_mul,one_mul,mul_add,add_assoc,←add_assoc (_ * m 0 0),twice K,zero_add]

attribute [local instance] finite_type

def matrixCoordinates (m : Matrix (Fin 2) (Fin 2) R) : Fin 3 → R :=
  ![m 0 0 + m 1 1,m 0 1,m 1 0]

theorem matrix_point_formula (m : Matrix (Fin 2) (Fin 2) R) :
    (group K).ofVector (matrixVector K m) = atVector K (matrixCoordinates m) := by
  have h (z : B K) : (group K).ofVector (matrixVector K m) (J K z) = matrixVector K m z :=
    LinearMap.congr_fun ((group K).vector_ofVector (matrix_derives K m)) z
  apply jet_ext
  · rw [at_l,h,aa,matrix_coordinate]
    exact congrArg (_ + ·) (one_mul _)
  · rw [at_u,h,ab,matrix_coordinate]
    change m 0 1 + 0 * m 1 1 = m 0 1
    rw [zero_mul,add_zero]
  · rw [at_v,h,ac,matrix_coordinate]
    change m 1 0 + 0 * m 1 1 = m 1 0
    rw [zero_mul,add_zero]

theorem representative (y : Fin 3 → R) :
    (group K).ofVector (matrixVector K !![y 0,y 1;y 2,0]) = atVector K y := by
  rw [matrix_point_formula]
  apply congrArg
  funext i
  fin_cases i
  · exact add_zero _
  · rfl
  · rfl

theorem scalar_kernel (m : Matrix (Fin 2) (Fin 2) R) :
    matrixVector K m = 0 ↔ ∃ a : R, m = Matrix.scalar (Fin 2) a := by
  have he : matrixVector K m = 0 ↔ matrixCoordinates m = 0 := by
    have h0 : (group K).ofVector (0 : B K →ₗ[K] R) = atVector K (0 : Fin 3 → R) := by
      apply jet_ext
      all_goals
        rw [←vector_apply,vector_ofVector _ (show DerivesAt (1 : (group K).Point R)
          (0 : B K →ₗ[K] R) by intro a b;simp)]
      · rw [at_l];rfl
      · rw [at_u];rfl
      · rw [at_v];rfl
    constructor
    · intro h
      apply (tangent K R).symm.injective
      exact (matrix_point_formula K m).symm.trans ((congrArg _ h).trans h0)
    · intro h
      have e := matrix_point_formula K m
      rw [h,←h0] at e
      have e' := congrArg (group K).vector e
      rw [vector_ofVector _ (matrix_derives K m),vector_ofVector _ (show DerivesAt
        (1 : (group K).Point R) (0 : B K →ₗ[K] R) by intro a b;simp)] at e'
      exact e'
  rw [he]
  constructor
  · intro h
    have ha : m 0 0 + m 1 1 = 0 := congrFun h 0
    have hb : m 0 1 = 0 := congrFun h 1
    have hc : m 1 0 = 0 := congrFun h 2
    have hd := add_left_cancel (ha.trans (twice K (m 0 0)).symm)
    refine ⟨m 0 0,Matrix.ext fun i j => ?_⟩
    rw [Matrix.scalar_apply,Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j
    · rfl
    · exact hb
    · exact hc
    · exact hd
  rintro ⟨a,rfl⟩
  funext i
  fin_cases i
  · exact twice K a
  · rfl
  · rfl

end
end CharTwo.PGL2
