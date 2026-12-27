import CharTwo.ExampleSL3Reductive
import CharTwo.VertexMatrixConeJets
import CharTwo.TangentPoints

/-!
# Tangent coordinates of SL₃

Over any commutative test algebra, the tangent matrices to `SL₃` at the identity
are precisely the traceless three-by-three matrices. Dual-number points realize
every such matrix, so the eight entries other than `(2, 2)` are independent
linear coordinates on the Lie algebra.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.DualTest MvPolynomial Symbol.Jets
variable (K : Type) [Field K] [CharP K 2]
variable {R : Type} [CommRing R] [Algebra K R]

abbrev Z (i j : Fin 3) : (group K).Q := (group K).linearJet (entry K i j)

private theorem linearJet_mul3 (x y z : Coord K) :
    (group K).linearJet (x * y * z) =
      ((group K).ε x * (group K).ε y) • (group K).linearJet z +
      ((group K).ε x * (group K).ε z) • (group K).linearJet y +
      ((group K).ε y * (group K).ε z) • (group K).linearJet x := by
  rw [linearJet_product, linearJet_product, map_mul, smul_add, smul_smul, smul_smul]
  rw [mul_comm ((group K).ε z) ((group K).ε x), mul_comm ((group K).ε z) ((group K).ε y), add_assoc]

theorem trace_jet : Z K 0 0 + Z K 1 1 + Z K 2 2 = 0 := by
  have hdet := congrArg (group K).linearJet (det_relation K)
  rw [Matrix.det_fin_three, linearJet_one] at hdet
  simp only [Matrix.of_apply, map_sub, map_add, linearJet_mul3, counit,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ite_true, ite_false,
    Fin.reduceEq, mul_zero, mul_one, zero_smul, one_smul, add_zero, sub_zero] at hdet
  rw [← hdet]
  abel

theorem Z_22 : Z K 2 2 = Z K 0 0 + Z K 1 1 := by
  have h := trace_jet K
  have h2 : CharP (group K).Q 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (group K).Q) 2 (by decide)
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; rwa [add_comm] at h)

theorem jet_ext {p q : (group K).Q →ₐ[K] R}
    (h : ∀ i j : Fin 3, (i, j) ≠ (2, 2) → p (Z K i j) = q (Z K i j)) : p = q := by
  have hall (i j : Fin 3) : p (Z K i j) = q (Z K i j) := by
    by_cases hij : (i, j) = (2, 2)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      rw [Z_22, map_add, map_add, h 0 0 (by decide), h 1 1 (by decide)]
    · exact h i j hij
  apply (group K).vector_injective
  apply LinearMap.ext
  intro z
  rw [vector_apply, vector_apply]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K) z
  induction f using MvPolynomial.induction_on with
  | C r => rw [C_eq_algebraMap, AlgHom.commutes, linearJet_scalar, map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    have hi : p ((group K).linearJet (quotient K (X i))) =
        q ((group K).linearJet (quotient K (X i))) := hall i.1 i.2
    change p ((group K).linearJet (quotient K _)) = q ((group K).linearJet (quotient K _))
    rw [map_mul, linearJet_product, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hi]
    exact congrArg (fun y => _ + _ • y) hf

omit [Field K] [CharP K 2] [Algebra K R] in
theorem tangent_det (M : Matrix (Fin 3) (Fin 3) R) (hM : M.trace = 0) :
    (identityPlus M).det = 1 := by
  let f := algebraMap R (Trunc R 2)
  let e := epsilon R
  have he : e * e = 0 := epsilon_square R
  have htr : f (M 0 0) + f (M 1 1) + f (M 2 2) = 0 := by
    rw [← map_add, ← map_add]
    have ht : M 0 0 + M 1 1 + M 2 2 = 0 := (Fin.sum_univ_three _).symm.trans hM
    rw [ht, map_zero]
  change (1 + e • M.map f : Matrix (Fin 3) (Fin 3) (Trunc R 2)).det = 1
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    ite_true, ite_false, zero_add, smul_eq_mul, Fin.reduceEq]
  calc
    (1 + e * f (M 0 0)) * (1 + e * f (M 1 1)) * (1 + e * f (M 2 2)) -
        (1 + e * f (M 0 0)) * (e * f (M 1 2)) * (e * f (M 2 1)) -
        e * f (M 0 1) * (e * f (M 1 0)) * (1 + e * f (M 2 2)) +
        e * f (M 0 1) * (e * f (M 1 2)) * (e * f (M 2 0)) +
        e * f (M 0 2) * (e * f (M 1 0)) * (e * f (M 2 1)) -
        e * f (M 0 2) * (1 + e * f (M 1 1)) * (e * f (M 2 0)) =
      1 + e * (f (M 0 0) + f (M 1 1) + f (M 2 2)) +
      (e * e) * (f (M 0 0) * f (M 1 1) + f (M 0 0) * f (M 2 2) + f (M 1 1) * f (M 2 2) +
        e * (f (M 0 0) * f (M 1 1) * f (M 2 2) + f (M 0 1) * f (M 1 2) * f (M 2 0) +
          f (M 0 2) * f (M 1 0) * f (M 2 1) - f (M 0 1) * f (M 1 0) * f (M 2 2) -
          f (M 0 2) * f (M 1 1) * f (M 2 0) - f (M 0 0) * f (M 1 2) * f (M 2 1)) -
        f (M 0 1) * f (M 1 0) - f (M 0 2) * f (M 2 0) - f (M 1 2) * f (M 2 1)) := by ring
    _ = 1 := by rw [htr, he, mul_zero, zero_mul, add_zero, add_zero]

omit [Field K] [CharP K 2] [Algebra K R] in
def dual (M : Matrix (Fin 3) (Fin 3) R) (hM : M.trace = 0) : Mat (Trunc R 2) :=
  .mk (identityPlus M) (tangent_det M hM)

def dualPoint (M : Matrix (Fin 3) (Fin 3) R) (hM : M.trace = 0) :
    (group K).Point (Trunc R 2) :=
  ⟨evaluate K (dual M hM)⟩

omit [CharP K 2] in
theorem dual_origin (M : Matrix (Fin 3) (Fin 3) R) (hM : M.trace = 0) :
    Point.extend (origin K R) (dualPoint K M hM) = 1 := by
  apply Point.ext
  apply hom_ext
  intro i j
  change origin K R (evaluate K (dual M hM) (entry K i j)) = _
  rw [eval_entry, Point.one_eval, counit]
  have he := congrArg (fun N : Matrix (Fin 3) (Fin 3) R => N i j)
    (origin_identityPlus (K := K) M)
  refine he.trans ?_
  change (1 : Matrix (Fin 3) (Fin 3) R) i j = algebraMap K R ((1 : Matrix _ _ K) i j)
  simp only [Matrix.one_apply, apply_ite (algebraMap K R), map_zero, map_one]

def atMatrix (M : Matrix (Fin 3) (Fin 3) R) (hM : M.trace = 0) : (group K).Q →ₐ[K] R :=
  (group K).ofVector ((DualTest.slope K R).comp (dualPoint K M hM).eval.toLinearMap)

theorem atMatrix_entry (M : Matrix (Fin 3) (Fin 3) R) (hM : M.trace = 0) (i j : Fin 3) :
    atMatrix K M hM (Z K i j) = M i j := by
  have hder := slope_derives (dualPoint K M hM)
  rw [dual_origin] at hder
  rw [← vector_apply, atMatrix, vector_ofVector _ hder]
  change DualTest.slope K R (evaluate K (dual M hM) (entry K i j)) = _
  rw [eval_entry]
  exact congrArg (fun N : Matrix (Fin 3) (Fin 3) R => N i j)
    (slope_identityPlus (K := K) M)

end
end CharTwo.SL3
