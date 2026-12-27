import SpinInfinitesimalAction
import SpinConeTorsor

/-!
# Matching the spinor coordinate square with the parameter in Spin.Cover
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open CharTwo.AffineGroup.Representation CharTwo.PhaseTwo.AC CharTwo.AstraSprint.Lines
open CharTwo.ExtensionA204.ConcreteExamples
open PhaseTwo.ManuscriptLate.Spin (parameter Cover equation incl t Double)
open BaseChange (along)
attribute [local instance] special_finite
variable {r : ℕ} [CharP K 2] {π : G.Hom (special K n alt)} {a : Axis π}

/-- Recover the two alternating blocks and the last row from a matrix, before
restricting to the cone. -/
def polynomial (K : Type) [Field K] (n : ℕ) (alt : Bool) : Poly K n alt :=
  let U := variableMatrix (Index n alt) K
  PhaseTwo.ManuscriptLate.Spin.quadratic (SO.matrix U) (SO.vector U)

omit [CharP K 2] in
theorem polynomial_eval (T : End n alt K) :
    evalMatrix T (polynomial K n alt) =
      PhaseTwo.ManuscriptLate.Spin.quadratic (SO.matrix T) (SO.vector T) := by
  let U := variableMatrix (Index n alt) K
  let p := evalMatrix (K := K) T
  have h := PhaseTwo.ManuscriptLate.Spin.quadratic_map (SO.matrix U) (SO.vector U) p.toRingHom
  have hT : U.map p.toRingHom = T := variableMatrix_eval T
  rw [SO.matrix_map,SO.vector_map,hT] at h
  exact h

theorem translate_value (K : Type) [Field K] [CharP K 2] (n r : ℕ) (alt : Bool) :
    SO.translate K n r alt (polynomial K n alt) = parameter K n r alt := by
  apply Ideal.Quotient.eq.mpr
  change evalMatrix (K := K) (SO.universalOp K n alt) (polynomial K n alt) -
    PhaseTwo.ManuscriptLate.Spin.quadratic (spGenP K n) (spGenV K n) ∈ SO.locusIdeal K n r alt
  rw [SO.locus_test]
  intro P v h
  rw [map_sub,← AlgHom.comp_apply,SO.eval_operator h.1,polynomial_eval,
    PhaseTwo.ManuscriptLate.Spin.eval_quadratic h.1]
  obtain ⟨hp,hv⟩ := SO.recover_pair P h.2.1
  rw [hp,hv,sub_self]

theorem base_iso [IsAlgClosed K] (h : Full K n alt) (hr : r ≤ n) :
    ∃ u : SO.Locus K n r alt ≃ₐ[K] ((special K n alt).Cone ⧸ rankIdeal K n r alt),
      u.toAlgHom.comp (SO.translate K n r alt) =
        (Ideal.Quotient.mkₐ K (rankIdeal K n r alt)).comp (coneMap K n alt) := by
  let q := (Ideal.Quotient.mkₐ K (rankIdeal K n r alt)).comp (coneMap K n alt)
  have hq : Function.Surjective q :=
    (Ideal.Quotient.mkₐ_surjective K _).comp (coneMap_surjective K n alt)
  apply Sp.presented_iso _ (SO.translate_onto K n r alt) q hq
  rw [SO.translate_kernel,← h.rank_comap hr]
  ext p
  change coneMap K n alt p ∈ rankIdeal K n r alt ↔
    Ideal.Quotient.mk (rankIdeal K n r alt) (coneMap K n alt p) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.symm

variable [Algebra.FiniteType K A]

theorem cone_eval (π : G.Hom (special K n alt)) (x : G.lie) (hx : G.rsq x = 0) :
    (coneEval x hx).comp (π.pullN.comp (coneMap K n alt)) = evalMatrix (operator π x) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  rw [AlgHom.comp_apply,AlgHom.comp_apply,coneMap,matrixToCone_X,ConeDescent.point_eval,
    coneEval_poly,linearJet_apply,Restricted.atVector_linear,jetCovector_apply,evalMatrix_X]
  rfl

namespace Identification
variable (q : Identification a)

theorem exact_square [IsAlgClosed K] :
    q.coneCoord ^ 2 = π.pullN (coneMap K n alt (polynomial K n alt)) := by
  apply cone_ext
  rintro ⟨x,hx⟩
  change coneEval x hx (q.coneCoord^2) =
    (coneEval x hx).comp (π.pullN.comp (coneMap K n alt)) (polynomial K n alt)
  rw [cone_eval,polynomial_eval,map_pow,coneCoord,coneEval_poly,Restricted.atVector_linear]
  exact Vacuum.null_eq (differential_tangent q x) (q.differential_sq x hx)

theorem parameter_square [IsAlgClosed K] (h : Full K n alt) (hr : r ≤ n) :
    ∃ u : SO.Locus K n r alt ≃ₐ[K] ((special K n alt).Cone ⧸ rankIdeal K n r alt),
      u.toAlgHom.comp (SO.translate K n r alt) =
        (Ideal.Quotient.mkₐ K (rankIdeal K n r alt)).comp (coneMap K n alt) ∧
      (q.quotientCoord (rankIdeal K n r alt)) ^ 2 =
        along π.pullN (rankIdeal K n r alt) (u (parameter K n r alt)) := by
  obtain ⟨u,hu⟩ := base_iso h hr
  refine ⟨u,hu,?_⟩
  have hb := DFunLike.congr_fun hu (polynomial K n alt)
  rw [AlgHom.comp_apply,translate_value] at hb
  change u (parameter K n r alt) = Ideal.Quotient.mkₐ K (rankIdeal K n r alt)
    (coneMap K n alt (polynomial K n alt)) at hb
  rw [quotientCoord,← map_pow,q.exact_square,hb]
  rfl

#print axioms exact_square
#print axioms parameter_square
end Identification

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
