import PhaseTwo.ChartVelocity
import CharTwo.CascadeTangent

/-!
# Simultaneous parametrization of finitely many root directions

A product in any chosen order has prescribed first derivative at the
origin. The construction needs no commutativity of the root groups.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open Polynomial
variable [CharP K 2] [Infinite K] {F : G.Flag} {a : F.P}

theorem first_path (p : F.Parameter a) (t : K) :
    Point.extend (Polynomial.aeval (term 0 t)) p.path = step (t • p.vector) := by
  have he : (Polynomial.aeval (term 0 t) : K[X] →ₐ[K] Trunc K 2) =
      (cut K 2).comp (Polynomial.aeval (C t * X)) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X,AlgHom.comp_apply,Polynomial.aeval_X,term,map_zero,zero_add,mul_comm]
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [Point.extend_eval,he,AlgHom.comp_apply]
  change cut K 2 ((p.path.eval b).comp (C t * X)) = _
  apply first_ext
  · rw [res,DualTest.origin_cut,step,dual_origin,coeff_zero_eq_eval_zero,eval_comp,
      eval_mul,eval_X,mul_zero,← Point.specializeAt_eval,p.path_at,p.zero,Point.one_eval,
      Algebra.algebraMap_self_apply]
  · rw [vel,slope_cut,step,dual_slope,Arc.coeff_one_comp_mul,← p.vector_apply]
    rfl

variable {ι : Type} [Fintype ι]

omit [CharP K 2] [Infinite K] in
def combine (v : ι → G.lie) : (ι → K) →ₗ[K] G.lie where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t c := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]; rfl

structure Motion (G : AffineGroup K A) (ι : Type) where
  word : G.Point (MvPolynomial ι K)
  linear : (ι → K) →ₗ[K] G.lie
  first : ∀ c : ι → K,
    Point.extend (MvPolynomial.aeval (fun i => term 0 (c i))) word = step (linear c)

omit [CharP K 2] [Infinite K] [Fintype ι] in
theorem Motion.zero (u : Motion G ι) :
    Point.extend (MvPolynomial.aeval (0 : ι → K)) u.word = 1 := by
  have he : (res K).comp (MvPolynomial.aeval (fun i => term 0 ((0 : ι → K) i))) =
      MvPolynomial.aeval (0 : ι → K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,res_term,MvPolynomial.aeval_X]
    rfl
  rw [← he,← Point.extend_extend,u.first,step_res]

theorem word {a : ι → F.P} (p : ∀ i, F.Parameter (a i)) :
    ∃ u : Motion G ι, u.linear = combine (fun i => (p i).vector) := by
  classical
  have lift (I : Finset ι) : ∃ b : G.Point (MvPolynomial ι K), ∀ c : ι → K,
      Point.extend (MvPolynomial.aeval (fun i => term 0 (c i))) b =
        step (∑ i ∈ I, c i • (p i).vector) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,fun c => by rw [map_one,Finset.sum_empty]; exact (dual_zero G).symm⟩
    | @insert i I hi ih =>
      obtain ⟨b,hb⟩ := ih
      let f : K[X] →ₐ[K] MvPolynomial ι K := Polynomial.aeval (MvPolynomial.X i)
      refine ⟨Point.extend f (p i).path * b,fun c => ?_⟩
      have he : (MvPolynomial.aeval (fun j => term 0 (c j))).comp f =
          Polynomial.aeval (term 0 (c i)) := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply,show f X = _ from Polynomial.aeval_X _,MvPolynomial.aeval_X,
          Polynomial.aeval_X]
      rw [map_mul,hb,Point.extend_extend,he,first_path,Finset.sum_insert hi,step_add]
  obtain ⟨b,hb⟩ := lift Finset.univ
  exact ⟨⟨b,combine (fun i => (p i).vector),hb⟩,rfl⟩

end
end PhaseTwo.Chart
