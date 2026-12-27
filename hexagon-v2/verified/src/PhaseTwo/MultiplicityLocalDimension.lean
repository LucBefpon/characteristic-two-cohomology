import PhaseTwo.MultiplicityLocalGraded
import CharTwo.VertexOrbitRankTangent
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Zariski tangent spaces and first-order jets

The tangent space is the library's space of actual derivations at the
point. The first-jet linear forms vanishing on 1 identify with it.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

open CharTwo.AffineGroup.OrbitRank
variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}

theorem point_rational (x : R →ₐ[K] K) : Rational K (RingHom.ker x) := by
  intro a
  refine ⟨x a,?_⟩
  rw [RingHom.mem_ker,map_sub,x.commutes,Algebra.algebraMap_self_apply,sub_self]

theorem point_surj (x : R →ₐ[K] K) : Function.Surjective x :=
  fun c => ⟨algebraMap K R c,(x.commutes c).trans (Algebra.algebraMap_self_apply _)⟩

theorem point_hilbert_one (x : R →ₐ[K] K) : hilbertSamuel K (RingHom.ker x) 1 = 1 := by
  have he := (Ideal.quotientKerAlgEquivOfSurjective (point_surj x)).toLinearEquiv.finrank_eq
  rw [finrank_self] at he
  rw [hilbertSamuel,pow_one,he,Int.natCast_one]

def unitEval (x : R →ₐ[K] K) : Module.Dual K (Jets x 1) →ₗ[K] K where
  toFun l := l 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unitEval_surj (x : R →ₐ[K] K) : Function.Surjective (unitEval x) := by
  intro c
  refine ⟨c • (residue x 1).toLinearMap,?_⟩
  change c * residue x 1 1 = c
  rw [map_one,mul_one]

def linearTangent (x : R →ₐ[K] K) : (unitEval x).ker →ₗ[K] tangentSpace x where
  toFun l := ⟨l.val.comp (jet x 1).toLinearMap,by
    let v := l.val.comp (jet x 1).toLinearMap
    have h₁ : v 1 = 0 := by
      change l.val (jet x 1 1) = 0
      rw [map_one]
      exact l.property
    intro a b
    let c := algebraMap K R
    have hm (r : R) : r - c (x r) ∈ RingHom.ker x := by
      rw [RingHom.mem_ker,map_sub,show x (c (x r)) = x r from x.commutes _,sub_self]
    have hz : v ((a - c (x a)) * (b - c (x b))) = 0 := by
      change l.val (jet x 1 _) = 0
      rw [(jet_eq_zero x _ _).mpr (by
        rw [pow_succ,pow_one]
        exact Ideal.mul_mem_mul (hm a) (hm b)),map_zero]
    have hei : a*b = (a - c (x a))*(b - c (x b)) + x a • b + x b • a -
        (x a*x b) • (1 : R) := by
      unfold c
      rw [Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul]
      ring
    change v (a*b) = x a * v b + x b * v a
    rw [hei,map_sub,map_add,map_add,hz,map_smul,map_smul,map_smul,h₁,smul_zero,
      zero_add,sub_zero,smul_eq_mul,smul_eq_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem linearTangent_bijective (x : R →ₐ[K] K) : Function.Bijective (linearTangent x) := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := jet_surj x 1 z
    exact congrArg (fun d : tangentSpace x => d.val a) h
  intro v
  have hv : v.val 1 = 0 := by
    have h := v.property 1 1
    simp only [one_mul,map_one x] at h
    exact add_left_cancel ((add_zero _).trans h) |>.symm
  have hker : ((RingHom.ker x)^(1+1)).restrictScalars K ≤ v.val.ker := by
    intro a ha
    change a ∈ (RingHom.ker x)^(1+1) at ha
    rw [pow_succ,pow_one] at ha
    change v.val a = 0
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro r hr s hs
      rw [v.property,show x r = 0 from hr,show x s = 0 from hs,zero_mul,zero_mul,zero_add]
    intro r s hr hs
    rw [map_add,hr,hs,zero_add]
  let l : Module.Dual K (Jets x 1) := Submodule.liftQ _ v.val hker
  have hl : l ∈ (unitEval x).ker := by
    change l 1 = 0
    rw [← map_one (jet x 1)]
    exact hv
  exact ⟨⟨l,hl⟩,rfl⟩

theorem point_hilbert_two [Algebra.FiniteType K R] (x : R →ₐ[K] K) :
    hilbertSamuel K (RingHom.ker x) 2 = 1 + (finrank K (tangentSpace x) : ℤ) := by
  let : Module.Finite K (Jets x 1) := (point_rational x).finite 2
  let e := LinearEquiv.ofBijective _ (linearTangent_bijective x)
  have h := (unitEval x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective _ (unitEval_surj x),finrank_top,finrank_self,
    e.finrank_eq,Subspace.dual_finrank_eq] at h
  change (finrank K (Jets x 1) : ℤ) = _
  omega

end
end PhaseTwo.Multiplicity
