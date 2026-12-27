import PhaseTwo.ManuscriptPicardContract
import PhaseTwo.ManuscriptOrbitDoubleDegree
import PhaseTwo.HeightKernelWitness

/-!
# A contraction on the ordinary invariant algebra of a Lie closure

The connected grading can be used before taking the inverse twist.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo.Extension.TangentAndRees

variable (g : NatGrading K R)

def expansion (a : R) : R[X] :=
  ∑ i ∈ (g.decompose a).choose, monomial i (g.proj i a)

theorem expansion_coeff (a : R) (k : ℕ) :
    (expansion g a).coeff k = g.proj k a := by
  rw [expansion,finsetSum_coeff,Finset.sum_eq_single k]
  · rw [coeff_monomial,Finsupp.single_eq_same]
  · intro i _ h
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right h]
  intro hk
  rw [coeff_monomial,Finsupp.single_eq_same]
  exact g.proj_eq_zero_of_notMem (g.decompose a).choose_spec hk

theorem expansion_mul (a b : R) :
    expansion g (a*b) = expansion g a * expansion g b := by
  ext k
  rw [expansion_coeff,g.proj_mul_eq k a b _ _ (g.decompose a).choose_spec
    (g.decompose b).choose_spec,expansion,expansion,Finset.sum_mul,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [monomial_mul_monomial,coeff_monomial,Finsupp.single_apply]
  split_ifs <;> first | rfl | omega

def gradingMap : R →ₐ[K] R[X] where
  toFun := expansion g
  map_one' := by ext i; rw [expansion_coeff,g.proj_one,coeff_one]
  map_zero' := by ext i; rw [expansion_coeff,map_zero,coeff_zero]
  map_add' a b := by ext i; rw [expansion_coeff,map_add,coeff_add,expansion_coeff,expansion_coeff]
  map_mul' := expansion_mul g
  commutes' c := by
    ext i
    rw [expansion_coeff,g.proj_algebraMap,Polynomial.algebraMap_apply,coeff_C]

theorem grading_one (a : R) : (gradingMap g a).eval 1 = a := by
  change (expansion g a).eval 1 = a
  rw [expansion,eval_finsetSum]
  simpa only [eval_monomial,one_pow,mul_one] using (g.decompose a).choose_spec

theorem grading_zero (a : R) : (gradingMap g a).eval 0 = g.proj 0 a := by
  rw [← coeff_zero_eq_eval_zero]
  exact expansion_coeff g a 0

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood

variable {A : Type} [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.ManuscriptOrbit.Double

theorem graded_zero (red : G.Reductive) (x : Null G) (a : lieRing red x) :
    ∃ c : K, (gradingMap (ordinary red x) a).eval 0 = algebraMap K _ c := by
  rw [grading_zero]
  have h := (ordinary red x).proj_mem_degSpace 0 a
  rw [ordinary_space,polynomial_lift] at h
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨z,rfl⟩ := G.barExt.surjective b
  obtain ⟨c,hc⟩ := HeightKernel.degree_zero_scalar ((G.barExt_mem_iff 0 z).mp hb)
  exact ⟨c,by rw [← he,hc,AlgEquiv.commutes,AlgHom.commutes]⟩

end PhaseTwo.ManuscriptPicard
