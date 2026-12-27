import PhaseTwo.ChartSwitch
import PhaseTwo.ChartAmbient

/-!
# Ordered products of paths staying in a subgroup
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

variable {ι : Type}

def Inside (u : Motion G ι) (H : Subgroup (G.Point K)) :=
  ∀ x : ι → K, u.atR x ∈ H

theorem paths [Fintype ι] (H : Subgroup (G.Point K)) (v : ι → G.lie)
    (p : ι → G.Point K[X]) (hv : ∀ i t,
      Point.extend (Polynomial.aeval (term 0 t)) (p i) = step (t • v i))
    (hp : ∀ i x, Point.specializeAt x (p i) ∈ H) :
    ∃ u : Motion G ι, u.linear = combine v ∧ Inside u H := by
  classical
  have lift (I : Finset ι) : ∃ b : G.Point (MvPolynomial ι K),
      (∀ c : ι → K, Point.extend (MvPolynomial.aeval (eps c)) b =
        step (∑ i ∈ I, c i • v i)) ∧
      ∀ x : ι → K, Point.extend (MvPolynomial.aeval x) b ∈ H := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨1,fun c => by rw [map_one,Finset.sum_empty]; exact (dual_zero G).symm,
        fun x => by rw [map_one]; exact H.one_mem⟩
    | @insert i I hi ih =>
      obtain ⟨b,hb,hb'⟩ := ih
      let f : K[X] →ₐ[K] MvPolynomial ι K := Polynomial.aeval (MvPolynomial.X i)
      refine ⟨Point.extend f (p i) * b,fun c => ?_,fun x => ?_⟩
      · have he : (MvPolynomial.aeval (eps c)).comp f =
            Polynomial.aeval (term 0 (c i)) := by
          apply Polynomial.algHom_ext
          rw [AlgHom.comp_apply,show f X = _ from Polynomial.aeval_X _,MvPolynomial.aeval_X,
            Polynomial.aeval_X,eps]
        rw [map_mul,hb,Point.extend_extend,he,hv,Finset.sum_insert hi,step_add]
      · have he : (MvPolynomial.aeval x).comp f = Arc.atScalar K (x i) := by
          apply Polynomial.algHom_ext
          rw [AlgHom.comp_apply,show f X = _ from Polynomial.aeval_X _,MvPolynomial.aeval_X,
            Arc.atScalar_eval,eval_X,Algebra.algebraMap_self_apply]
        rw [map_mul,Point.extend_extend,he]
        exact H.mul_mem (hp i _) (hb' x)
  obtain ⟨b,hb,hb'⟩ := lift Finset.univ
  exact ⟨⟨b,combine v,hb⟩,rfl,hb'⟩

variable [CharP K 2] [Infinite K] {F : G.Flag} {a : F.P}

theorem moved_path (n : G.Point K) (p : F.Parameter a) (t : K) :
    Point.extend (Polynomial.aeval (term 0 t)) (p.moved n) =
      step (t • localAd n p.vector) := by
  rw [Flag.Parameter.moved,conjugate_point,map_mul,map_mul,map_inv,extend_base,base_inv,
    inv_inv,first_path,← map_smul,step_ad]

end
end PhaseTwo.Chart
