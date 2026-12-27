import PhaseTwo.ManuscriptOrbitDoubleRings
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Removing a polynomial parameter from a scheme fiber
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

open Algebra.TensorProduct

section Change

variable (P E D : Type) [CommRing P] [CommRing E] [CommRing D]
    [Algebra P E] [Algebra P D] [Algebra (Polynomial P) D] [IsScalarTower P (Polynomial P) D]

def tensorPolynomial : letI := polyMapAlgebra P E
    Polynomial P ⊗[P] E ≃ₐ[Polynomial P] Polynomial E := by
  letI := polyMapAlgebra P E
  exact
    { __ := ((Algebra.TensorProduct.comm P (Polynomial P) E).trans (polyEquivTensor P E).symm).toRingEquiv
      commutes' := fun p => by
        change (polyEquivTensor P E).symm ((1 : E) ⊗ₜ[P] p) = p.map (algebraMap P E)
        rw [polyEquivTensor_symm_apply_tmul_eq_smul,one_smul] }

def fiberPolynomial : letI := polyMapAlgebra P E
    D ⊗[Polynomial P] Polynomial E ≃ₐ[D] D ⊗[P] E := by
  letI := polyMapAlgebra P E
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D)
    (tensorPolynomial P E).symm).trans (cancelBaseChange P (Polynomial P) D D E)

end Change

variable [Algebra (Polynomial K) L] [IsScalarTower K (Polynomial K) L]

theorem zeroTower (h : algebraMap (Polynomial K) L Polynomial.X = 0) :
    let := Family.point (0 : K)
    IsScalarTower (Polynomial K) K L := by
  let := Family.point (0 : K)
  refine IsScalarTower.of_algebraMap_eq fun p => ?_
  have he : IsScalarTower.toAlgHom K (Polynomial K) L =
      (Algebra.ofId K L).comp (Polynomial.aeval (0 : K)) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,Polynomial.aeval_X,map_zero]
    exact h
  exact DFunLike.congr_fun he p

def zeroFiber (W : Increasing K R) (h : algebraMap (Polynomial K) L Polynomial.X = 0) :
    L ⊗[Polynomial K] W.rees ≃ₐ[L] L ⊗[K] W.Gr := by
  let := Family.point (0 : K)
  letI := zeroTower h
  let j : K ⊗[Polynomial K] W.rees ≃ₐ[K] W.Gr :=
    Family.pointEquiv (S := W.Gr) (0 : K) W.proj
      (by rw [W.scalar_polynomial,Polynomial.aeval_X,map_zero,W.proj_zero_iff])
      W.proj_surjective (fun x hx => by
        rw [W.scalar_polynomial,Polynomial.aeval_X,map_zero,sub_zero]
        exact (W.proj_zero_iff x).mp hx)
  exact (cancelBaseChange (Polynomial K) K L L W.rees).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) j)

end PhaseTwo.ManuscriptOrbit.Double
