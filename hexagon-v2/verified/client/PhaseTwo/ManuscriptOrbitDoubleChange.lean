import PhaseTwo.ManuscriptOrbitDoubleParameters

/-!
# Transport of the total ring and the graded special fiber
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

open CharTwo.Extension.TangentAndRees.HeightFiltration

def coeffEquiv (e : R ≃ₐ[K] S) : letI := polyMapAlgebra K R
    letI := polyMapAlgebra K S
    Polynomial R ≃ₐ[Polynomial K] Polynomial S := by
  letI := polyMapAlgebra K R
  letI := polyMapAlgebra K S
  refine { __ := polyMapRingEquiv e.toRingEquiv, commutes' := fun p => ?_ }
  change (p.map (algebraMap K R)).map e.toRingHom = p.map (algebraMap K S)
  rw [Polynomial.map_map]
  exact congrArg (fun f => p.map f) (RingHom.ext e.commutes)

theorem polynomialTower (K R : Type) [Field K] [CommRing R] [Algebra K R] :
    letI := polyMapAlgebra K R
    IsScalarTower K (Polynomial K) (Polynomial R) := by
  let := polyMapAlgebra K R
  refine IsScalarTower.of_algebraMap_eq fun k => ?_
  exact (Polynomial.map_C (algebraMap K R)).symm

theorem Properties.poly_equiv (e : R ≃ₐ[K] S) (h : Properties K (Polynomial S)) :
    Properties K (Polynomial R) := by
  let := polyMapAlgebra K R
  let := polyMapAlgebra K S
  let := polynomialTower K R
  let := polynomialTower K S
  exact h.of_equiv ((coeffEquiv e).restrictScalars K)

variable {g : NatGrading K R} (H : HeightFiltration g) (e : R ≃ₐ[K] S)

theorem positiveTower : letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    IsScalarTower K (Polynomial (Polynomial K)) (Polynomial H.heightRees) := by
  let := H.heightReesPolyAlgebra
  let := polyMapAlgebra (Polynomial K) H.heightRees
  let := integerTower H
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change Polynomial.C (algebraMap K H.heightRees c) =
    (Polynomial.C (Polynomial.C c)).map (algebraMap (Polynomial K) H.heightRees)
  rw [Polynomial.map_C,IsScalarTower.algebraMap_apply K (Polynomial K) H.heightRees]
  rfl

theorem doubleTower : letI := H.doubleReesPolyPolyAlgebra e
    IsScalarTower K (Polynomial (Polynomial K)) (H.doubleRees e) := by
  let := H.doubleReesPolyPolyAlgebra e
  refine IsScalarTower.of_algebraMap_eq fun c => Subtype.ext ?_
  change Polynomial.C (algebraMap K (Family.Rees K (g.inducedFilt e)) c) =
    Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap K (Family.Rees K (g.inducedFilt e))))
      (Polynomial.C (Family.t K (g.inducedFilt e))) (Polynomial.C (Polynomial.C c))
  rw [Polynomial.eval₂_C]
  exact (Polynomial.map_C (algebraMap K (Family.Rees K (g.inducedFilt e)))).symm

theorem double_properties (h : Properties K (Polynomial H.toIncreasing.rees)) :
    Properties K (H.doubleRees e) := by
  let := H.heightReesPolyAlgebra
  let := polyMapAlgebra (Polynomial K) H.heightRees
  let := H.doubleReesPolyPolyAlgebra e
  let := positiveTower H
  let := doubleTower H e
  exact (h.poly_equiv (integer H)).of_equiv ((H.doubleReesEquiv e).symm.restrictScalars K)

theorem rees_properties (g : NatGrading K R) (h : Properties K (Polynomial R)) :
    Properties K (Family.Rees K (g.inducedFilt e)) := by
  let := polyMapAlgebra K R
  let := polynomialTower K R
  exact h.of_equiv ((g.constantReesEquiv e).symm.restrictScalars K)

variable {D : Type} [CommRing D] [Algebra K D]

def modZ (f : H.grW ≃ₐ[K] D) (l : NatGrading K D) :
    letI := H.doubleReesPolyTAlgebra e
    (H.doubleRees e ⧸ Ideal.span ({H.zDouble e} : Set (H.doubleRees e))) ≃ₐ[Polynomial K]
      Family.Rees K l.selfFilt := by
  letI := polyMapAlgebra K H.grW
  letI := polyMapAlgebra K D
  letI := H.doubleReesPolyTAlgebra e
  exact (H.doubleReesModZEquivPolyGrW e).trans ((coeffEquiv (R := H.grW) (S := D) f).trans l.selfConstantReesEquiv)

end PhaseTwo.ManuscriptOrbit.Double
