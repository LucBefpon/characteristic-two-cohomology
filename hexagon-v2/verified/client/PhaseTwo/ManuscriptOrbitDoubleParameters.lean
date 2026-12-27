import PhaseTwo.ManuscriptOrbitDoublePolynomial
import PhaseTwo.ManuscriptOrbitDoubleInvert
import PhaseTwo.ManuscriptOrbitDoubleGeometric

/-!
# All field-valued fibers of the positive and double families

The fiber statement quantifies over every map from the parameter algebra
to a field, in particular the canonical maps to all prime residue fields.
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

section Fibers

variable {P E D : Type} [CommRing P] [CommRing E] [CommRing D] [Algebra P E] [Algebra P D]

def AllFibers (P E : Type) [CommRing P] [CommRing E] [Algebra P E] : Prop :=
  ∀ (L : Type) [Field L] [Algebra P L], Properties L (L ⊗[P] E)

theorem AllFibers.of_equiv (e : D ≃ₐ[P] E) (h : AllFibers P E) : AllFibers P D := by
  intro L _ _
  exact (h L).of_equiv (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e)

theorem AllFibers.poly (h : AllFibers P E) :
    letI := polyMapAlgebra P E
    AllFibers (Polynomial P) (Polynomial E) := by
  intro L _ _
  let : Algebra P L := Algebra.compHom L (algebraMap P (Polynomial P))
  let : IsScalarTower P (Polynomial P) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (h L).of_equiv (fiberPolynomial P E L)

end Fibers

theorem integerTower {g : NatGrading K R} (H : HeightFiltration g) :
    letI := H.heightReesPolyAlgebra
    IsScalarTower K (Polynomial K) H.heightRees := by
  let := H.heightReesPolyAlgebra
  refine IsScalarTower.of_algebraMap_eq fun c => Subtype.ext ?_
  change Polynomial.C (algebraMap K R c) = (Polynomial.C c).map _
  rw [Polynomial.map_C]

def integerParameter {g : NatGrading K R} (H : HeightFiltration g) :
    letI := H.heightReesPolyAlgebra
    H.heightRees ≃ₐ[Polynomial K] H.toIncreasing.rees := by
  letI := H.heightReesPolyAlgebra
  letI := integerTower H
  refine { __ := (integer H).toRingEquiv, commutes' := fun p => ?_ }
  have h : (integer H).toAlgHom.comp (IsScalarTower.toAlgHom K (Polynomial K) H.heightRees) =
      IsScalarTower.toAlgHom K (Polynomial K) H.toIncreasing.rees := by
    apply Polynomial.algHom_ext
    change integer H (algebraMap (Polynomial K) H.heightRees Polynomial.X) =
      algebraMap (Polynomial K) H.toIncreasing.rees Polynomial.X
    have he : algebraMap (Polynomial K) H.heightRees Polynomial.X = H.zHeight :=
      Subtype.ext (Polynomial.map_X _)
    rw [he,integer_z,Increasing.scalar_polynomial,Polynomial.aeval_X]
  exact DFunLike.congr_fun h p

variable [CharP K 2]

theorem all_positive (W : Increasing K R) (ht : W.space (-1) = ⊥)
    (h : Geometric K R) (h' : Geometric K W.Gr) : AllFibers (Polynomial K) W.rees := by
  intro L _ _
  let : Algebra K L := Algebra.compHom L (algebraMap K (Polynomial K))
  let : IsScalarTower K (Polynomial K) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  by_cases hv : algebraMap (Polynomial K) L Polynomial.X = 0
  · exact (h'.at_field L).of_equiv (zeroFiber W hv)
  exact (h.at_field L).of_equiv (nonzeroFiber W (isUnit_iff_ne_zero.mpr hv) ht)

theorem all_polynomial (h : Geometric K R) :
    letI := polyMapAlgebra K R
    AllFibers (Polynomial K) (Polynomial R) := by
  have h0 : AllFibers K R := fun L _ _ => h.at_field L
  exact h0.poly

theorem all_double {g : NatGrading K R} (H : HeightFiltration g) (e : R ≃ₐ[K] S)
    (h : Geometric K R) (h' : Geometric K H.grW) :
    letI := H.doubleReesPolyPolyAlgebra e
    AllFibers (Polynomial (Polynomial K)) (H.doubleRees e) := by
  let := H.heightReesPolyAlgebra
  let := polyMapAlgebra (Polynomial K) H.heightRees
  let := H.doubleReesPolyPolyAlgebra e
  have ht : H.toIncreasing.space (-1) = ⊥ := by
    change (if 0 ≤ (-1 : ℤ) then H.W (-1 : ℤ).toNat else ⊥) = _
    rw [ite_eq_right (by decide)]
  have a := (all_positive H.toIncreasing ht h h').of_equiv (integerParameter H)
  exact a.poly.of_equiv (H.doubleReesEquiv e).symm

end PhaseTwo.ManuscriptOrbit.Double
