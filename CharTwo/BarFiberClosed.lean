import CharTwo.BarFiberBasic

/-!
# Closed fibers and rational parameters
The residue-field identification is a polynomial-algebra equivalence.
It specializes the universal coordinate to the specified scalar.
Tensoring leaves the given family factor unchanged.
-/
namespace CharTwo.Family
noncomputable section
open scoped TensorProduct
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {K R : Type} [Field K] [CommRing R] [Algebra (Polynomial K) R]

variable (P : PrimeSpectrum (Polynomial K)) (c : K) (hc : P.asIdeal = Ideal.span {X-C c})

def pointResidue :
    letI := point c
    P.asIdeal.ResidueField ≃ₐ[Polynomial K] K := by
  letI := point c
  have h : P.asIdeal = RingHom.ker (algebraMap (Polynomial K) K) := hc.trans (point_kernel c).symm
  have hu : P.asIdeal.primeCompl ≤
      Submonoid.comap (algebraMap (Polynomial K) K) (IsUnit.submonoid K) := by
    intro a ha
    change IsUnit (algebraMap (Polynomial K) K a)
    exact isUnit_iff_ne_zero.mpr fun he => (Ideal.mem_primeCompl_iff.mp ha)
      (h.symm ▸ RingHom.mem_ker.mpr he)
  let f : P.asIdeal.ResidueField →ₐ[Polynomial K] K := {
    __ := Ideal.ResidueField.lift P.asIdeal (algebraMap (Polynomial K) K) h.le hu
    commutes' := Ideal.ResidueField.lift_algebraMap _ _ _ _ }
  exact AlgEquiv.ofBijective f ⟨f.injective,fun a => by
    obtain ⟨p,rfl⟩ := point_surjective c a
    exact ⟨_,f.commutes p⟩⟩

theorem pointResidue_map (p : Polynomial K) :
    pointResidue P c hc (algebraMap (Polynomial K) P.asIdeal.ResidueField p) = aeval c p := by
  let := point c
  exact (pointResidue P c hc).commutes p

theorem pointResidue_X :
    pointResidue P c hc (algebraMap (Polynomial K) P.asIdeal.ResidueField X) = c := by
  rw [pointResidue_map,aeval_X]

def closedFiberEquiv (R : Type) [CommRing R] [Algebra (Polynomial K) R] :
    fiberAt R P ≃+* fiberPoint R c :=
  letI := point c
  (Algebra.TensorProduct.congr (R := Polynomial K) (S := Polynomial K) (pointResidue P c hc)
    (AlgEquiv.refl : R ≃ₐ[Polynomial K] R)).toRingEquiv

theorem closedFiberEquiv_tmul (a : P.asIdeal.ResidueField) (x : R) :
    letI := point c
    closedFiberEquiv P c hc R (a ⊗ₜ[Polynomial K] x) =
      pointResidue P c hc a ⊗ₜ[Polynomial K] x := rfl

theorem closedFiberEquiv_map (p : Polynomial K) (x : R) :
    letI := point c
    closedFiberEquiv P c hc R ((algebraMap (Polynomial K) P.asIdeal.ResidueField p) ⊗ₜ[Polynomial K] x) =
      (aeval c p) ⊗ₜ[Polynomial K] x := by
  let := point c
  rw [closedFiberEquiv_tmul, pointResidue_map]

theorem closedFiberEquiv_one (x : R) :
    letI := point c
    closedFiberEquiv P c hc R ((1 : P.asIdeal.ResidueField) ⊗ₜ[Polynomial K] x) =
      (1 : K) ⊗ₜ[Polynomial K] x := by
  let := point c
  rw [closedFiberEquiv_tmul,map_one]

end
end CharTwo.Family
