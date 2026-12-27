import PhaseTwo.ManuscriptLateMixedChange

/-! # Corollary 12.5, undoing the scalar twist on a polynomial presentation -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.Vertex CharTwo.Vertex.Injective
attribute [local instance] tensor_finiteType
variable [CharP K 2] [IsAlgClosed K] {σ ι : Type}

def Coeff (σ K : Type) [CommRing K] := MvPolynomial σ K
instance : CommRing (Coeff σ K) := inferInstanceAs (CommRing (MvPolynomial σ K))

instance : Algebra K (Coeff σ K) :=
  ((algebraMap K (MvPolynomial σ K)).comp (frobeniusEquiv K 2).symm.toRingHom).toAlgebra

def adjust : MvPolynomial σ K ≃ₐ[K] Coeff σ K where
  __ := MvPolynomial.mapEquiv σ (frobeniusEquiv K 2).symm
  commutes' c := MvPolynomial.map_C _ c

theorem coefficients [Fintype ι] [Fintype σ]
    [Algebra (MvPolynomial σ K) (Untwist K R)]
    [IsScalarTower K (MvPolynomial σ K) (Untwist K R)]
    (b : Module.Basis ι (MvPolynomial σ K) (Untwist K R))
    (p : Untwist K R →ₗ[MvPolynomial σ K] MvPolynomial σ K)
    (hp : Function.Bijective (Coind.adjoint (A := Untwist K R) p)) : Stable K R := by
  let : Algebra (Coeff σ K) R :=
    inferInstanceAs (Algebra (MvPolynomial σ K) (Untwist K R))
  let : IsScalarTower K (Coeff σ K) R := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    let u := frobeniusEquiv K 2
    change algebraMap K R c = Untwist.val (algebraMap (MvPolynomial σ K) (Untwist K R)
      (algebraMap K (MvPolynomial σ K) (u.symm c)))
    rw [← IsScalarTower.algebraMap_apply,Untwist.algebraMap_eq,Untwist.val_of]
    exact congrArg (algebraMap K R) (u.apply_symm_apply c).symm
  have h : Stable K (Coeff σ K) := Stable.of_iso adjust.symm (Stable.poly σ)
  exact h.up (S := R) b p hp

end
end PhaseTwo.ManuscriptLate.Mixed
