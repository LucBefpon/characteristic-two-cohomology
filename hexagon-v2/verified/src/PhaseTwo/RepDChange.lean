import PhaseTwo.RepDKernel
import CharTwo.VertexOrbitOpenCartesian

/-!
# Faithfully flat base change and nilpotent quotients

A pushout of a nilpotent surjection is a nilpotent surjection. Pushouts
along faithfully flat finitely presented extensions detect equality in
the quotient, too.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

open CharTwo.OrbitOpen
open scoped TensorProduct

theorem pure_change {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] (h : Pure A B) : Pure R (R ⊗[A] B) := by
  intro M _ _ x y he
  let := Module.restrictScalars A R M
  let := IsScalarTower.restrictScalars A R M
  apply h M
  exact (change_one A R B M x).symm.trans
    ((congrArg (change A R B M) he).trans (change_one A R B M y))

theorem fppf_square {i : A →ₐ[K] B} (hi : Fppf i.toRingHom) (p : A →ₐ[K] R) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra K U) (u : R →ₐ[K] U) (v : B →ₐ[K] U),
      Fppf u.toRingHom ∧ Cartesian i p u v := by
  let := i.toAlgebra
  let := p.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq fun k => (p.commutes k).symm
  let : Algebra.FinitePresentation A B := hi.presentation
  have h : Faithful A B := hi.ff
  have hc : Faithful R (R ⊗[A] B) :=
    ⟨Flat.baseChange A R B h.flat,pure_change h.pure⟩
  have he : Fppf (algebraMap R (R ⊗[A] B)) :=
    ⟨faithfullyFlat_algebraMap.mpr hc,
      RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.baseChange R)⟩
  exact ⟨R ⊗[A] B,inferInstance,inferInstance,_,_,he,cartesian_of_tensor i p⟩

theorem isogeny_fppf [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (h : CentralIsogeny π) : Fppf π.pull.toRingHom := by
  let := π.pull.toAlgebra
  let := Algebra.FiniteType.isNoetherianRing K A
  let : Module.Finite A B := h.finite
  exact ⟨h.faithful,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end PhaseTwo.Rep
