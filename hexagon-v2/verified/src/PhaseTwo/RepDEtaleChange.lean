import PhaseTwo.RepDScalarDescent

/-!
# Infinitesimal lifting and scalar extension

The lifting property over the larger field is the original lifting
property tested on algebras admitting a map from the larger field.
The chosen map into the lifting ring determines the structure on
the quotient.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [CommRing S] [CommRing T]

open _root_.PhaseTwo.Clauses
open Algebra.TensorProduct
variable (L : Type) [Field L] [Algebra K L]

open _root_.PhaseTwo.Etale
variable {f : A →ₐ[K] B} [Algebra K R] [Algebra K S] [Algebra K T]


theorem lifts_extensionMap (h : Lifts f) : Lifts (extensionMap L f) := by
  intro D E _ _ _ _ z hz hn a b he
  let := Algebra.compHom D (algebraMap K L)
  let := Algebra.compHom E (algebraMap K L)
  let : IsScalarTower K L D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : (z.restrictScalars K).comp (Scalar.restrict L a) = (Scalar.restrict L b).comp f := by
    apply AlgHom.ext
    intro x
    have e := DFunLike.congr_fun he ((1 : L) ⊗ₜ[K] x)
    rw [AlgHom.comp_apply,AlgHom.comp_apply,extensionMap_right] at e
    exact e
  obtain ⟨u,⟨hu,hf⟩,h₁⟩ := h (z := z.restrictScalars K) hz hn _ _ hc
  refine ⟨Scalar.extend L u,⟨?_,?_⟩,?_⟩
  · apply Scalar.ext L
    intro x
    rw [AlgHom.comp_apply,Scalar.extend_one]
    exact DFunLike.congr_fun hu x
  · apply Scalar.ext L
    intro x
    rw [AlgHom.comp_apply,extensionMap_right,Scalar.extend_one]
    exact DFunLike.congr_fun hf x
  rintro v ⟨hv,hv'⟩
  have e : Scalar.restrict L v = u := by
    apply h₁
    constructor
    · exact AlgHom.ext fun x => DFunLike.congr_fun hv ((1 : L) ⊗ₜ[K] x)
    apply AlgHom.ext
    intro x
    have e := DFunLike.congr_fun hv' ((1 : L) ⊗ₜ[K] x)
    rw [AlgHom.comp_apply,extensionMap_right] at e
    exact e
  apply Scalar.ext L
  intro x
  rw [Scalar.extend_one]
  exact DFunLike.congr_fun e x

variable {L} {z : R →ₐ[K] S}

theorem lifts_over_extension (h : Lifts (extensionMap L f)) (i : L →ₐ[K] R)
    (hz : Function.Surjective z) (hn : IsNilpotent (RingHom.ker z))
    (a : A →ₐ[K] R) (b : B →ₐ[K] S) (he : z.comp a = b.comp f) :
    ∃! u : B →ₐ[K] R, z.comp u = b ∧ u.comp f = a := by
  let := i.toRingHom.toAlgebra
  let := (z.comp i).toRingHom.toAlgebra
  let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun k => ((z.comp i).commutes k).symm
  let q : R →ₐ[L] S := { z.toRingHom with commutes' := fun _ => rfl }
  have hc : q.comp (Scalar.extend L a) = (Scalar.extend L b).comp (extensionMap L f) := by
    apply Scalar.ext L
    intro x
    rw [AlgHom.comp_apply,AlgHom.comp_apply,extensionMap_right,Scalar.extend_one,Scalar.extend_one]
    exact DFunLike.congr_fun he x
  obtain ⟨u,⟨hu,hf⟩,h₁⟩ := h (z := q) hz hn _ _ hc
  refine ⟨Scalar.restrict L u,⟨?_,?_⟩,?_⟩
  · apply AlgHom.ext
    intro x
    have e := DFunLike.congr_fun hu ((1 : L) ⊗ₜ[K] x)
    rw [Scalar.extend_one] at e
    exact e
  · apply AlgHom.ext
    intro x
    have e := DFunLike.congr_fun hf ((1 : L) ⊗ₜ[K] x)
    rw [AlgHom.comp_apply,extensionMap_right,Scalar.extend_one] at e
    exact e
  rintro v ⟨hv,hv'⟩
  have e : Scalar.extend L v = u := by
    apply h₁
    constructor
    · apply Scalar.ext L
      intro x
      rw [AlgHom.comp_apply,Scalar.extend_one,Scalar.extend_one]
      exact DFunLike.congr_fun hv x
    apply Scalar.ext L
    intro x
    rw [AlgHom.comp_apply,extensionMap_right,Scalar.extend_one,Scalar.extend_one]
    exact DFunLike.congr_fun hv' x
  apply AlgHom.ext
  intro x
  rw [← e,Scalar.restrict_eval,Scalar.extend_one]

end PhaseTwo.Rep
