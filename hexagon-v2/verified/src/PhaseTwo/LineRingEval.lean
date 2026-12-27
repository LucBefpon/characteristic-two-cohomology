import PhaseTwo.DPointwiseKernel

/-! # Polynomial parameters and detection over arbitrary reduced test algebras -/
namespace PhaseTwo.LineRing
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]

def sample (v : R →ₐ[K] S) (t : S) : R[X] →ₐ[K] S :=
  eval₂AlgHom v t fun _ => Commute.all _ _

theorem sample_C (v : R →ₐ[K] S) (t : S) (a : R) : sample v t (C a) = v a :=
  eval₂_C _ _

theorem sample_X (v : R →ₐ[K] S) (t : S) : sample v t X = t :=
  eval₂_X _ _

theorem sample_comp (v : R →ₐ[K] S) (w : S →ₐ[K] T) (t : S) :
    w.comp (sample v t) = sample (w.comp v) (w t) := by
  apply Polynomial.algHom_ext'
  · exact AlgHom.ext fun a => by simp only [AlgHom.comp_apply,CAlgHom_apply,sample_C]
  rw [AlgHom.comp_apply,sample_X,sample_X]

theorem change_sample (v : R →ₐ[K] S) (w : S →ₐ[K] T) (t : T) :
    (sample w t).comp (mapAlgHom v) = sample (w.comp v) t := by
  apply Polynomial.algHom_ext'
  · apply AlgHom.ext
    intro a
    change sample w t ((C a).map v.toRingHom) = sample _ _ (C a)
    rw [Polynomial.map_C,sample_C,sample_C]
    rfl
  change sample w t ((X : R[X]).map v.toRingHom) = _
  rw [Polynomial.map_X,sample_X,sample_X]

theorem detects [CharP K 2] [IsReduced R] {x y : R}
    (h : ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
      (v : R →ₐ[K] L), v x = v y) : x = y := by
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply CoverField.nil_of_fields
  intro D _ u
  let L := AlgebraicClosure D
  let v := (algebraMap D L).comp u
  let := (v.comp (algebraMap K R)).toAlgebra
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let w : R →ₐ[K] L := { v with commutes' := fun _ => rfl }
  apply (algebraMap D L).injective
  rw [map_zero]
  change w (x-y) = 0
  rw [map_sub,h L w,sub_self]

end
end PhaseTwo.LineRing
