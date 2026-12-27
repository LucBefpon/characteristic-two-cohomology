import PhaseTwo.EtaleNeighborhoodDiagonal

/-! # Testing equality of points over the base by the diagonal idempotent -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open Algebra.TensorProduct PhaseTwo.Etale
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]


universe u

theorem diagonal_test {t : S ⊗[R] S} (ht : lmul' R t = 1)
    (hz : ∀ a, lmul' R a = 0 → t * a = 0)
    {T : Type u} [CommRing T] [Algebra R T] (x y : S →ₐ[R] T) :
    IsUnit (Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _) t) ↔ x = y := by
  constructor
  · intro hu
    let l := Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)
    apply AlgHom.ext
    intro s
    let d := s ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] s
    have hd : lmul' R d = 0 := by
      rw [show d = _ from rfl,map_sub,lmul'_apply_tmul,lmul'_apply_tmul,mul_one,one_mul,sub_self]
    have he : l d = 0 := by
      apply hu.mul_left_cancel
      change l t * l d = l t * 0
      rw [← map_mul,hz d hd,map_zero,mul_zero]
    rw [show d = _ from rfl,show l = _ from rfl,map_sub,lift_tmul,lift_tmul,map_one,map_one,
      mul_one,one_mul,sub_eq_zero] at he
    exact he
  rintro rfl
  have he : Algebra.TensorProduct.lift x x (fun _ _ => Commute.all _ _) =
      x.comp (lmul' R) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [lift_tmul,AlgHom.comp_apply,lmul'_apply_tmul,map_mul]
  rw [he,AlgHom.comp_apply,ht,map_one]
  exact isUnit_one

omit [Algebra R S] in
/-- The diagonal is an open and closed immersion, with its exact locus
on all relative test algebras. -/
theorem diagonal {K : Type} [Field K] [Algebra K R] [Algebra K S]
    [Algebra.FiniteType K S] {f : R →ₐ[K] S} (h : Certificate f) :
    letI := f.toRingHom.toAlgebra
    ∃ t : S ⊗[R] S, IsIdempotentElem t ∧ Nonempty (Localization.Away t ≃ₐ[R] S) ∧
      lmul' R t = 1 ∧ (∀ a : S ⊗[R] S, lmul' R a = 0 → t * a = 0) ∧
      ∀ ⦃T : Type u⦄ [CommRing T] [Algebra R T] (x y : S →ₐ[R] T),
      IsUnit (Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _) t) ↔ x = y := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let := Algebra.FiniteType.of_restrictScalars_finiteType K R S
  let := Algebra.FiniteType.isNoetherianRing K S
  have hq : SquareZero R S := (certificate_iff.mp h).2
  obtain ⟨t,ht,hz,hi,he⟩ := diagonal_cut hq
  exact ⟨t,hi,he,ht,hz,fun _ _ _ => diagonal_test ht hz⟩


end
end PhaseTwo.EtaleNeighborhood
