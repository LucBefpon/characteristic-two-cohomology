import PhaseTwo.ManuscriptChowMotion
import PhaseTwo.ManuscriptChowProductLe
import PhaseTwo.ManuscriptChowResidual

/-!
# Translation identifies scheme-theoretic fibers, with multiplicities
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra.TensorProduct
variable {D : Type} [CommRing D]
    [Algebra F R] [Algebra F D] [Algebra F A] [Algebra F B]

theorem over_kernel {i : R →ₐ[F] A} {z : R →ₐ[F] F} {q : A →ₐ[F] B} :
    Over i z q ↔ fiberIdeal i z ≤ RingHom.ker q := by
  constructor
  · intro h
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change q (i x) = 0
    rw [h,show z x = 0 from hx,map_zero]
  intro h x
  have he : q (i x - algebraMap F A (z x)) = 0 := h (scalar_diff i z x)
  rwa [map_sub,q.commutes,sub_eq_zero] at he

theorem quotient_over (i : R →ₐ[F] A) (z : R →ₐ[F] F) :
    Over i z (Ideal.Quotient.mkₐ F (fiberIdeal i z)) := fun x => by
  rw [← (Ideal.Quotient.mkₐ F (fiberIdeal i z)).commutes,← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (scalar_diff i z x)

namespace Motion
variable (m : Motion F R D)

def eval (z : R →ₐ[F] F) : R ⊗[F] D →ₐ[F] D :=
  Algebra.TensorProduct.lift (m.translated z) (AlgHom.id F D) (fun _ _ => Commute.all _ _)

theorem eval_left (z : R →ₐ[F] F) :
    (m.eval z).comp includeLeft = m.translated z := by
  apply AlgHom.ext
  intro x
  change m.eval z (x ⊗ₜ[F] 1) = _
  rw [eval,lift_tmul,map_one,mul_one]

theorem eval_right (z : R →ₐ[F] F) :
    (m.eval z).comp includeRight = AlgHom.id F D := by
  apply AlgHom.ext
  intro x
  change m.eval z (1 ⊗ₜ[F] x) = x
  rw [eval,lift_tmul,map_one,one_mul,AlgHom.id_apply]

theorem eval_surj (z : R →ₐ[F] F) : Function.Surjective (m.eval z) :=
  fun x => ⟨1 ⊗ₜ[F] x,DFunLike.congr_fun (m.eval_right z) x⟩

theorem eval_ker (z : R →ₐ[F] F) :
    RingHom.ker (m.eval z) = fiberIdeal (m.projection (AlgHom.id F R)) z := by
  let i := m.projection (AlgHom.id F R)
  let q := Ideal.Quotient.mkₐ F (fiberIdeal i z)
  have h := (m.over_iff _ z q).mp (quotient_over i z)
  have he : q = (q.comp includeRight).comp (m.eval z) := by
    apply Algebra.TensorProduct.ext
    · rw [AlgHom.comp_assoc,eval_left]
      exact h
    change q.comp includeRight = ((q.comp includeRight).comp (m.eval z)).comp includeRight
    rw [AlgHom.comp_assoc,eval_right,AlgHom.comp_id]
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [he,AlgHom.comp_apply,show m.eval z x = 0 from hx,map_zero]
  apply over_kernel.mp
  rw [m.over_iff,eval_left,eval_right,AlgHom.comp_id,AlgHom.id_comp]

theorem residual_good [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]
    (I : Ideal R) (x : R) : ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 →
      residual (m.pulled I z) (m.translated z x) = m.pulled (residual I x) z := by
  let := tensor_finiteType (F := F) (A := R) (B := D)
  let j : R →ₐ[F] R ⊗[F] D := includeLeft
  let i := m.projection (AlgHom.id F R)
  let q := Ideal.Quotient.mkₐ F (cut (I.map j) (j x))
  obtain ⟨s,hs,h⟩ := CharTwo.OrbitOpen.generic_basis (q.comp i)
  refine ⟨s,hs,?_⟩
  intro z hz
  have he := residual_image (m.eval_surj z) (m.eval_ker z) (I.map j) (j x) h hz
  have hr : residual (I.map j) (j x) = (residual I x).map j :=
    residual_free (A := R ⊗[F] D) I x
  rw [hr,Ideal.map_mapₐ,Ideal.map_mapₐ] at he
  unfold pulled
  rw [← m.eval_left]
  exact he

end Motion

end
end PhaseTwo.ManuscriptChow
