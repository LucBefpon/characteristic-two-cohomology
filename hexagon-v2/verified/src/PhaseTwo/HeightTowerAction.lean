import PhaseTwo.HeightTower
import PhaseTwo.HeightOrbit

/-! # Equivariance of the tower comparison for all geometric points -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)

variable {E U : Type} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [CommRing U] [Algebra E U] {f : R →+* U} (k : Scalar.Extends K E f)
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
variable {Z : (G.extendField E).AlgebraAction U}
  (hf : ∀ x, Z.ρ (f x) = k.coactionMap A (X.ρ x))

def project (L : Type) [Field L] [Algebra K L] [Algebra L E] [IsScalarTower K L E]
    (p : (G.extendField E).Point E) : (G.extendField L).Point E :=
  (G.restrictPoint L E).symm (G.restrictPoint E E p)

theorem project_eval (p : (G.extendField E).Point E) (a : A) :
    (project L p).eval ((1 : L) ⊗ₜ[K] a) = p.eval ((1 : E) ⊗ₜ[K] a) := by
  rw [project,restrictPoint_symm_eval,map_one,one_mul,restrictPoint_eval]

def elevate (E : Type) [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    (p : (G.extendField L).Point L) : (G.extendField E).Point E :=
  (G.restrictPoint E E).symm
    (Point.extend (IsScalarTower.toAlgHom K L E) (G.restrictPoint L L p))

theorem project_elevate (p : (G.extendField L).Point L) :
    project L (elevate E p) = base E p := by
  apply Point.ext
  apply Scalar.ext L
  intro a
  rw [project_eval,elevate,restrictPoint_symm_eval,map_one,one_mul,Point.extend_eval,
    restrictPoint_eval]
  rfl

theorem compare_coaction (p : (G.extendField E).Point E) (z : R ⊗[K] A) :
    compare h k (Representation.specialize (project L p).eval.toLinearMap (h.coactionMap A z)) =
      Bar.FiniteGroup.slice p.eval.toLinearMap (k.coactionMap A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x a =>
    rw [h.coactionMap_tmul,k.coactionMap_tmul,Bar.FiniteGroup.slice_simple,
      Representation.specialize_tmul,compare_ground,AlgHom.toLinearMap_apply,
      project_eval]
    rfl

include he hf in
theorem compare_simple (p : (G.extendField E).Point E) (c : E) (x : R) :
    compare h k (Y.rep.onTest E (project L p) (c ⊗ₜ[L] e x)) =
      Z.rep.onPoints p (compare h k (c ⊗ₜ[L] e x)) := by
  rw [Representation.onTest_tmul,map_smul,compare_ground,map_smul]
  change c • compare h k (Representation.specialize (project L p).eval.toLinearMap (Y.ρ (e x))) =
    c • Bar.FiniteGroup.slice p.eval.toLinearMap (Z.ρ (f x))
  rw [he,hf,compare_coaction]

include he hf in
theorem compare_action (p : (G.extendField E).Point E) (z : E ⊗[L] S) :
    compare h k (Y.rep.onTest E (project L p) z) = Z.rep.onPoints p (compare h k z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    obtain ⟨s,hs⟩ := h.expand x
    rw [← hs,TensorProduct.tmul_sum,map_sum,map_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul']
      exact compare_simple h k he hf p _ _

include he hf in
theorem compare_slice (p : (G.extendField L).Point L) (b : E →ₗ[L] L) (z : U) :
    (intermediate_extends h k).part b (Z.rep.onPoints (elevate E p) z) =
      Y.rep.onPoints p ((intermediate_extends h k).part b z) := by
  obtain ⟨y,rfl⟩ := (compare h k).surjective z
  rw [← compare_action h k he hf,project_elevate,intermediate_coeff,intermediate_coeff,
    Representation.onTest_base_slice]

include he hf in
theorem compare_elevate (p : (G.extendField L).Point L) (x : S) :
    Z.rep.onPoints (elevate E p) (intermediate h k x) =
      intermediate h k (Y.rep.onPoints p x) := by
  change Z.rep.onPoints (elevate E p) (compare h k ((1 : E) ⊗ₜ[L] x)) =
    compare h k ((1 : E) ⊗ₜ[L] _)
  rw [← compare_action h k he hf,project_elevate,Representation.onTest_base]

end
end PhaseTwo.HeightField
