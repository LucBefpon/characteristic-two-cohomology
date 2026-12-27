import PhaseTwo.ManuscriptSpringerProjection

/-!
# The first coefficient outside the separable field defines a tangent vector
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

open KernelField CharTwo.AffineGroup.Point
variable (ℓ : L →ₗ[D] L) (hℓ : ℓ 1 = 0)

def Lower (D : IntermediateField K L) (P : (G.extendField L).Point L[X]) (n : ℕ) : Prop :=
  ∀ a : A, ∀ i < n, (P.eval ((1:L) ⊗ₜ[K] a)).coeff i ∈ D

def term (P : (G.extendField L).Point L[X]) (n : ℕ) : A →ₗ[K] L :=
  (ℓ.restrictScalars K).comp (((lcoeff L n).restrictScalars K).comp
    ((P.eval.restrictScalars K).comp (up (K := K) L)).toLinearMap)

variable (hP : specializeAt 0 P = 1) (hn : 0 < n) (h : Lower D P n)

theorem zero_coordinate (hP : specializeAt 0 P = 1) (a : A) :
    (P.eval ((1:L) ⊗ₜ[K] a)).coeff 0 = algebraMap K L (G.ε a) := by
  rw [coeff_zero_eq_eval_zero,← specializeAt_eval,hP,Point.one_eval,G.extendField_ε,Algebra.algebraMap_self_apply]

include hℓ hP hn h in
theorem derive : DerivesAt (1 : G.Point L) (term ℓ P n) := by
  intro a b
  change ℓ ((P.eval ((1:L) ⊗ₜ[K] (a*b))).coeff n) =
    algebraMap K L (G.ε a) * ℓ ((P.eval ((1:L) ⊗ₜ[K] b)).coeff n) +
    algebraMap K L (G.ε b) * ℓ ((P.eval ((1:L) ⊗ₜ[K] a)).coeff n)
  rw [← one_mul (1:L),← tmul_mul_tmul,map_mul,derivative ℓ hℓ hn (h a) (h b),
    zero_coordinate hP,zero_coordinate hP,one_mul]

def vector (hℓ : ℓ 1 = 0) (hP : specializeAt 0 P = 1) (hn : 0 < n) (h : Lower D P n) :
    (G.extendField L).lie := by
  let q := liftVector L (AlgHom.id K L) (term ℓ P n)
  have hq : DerivesAt (1 : (G.extendField L).Point L) q :=
    liftVector_derives L (AlgHom.id K L) (derive ℓ hℓ hP hn h)
  exact ⟨Dual.ofLin _ q,hq.specialize (LinearMap.id (R := L))⟩

theorem read {a : L ⊗[K] A} (ha : a ∈ ground D A) :
    (vector ℓ hℓ hP hn h).val.lin a = ℓ ((P.eval a).coeff n) := by
  unfold ground at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    change liftVector L (AlgHom.id K L) (term ℓ P n) ((1:L) ⊗ₜ[K] b) = _
    rw [liftVector_apply]
    rfl
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,map_add,coeff_add,map_add,hu,hv]
  | smul c u _ hu =>
    change (vector ℓ hℓ hP hn h).val.lin ((c:L) • u) = ℓ ((P.eval ((c:L) • u)).coeff n)
    rw [map_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,hu]
    exact (map_smul ℓ c _).symm

end Descent

end
end PhaseTwo.ManuscriptSpringer
