import PhaseTwo.ManuscriptSpringerSeparable
import PhaseTwo.ManuscriptPicardGalois

/-!
# Coordinates over an intermediate field under conjugation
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

def ground (D : IntermediateField K L) (A : Type) [CommRing A] [Algebra K A] :
    Submodule D (L ⊗[K] A) :=
  Submodule.span D (Set.range (up (K := K) (A := A) L))

theorem plain (D : IntermediateField K L) (a : A) : (1:L) ⊗ₜ[K] a ∈ ground D A :=
  Submodule.subset_span ⟨a,rfl⟩

theorem times {z w : L ⊗[K] A} (hz : z ∈ ground D A) (hw : w ∈ ground D A) :
    z*w ∈ ground D A := by
  unfold ground at *
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b,rfl⟩ := hw
      rw [← map_mul]
      exact plain D _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

def RationalPoint (D : IntermediateField K L) (x : (G.extendField L).Point L) : Prop :=
  ∀ a : A, x.eval ((1:L) ⊗ₜ[K] a) ∈ D

def GroundPoint (D : IntermediateField K L) (x : (G.extendField L).Point (L ⊗[K] A)) : Prop :=
  ∀ a : A, x.eval ((1:L) ⊗ₜ[K] a) ∈ ground D A

theorem RationalPoint.base (h : RationalPoint D y) :
    GroundPoint D (AffineGroup.base (L ⊗[K] A) y) := by
  intro a
  let z : D := ⟨_,h a⟩
  change algebraMap L (L ⊗[K] A) (z : L) ∈ _
  have he : algebraMap L (L ⊗[K] A) (z : L) = z • ((1:L) ⊗ₜ[K] (1:A)) := by
    change _ = (z : L) • ((1:L) ⊗ₜ[K] (1:A))
    rw [Scalar.smul_one]
    rfl
  rw [he]
  exact Submodule.smul_mem _ _ (plain D _)

variable {x z : (G.extendField L).Point (L ⊗[K] A)}

theorem GroundPoint.inv (h : GroundPoint D x) : GroundPoint D x⁻¹ := by
  intro a
  rw [Point.inv_eval,G.extendField_σ]
  exact h _

theorem GroundPoint.mul (h : GroundPoint D x) (k : GroundPoint D z) : GroundPoint D (x*z) := by
  intro a
  rw [← G.restrictPoint_eval,map_mul,Point.mul_eval]
  generalize G.Δ a = u
  induction u using TensorProduct.inductionOn with
  | add r s hr hs => rw [map_add]; exact Submodule.add_mem _ hr hs
  | tmul r s => rw [productMap_apply_tmul]; exact times (h r) (k s)

theorem RationalPoint.inner (h : RationalPoint D y) (a : A) :
    (conjugate y⁻¹).pull ((1:L) ⊗ₜ[K] a) ∈ ground D A := by
  have hg : GroundPoint D (G.extendField L).generic := plain D
  unfold conjugate
  dsimp only
  rw [base_inv,inv_inv]
  exact ((h.base.mul hg).mul h.base.inv) _

end Descent

end
end PhaseTwo.ManuscriptSpringer
