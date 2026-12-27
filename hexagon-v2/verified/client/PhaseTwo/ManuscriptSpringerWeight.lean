import PhaseTwo.ManuscriptSpringerLeading
import PhaseTwo.ManuscriptSteinbergWeights
import PhaseTwo.ManuscriptSpringerRoot

/-!
# Descent of the infinitesimal weight of a normalized path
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
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

theorem character_mem (i : Lattice r) (t : TorusPoints L r)
    (ht : ∀ j, (t j : L) ∈ D) : (character i t : L) ∈ D := by
  let s : TorusPoints D r := fun j => Units.mk0 ⟨_,ht j⟩
    (fun h => Units.ne_zero (t j) (congrArg Subtype.val h))
  let e := Units.map D.val.toMonoidHom
  have he : e (character i s) = character i t := by
    have hh (j) : e (s j) = t j := Units.ext rfl
    simp only [character,map_prod,map_zpow,hh]
  rw [← he]
  exact (character i s).val.property

def Split (D : IntermediateField K L) (F : (G.extendField L).Flag)
    (y : (G.extendField L).Point L) : Prop :=
  ∀ t : TorusPoints L F.rank, (∀ j, (t j : L) ∈ D) → RationalPoint D (y*F.T.τ t*y⁻¹)

def Transforms (b : F.P) (y : (G.extendField L).Point L)
    (P : (G.extendField L).Point L[X]) : Prop :=
  ∀ t : TorusPoints L F.rank, ∀ x : L, (y*F.T.τ t*y⁻¹) * specializeAt x P * (y*F.T.τ t*y⁻¹)⁻¹ =
    specializeAt ((character b t : L)*x) P

theorem covariance [Infinite L] (hs : Transforms (F := F) b y P) (t : TorusPoints L F.rank)
    (a : L ⊗[K] A) :
    P.eval ((conjugate (y*F.T.τ t*y⁻¹)⁻¹).pull a) =
      (P.eval a).comp (Polynomial.C (character b t : L) * X) := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_mul,eval_C,eval_X,← specializeAt_eval,← specializeAt_eval]
  change ((conjugate (y*F.T.τ t*y⁻¹)⁻¹).point (specializeAt x P)).eval a = _
  rw [conjugate_point]
  change ((y*F.T.τ t*y⁻¹)⁻¹⁻¹ * specializeAt x P * (y*F.T.τ t*y⁻¹)⁻¹).eval a = _
  rw [inv_inv,hs t x]

theorem lie_ext {v w : (G.extendField L).lie}
    (h : ∀ a : A, v.val.lin ((1:L) ⊗ₜ[K] a) = w.val.lin ((1:L) ⊗ₜ[K] a)) : v = w := by
  apply Subtype.ext
  apply Dual.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul c a => rw [← Scalar.smul_one,map_smul,map_smul,h]

theorem eigenspace [IsAlgClosed L] [Algebra.FiniteType K A] [Infinite D] (hD : Split D F y)
    (hs : Transforms (F := F) b y P) (ℓ : L →ₗ[D] L) (hℓ : ℓ 1 = 0)
    (hP : specializeAt 0 P = 1) (hn : 0 < n) (h : Lower D P n) :
    F.T.Weight ((n:ℤ) • b) (localAd y⁻¹ (vector ℓ hℓ hP hn h)) := by
  let : Infinite D.toSubfield := (inferInstance : Infinite D)
  apply CrossSection.weight_of_subfield F.T D.toSubfield
  intro t ht
  have hi : (character b t : L) ∈ D := character_mem b t ht
  have he : localAd (y*F.T.τ t*y⁻¹) (vector ℓ hℓ hP hn h) =
      (character ((n:ℤ) • b) t : L) • vector ℓ hℓ hP hn h := by
    apply lie_ext
    intro a
    rw [localAd,Hom.tangent_apply,read _ _ _ _ _ ((hD t ht).inner a),
      covariance hs,comp_C_mul_X_coeff,character_smul,zpow_natCast,Units.val_pow_eq_pow_val,
      mul_comm,scalar ℓ (pow_mem hi n)]
    rw [← read ℓ hℓ hP hn h (plain D a)]
    rfl
  have hx := congrArg (localAd y⁻¹) he
  rwa [map_smul,← localAd_mul,← mul_assoc,inv_mul_cancel_left,localAd_mul] at hx

end Descent

end
end PhaseTwo.ManuscriptSpringer
