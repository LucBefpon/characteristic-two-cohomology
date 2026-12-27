import PhaseTwo.ManuscriptSpringerNormalized
import CharTwo.SymbolPathSubgroup

/-!
# A scalar normalization of every root subgroup over the separable part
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

variable [IsAlgClosed L] [Algebra.FiniteType K A] [IsDomain (L ⊗[K] A)] [Infinite D]

omit [Algebra.FiniteType K A] [IsDomain (L ⊗[K] A)] in
theorem moved (q : F.Parameter b) (c : L) :
    Transforms (F := F) b y (Path.scale (q.moved y) c) := by
  intro t x
  rw [scale_at,scale_at,q.moved_at,q.moved_at,mul_left_comm c (character b t : L),← q.scales]
  simp only [mul_assoc,mul_inv_rev,inv_inv,inv_mul_cancel_left]

theorem rational_root (g : Geometry d) (hb : b ∈ d.roots) (hD : Split D F y)
    (q : F.Parameter b) (hv : PhaseTwo.Manuscript.Forms.Parameter.vector q ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ ∀ t ∈ D, RationalPoint D (y*q.u (c*t)*y⁻¹) := by
  let v := localAd y (PhaseTwo.Manuscript.Forms.Parameter.vector q)
  have hv' : v ≠ 0 := fun h => hv ((localAdEquiv y).injective (h.trans (map_zero _).symm))
  obtain ⟨a,ha⟩ : ∃ a : A, v.val.lin ((1:L) ⊗ₜ[K] a) ≠ 0 := by
    by_contra! h
    exact hv' (lie_ext h)
  let c := (v.val.lin ((1:L) ⊗ₜ[K] a))⁻¹
  let P := Path.scale (q.moved y) c
  have hP : specializeAt 0 P = 1 := by
    rw [show P = _ from rfl,scale_at,mul_zero,q.moved_at,q.zero,mul_one,mul_inv_cancel]
  have hw : F.T.Weight b (localAd y⁻¹ v) := by
    rw [show v = _ from rfl,← localAd_mul,inv_mul_cancel,localAd_one]
    simpa only [Nat.cast_one,one_smul] using!
      (Path.tangent_weight q.scaled (by decide : 0 < 1) (Path.first_flat _))
  have h₁ : (P.eval ((1:L) ⊗ₜ[K] a)).coeff 1 = 1 := by
    rw [show P = _ from rfl,scale_eval,comp_C_mul_X_coeff,pow_one]
    exact mul_inv_cancel₀ ha
  refine ⟨c,inv_ne_zero ha,fun t ht z => ?_⟩
  have hp : specializeAt t P = y*q.u (c*t)*y⁻¹ := by rw [show P = _ from rfl,scale_at,q.moved_at]
  rw [← hp,specializeAt_eval,eval_eq_sum,Polynomial.sum_def]
  exact D.sum_mem fun i _ => D.mul_mem
    (coefficients g hb hD (moved q c) hP hw ha h₁ i z) (pow_mem ht i)

end Descent

end
end PhaseTwo.ManuscriptSpringer
