import PhaseTwo.ManuscriptSpringerCurves

/-!
# Dense separable curves imply geometric reducedness and descent of functions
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

variable [Algebra.FiniteType K A] [IsAlgClosed L] [IsReduced (D ⊗[K] A)]
    {e : A →ₐ[K] K} (h : DenseCurves D e)
include h

theorem DenseCurves.ext {z : L ⊗[K] A}
    (hz : ∀ q : L ⊗[K] A →ₐ[L] L[X], Curve D e q → (q z).eval 1 = 0) : z = 0 := by
  apply separate D
  intro ℓ
  apply inc_zero
  apply h
  intro q hq
  rw [hq.endpoint,hz q hq,map_zero]
  rfl

theorem DenseCurves.reduced : IsReduced (L ⊗[K] A) := by
  constructor
  intro z hz
  apply h.ext
  intro q _
  rw [IsNilpotent.eq_zero (hz.map q),eval_zero]

theorem DenseCurves.descend {z : L ⊗[K] A}
    (hz : ∀ q : L ⊗[K] A →ₐ[L] L[X], Curve D e q → (q z).eval 1 ∈ D) :
    ∃ w : D ⊗[K] A, inc D A w = z := by
  obtain ⟨ℓ,hl⟩ := Module.Projective.exists_dual_eq_one D (one_ne_zero : (1:L) ≠ 0)
  refine ⟨project ℓ z,sub_eq_zero.mp (h.ext ?_)⟩
  intro q hq
  rw [map_sub,eval_sub,hq.retract ℓ hl (hz q hq),sub_self]

end Descent

end
end PhaseTwo.ManuscriptSpringer
