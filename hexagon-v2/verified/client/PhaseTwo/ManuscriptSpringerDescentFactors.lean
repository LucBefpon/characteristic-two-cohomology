import PhaseTwo.ManuscriptSpringerDescentUnits

/-!
# Descent of trivializations through the separable part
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

open PhaseTwo.ManuscriptPicard
variable [Infinite D] {R M : Type} [CommRing R] [Field M] [Algebra R M] [IsFractionRing R M]
    {I J : Submodule R M}

theorem DenseCurves.factors (hIJ : I * J = 1) (f : R →+* A)
    {u : I → L ⊗[K] A} {v : J → L ⊗[K] A}
    (he : ∀ i j, up L (f (ManuscriptPicard.pair hIJ i j)) = u i * v j) :
    ∃ (U : I → D ⊗[K] A) (V : J → D ⊗[K] A),
      ∀ i j, up D (f (ManuscriptPicard.pair hIJ i j)) = U i * V j := by
  obtain ⟨τ,_,x,y,ht⟩ := traced hIJ ((up (K := K) L).toRingHom.comp f) he
  obtain ⟨x₀,y₀,hxy⟩ := pair_nonzero hIJ (e.toRingHom.comp f)
  let c := e (f (ManuscriptPicard.pair hIJ x₀ y₀))
  have hc : c ≠ 0 := hxy
  have hprod : origin L e (v y₀) * origin L e (u x₀) = algebraMap K L c := by
    rw [mul_comm,← map_mul,← he]
    change origin L e ((1:L) ⊗ₜ[K] _) = _
    rw [origin_tmul,one_mul]
  have hp (i j) : ∃ a, up L a = u i * v j := ⟨_,he i j⟩
  have ht' : ∑ i, v (y i) * u (x i) = 1 := by simpa only [mul_comm (v _)] using ht
  choose U hU using fun i => h.parallel (x := x) (y := y) (u := u) (v := v) ht hp i y₀
  choose V hV using fun j => h.parallel (x := y) (y := x) (u := v) (v := u) ht'
    (fun j i => ⟨_,(he i j).trans (mul_comm _ _)⟩) j x₀
  refine ⟨U,fun j => V j * up (K := K) (A := A) D (algebraMap K A c⁻¹),?_⟩
  intro i j
  apply inc_injective D
  have heq (z : A) : inc D A (up D z) = up L z := rfl
  rw [map_mul,map_mul,hU,hV,heq,heq,(up (K := K) (A := A) L).commutes,← mul_assoc,
    mul_mul_mul_comm (u i) _ (v j),← map_mul,hprod,
    ← IsScalarTower.algebraMap_apply K L (L ⊗[K] A),mul_assoc,← map_mul,
    mul_inv_cancel₀ hc,map_one,mul_one,← he]

theorem DenseCurves.trivial [IsGalois K D] (hIJ : I * J = 1) (f : R →+* A)
    {u : I → L ⊗[K] A} {v : J → L ⊗[K] A}
    (he : ∀ i j, up L (f (ManuscriptPicard.pair hIJ i j)) = u i * v j) :
    ∃ (U : I → A) (V : J → A), ∀ i j, f (ManuscriptPicard.pair hIJ i j) = U i * V j := by
  obtain ⟨U,V,hUV⟩ := h.factors hIJ f he
  exact galois_factors (L := D) e h.units_field hIJ f hUV

end Descent

end
end PhaseTwo.ManuscriptSpringer
