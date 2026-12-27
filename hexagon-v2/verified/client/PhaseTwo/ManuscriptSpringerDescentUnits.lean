import PhaseTwo.ManuscriptSpringerSeparate
import PhaseTwo.ManuscriptSubgroupsTransport

/-!
# Scalar units and transport of a normalized generator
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

theorem DenseCurves.units : ScalarUnits L (L ⊗[K] A) := by
  intro z hz
  refine ⟨origin L e z,sub_eq_zero.mp (h.ext ?_)⟩
  intro q hq
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp (hz.map q)
  rw [map_sub,eval_sub,q.commutes,Polynomial.algebraMap_eq,eval_C,← hq.1 z,← ha,
    eval_C,eval_C,sub_self]

omit h [Algebra.FiniteType K A] [IsAlgClosed L] [IsReduced (D ⊗[K] A)] in
theorem inc_origin (z : D ⊗[K] A) (e : A →ₐ[K] K) :
    origin L e (inc D A z) = (origin D e z : L) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,IntermediateField.coe_add]
  | tmul c a => rw [inc_tmul,origin_tmul,origin_tmul];rfl

theorem DenseCurves.units_field : ScalarUnits D (D ⊗[K] A) := by
  intro z hz
  obtain ⟨c,hc⟩ := h.units _ (hz.map (inc D A).toRingHom)
  change inc D A z = algebraMap L (L ⊗[K] A) c at hc
  refine ⟨origin D e z,inc_injective D ?_⟩
  have hce : c = (origin D e z : L) := by
    rw [← inc_origin,hc,(origin L e).commutes,Algebra.algebraMap_self_apply]
  rw [hc,hce]
  exact (inc_tmul (origin D e z) (1:A)).symm

theorem DenseCurves.parallel [Infinite D] {κ τ : Type} [Fintype τ]
    {u : ι → L ⊗[K] A} {v : κ → L ⊗[K] A} {x : τ → ι} {y : τ → κ}
    (ht : ∑ i, u (x i)*v (y i) = 1) (hp : ∀ i j, ∃ a, up L a = u i * v j)
    (i : ι) (j : κ) :
    ∃ w : D ⊗[K] A, inc D A w = u i * algebraMap L (L ⊗[K] A) (origin L e (v j)) := by
  apply h.descend
  intro q hq
  have ht' : ∑ i, (q ∘ u) (x i) * (q ∘ v) (y i) = 1 := by
    simp only [Function.comp_apply,← map_mul,← map_sum,ht,map_one]
  have he (a b) : (q ∘ u) a * (q ∘ v) b ∈ (mapRingHom (algebraMap D L)).range := by
    obtain ⟨c,hc⟩ := hp a b
    rw [Function.comp_apply,Function.comp_apply,← map_mul,← hc]
    apply polynomial_range
    intro t
    exact ⟨⟨_,hq.2 c t t.property⟩,rfl⟩
  obtain ⟨c,hc⟩ := ends ht' he i j
  rw [map_mul,eval_mul,q.commutes,Polynomial.algebraMap_eq,eval_C,← hq.1 (v j)]
  simp only [Function.comp_apply] at hc
  rw [← hc]
  exact c.property

end Descent

end
end PhaseTwo.ManuscriptSpringer
