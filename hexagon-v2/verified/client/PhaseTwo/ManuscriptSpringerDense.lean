import PhaseTwo.ManuscriptSpringerParameters

/-!
# Dominance of the extended Borel orbit map and the boundary product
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

open MvPolynomial

def Cells.boundary (c : Cells p G ι) : MvPolynomial (ι ⊕ ι) K :=
  ∏ i ∈ c.simple, X (.inr i)

theorem Cells.boundary_ne (c : Cells p G ι) : c.boundary ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _

theorem Cells.eval_boundary (c : Cells p G ι) (t : ι ⊕ ι → K) :
    MvPolynomial.aeval t c.boundary ≠ 0 ↔ ∀ i ∈ c.simple, t (.inr i) ≠ 0 := by
  simp only [boundary,map_prod,aeval_X,Finset.prod_ne_zero_iff]

namespace Parameters
variable {c : Cells p G ι} {x : G.Point K} (d : Parameters c x σ)

theorem descends (hi : Function.Injective d.substitution) :
    Descends d.substitution d.exponent (d.substitution c.boundary) := by
  rw [Cells.boundary,map_prod]
  apply Descends.prod
  intro i hi'
  obtain ⟨a,j,h⟩ := d.simple i hi'
  have he : d.substitution (X (.inr i)) =
      MvPolynomial.C a * X (.inr j) ^ d.exponent := by
    rw [substitution,aeval_X]
    change MvPolynomial.rename Sum.inr (d.change i) = _
    rw [h,map_mul,map_pow,rename_C,rename_X]
  have hz : a ≠ 0 := by
    intro ha
    exact X_ne_zero (Sum.inr i : ι ⊕ ι)
      (hi (by rw [he,ha,map_zero,zero_mul,map_zero]))
  have hc : IsUnit (MvPolynomial.C a : MvPolynomial (ι ⊕ σ) K) :=
    (isUnit_iff_ne_zero.mpr hz).map _
  rw [he]
  refine (Descends.unit _ _ hc).mul ((Descends.indeterminate _ ?_ ?_).pow _)
  · exact MvPolynomial.C a⁻¹ * X (.inr i)
  rw [map_mul,he,← mul_assoc, C_eq_algebraMap,d.substitution.commutes,algebraMap_eq,
    ← map_mul,inv_mul_cancel₀ hz,map_one,one_mul]

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Fact p.Prime] [CharP K p]
    [IsDomain A] [IsDomain (Coord p G)] [Fintype ι]

theorem injective (hs : G.Smooth) (e : Equations p G (Ideal.span (Set.range χ)))
    (he : r + Fintype.card (ι ⊕ ι) ≤ Module.finrank K G.lie) (hx : Incidence.Dense p x) :
    Function.Injective d.substitution := by
  apply force_injective (product c.l c.u).eval _ (ideal p G)
  · rw [ABDimension.polynomial_dimension,Nat.card_eq_fintype_card]
    exact lower hs e he
  intro z hz
  obtain ⟨a,ha,h⟩ := c.big
  refine dense_on_big hx ha (fun g hg => ?_)
  obtain ⟨s,b,hb,hg⟩ := h g hg
  obtain ⟨t,ht⟩ := d.covers hb hg
  rw [ht,←d.pullback]
  change d.substitution ((product c.l c.u).eval z) = 0 at hz
  rw [hz,map_zero]

end Parameters

end
end PhaseTwo.ManuscriptSpringer
