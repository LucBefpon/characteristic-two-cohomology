import PhaseTwo.ManuscriptEarlyTateHeight
import CharTwo.SymbolBiOrderDetection

/-! # The exact sequence at each printed Tate stage in Proposition 3.5 -/

namespace PhaseTwo.Manuscript.PeterWeyl
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (d : F.Data) (red : G.Reductive)

/-- Include the negative stages, in particular the stage below zero. -/
theorem stage_height (m : ℤ) :
    Untwist.sub (stage d m).image = d.W (G.tateUntwist red.smooth).rep m := by
  by_cases hm : m < 0
  · apply le_antisymm
    · change _ ≤ d.W (G.tateAction.untwist red.smooth (G.tate_factors red.smooth)).rep m
      rw [d.untwist_height]
      exact fun _ hx => stage_in_level (d.orderSectionData red) _ hx
    · rw [(d.tateRows red).W_negative hm]
      exact bot_le
  have h := (proposition3_5_height d red m.toNat).2.1
  rwa [Int.toNat_of_nonneg (le_of_not_gt hm)] at h

/-- After the inverse Frobenius twist, the natural successive quotient is
the sum of the actual induced representations of the indicated height.
The product here is over a finite row. The map is equivariant for left
translation on each space of sections. -/
theorem proposition3_5_rows (m : ℤ) :
    ∃ p : Untwist.sub (stage d m).image →ₗ[K]
        (∀ i : (d.index_geometry red).2.row m, d.nabla i.val.val),
      Function.Surjective p ∧
      (∀ x, p x = 0 ↔ x.val ∈ Untwist.sub (stage d (m-1)).image) ∧
      (∀ (g : G.Point K) (x : Untwist.sub (stage d m).image),
        ∃ hx : (G.tateUntwist red.smooth).act g x.val ∈ Untwist.sub (stage d m).image,
          ∀ i, p ⟨_,hx⟩ i = inducedAct d.weights i.val.val g (p x i)) := by
  rw [stage_height d red m, stage_height d red (m-1)]
  let X := G.tateUntwist red.smooth
  let e := d.tateRows red
  let h := (d.index_geometry red).2
  let f := (e.rowEquiv h m).trans (d.sectionReadEquiv (h.row m))
  let J := d.heightFiltration X
  refine ⟨f.toLinearMap.comp (J.stepClass m), f.surjective.comp (J.stepClass_surjective m),
    fun x => ?_, fun g x => ⟨d.W_act X x.property g, fun i => ?_⟩⟩
  · change f (J.stepClass m x) = 0 ↔ _
    rw [map_eq_zero_iff _ f.injective]
    exact J.stepClass_zero_iff x
  · exact e.readAt_action m i.val x g

end
end PhaseTwo.Manuscript.PeterWeyl
