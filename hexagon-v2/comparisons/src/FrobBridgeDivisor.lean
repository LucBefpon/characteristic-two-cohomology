import Char2AtlasDivisor

/-! Use the pinned order-theoretic Krull codimension on irreducible
closed subsets, without assuming that the ambient space has finite dimension. -/
namespace FrobBridge
open TopologicalSpace Char2Atlas
set_option autoImplicit false

theorem divisor_iff_coheight {Y : Type} [TopologicalSpace Y] [PreirreducibleSpace Y]
    (Z : IrreducibleCloseds Y) :
    PrimeDivisor (Z : Set Y) ↔ Order.coheight Z = 1 := by
  let full : IrreducibleCloseds Y :=
    ⟨Set.univ,⟨Z.isIrreducible.nonempty.mono (Set.subset_univ _),
        PreirreducibleSpace.isPreirreducible_univ⟩,
      isClosed_univ⟩
  have max_iff (W : IrreducibleCloseds Y) : IsMax W ↔ (W : Set Y) = Set.univ := by
    constructor
    · intro h
      exact Set.eq_univ_of_univ_subset (h (show W ≤ full from Set.subset_univ _))
    · intro h V _
      change (V : Set Y) ⊆ (W : Set Y)
      rw [h]
      exact Set.subset_univ _
  constructor
  · intro h
    apply le_antisymm
    · rw [Order.coheight_eq_iSup_gt_coheight]
      refine iSup₂_le fun W hW => ?_
      have hw : (W : Set Y) = Set.univ := by
        by_contra hn
        exact hW.not_ge (h.maximal W W.isClosed W.isIrreducible hW.le hn)
      rw [Order.coheight_eq_zero.mpr ((max_iff W).mpr hw),zero_add]
    · exact Order.one_le_iff_ne_zero.mpr (Order.coheight_ne_zero.mpr
        fun h' => h.proper ((max_iff Z).mp h'))
  · intro h
    have hn : ¬IsMax Z := Order.coheight_ne_zero.mp (h.symm ▸ one_ne_zero)
    refine ⟨Z.isClosed,Z.isIrreducible,fun e => hn ((max_iff Z).mpr e),?_⟩
    intro V hc hi hv hp
    let W : IrreducibleCloseds Y := ⟨V,hi,hc⟩
    by_contra he
    have hlt : Z < W := lt_of_le_not_ge hv he
    have hu : Order.coheight Z ≤ (↑(1 : ℕ) : ENat) := by rw [h,Nat.cast_one]
    have hl := (Order.coheight_le_coe_iff.mp hu) W hlt
    rw [Nat.cast_one] at hl
    exact hp ((max_iff W).mp (Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hl)))

#print axioms divisor_iff_coheight
end FrobBridge
