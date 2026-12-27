import PhaseTwo.IsotypicStarCompare

/-! # Ground summands as sums of geometric cells -/

namespace PhaseTwo.LayerChart
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField Isotypic IsotypicStar GaloisLayer FrobeniusAction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open GroundFiltration TensorProduct.AlgebraTensorModule
variable {K E L A M N : Type} [Field K] [CharP K 2] [Field E] [CharP E 2] [Algebra K E]
    [Field L] [CharP L 2] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [IsAlgClosed L]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {H : AffineGroup K A} {V : H.frobeniusTwist.Representation M}
    {W : (H.extendField E).frobeniusTwist.Representation N}
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    {m : ℤ} {c : F.P → ℕ} {s : Split d W m c} {P Q : Submodule K M}
    {a : Decomposition V P Q} (redH : H.Reductive) (hs : UpperField.Matches F ρ)
variable (g : Grouped (baseIso (G := H) E redH.smooth) s a)

omit [Algebra K L] [IsScalarTower K E L] in
include hs in
theorem cell_span (u : a.I) :
    (a.space u).baseChange E = ⨆ i : ↥s.support, ⨆ _ : g.index i = u, g.cell i := by
  apply le_antisymm
  · intro x hx
    let r := splitRows s (redH.extendField E) hs
    let f (i : ↥s.support) := g.change.e.symm (r.row i (g.change.e x))
    have he : (∑ i, f i) = x := by
      apply g.change.e.injective
      rw [map_sum]
      simp only [f,LinearEquiv.apply_symm_apply,r.total]
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : g.index i = u
    · apply Submodule.mem_iSup_of_mem i
      apply Submodule.mem_iSup_of_mem hi
      intro l hl k
      unfold f
      rw [g.change.e.apply_symm_apply]
      exact r.read_away hl k _
    have hz : r.row i (g.change.e x) = 0 := (r.row_eq_zero i _).mpr
      ((g.support _ _).mp hx i hi)
    unfold f
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  refine iSup_le fun i => iSup_le fun hi x hx => (g.support _ _).mpr ?_
  intro l hl
  exact hx l (fun h => hl (h ▸ hi))

omit [CharP K 2] [CharP E 2] [CharP L 2] [IsAlgClosed L] in
theorem one_rise (V : Submodule E (E ⊗[K] M)) (x : M) :
    (1:L) ⊗ₜ[K] x ∈ rise L V ↔ (1:E) ⊗ₜ[K] x ∈ V := by
  rw [← GaloisProjection.one_mem L V,← rise_cancel,cancelBaseChange_tmul,one_smul]

include hs in
theorem geometric (u : a.I) (x : Piece P Q) :
    x ∈ a.space u ↔
      (1:L) ⊗ₜ[K] x ∈ (⨆ i : ↥s.support, ⨆ _ : g.index i = u, rise L (g.cell i)) := by
  rw [← GaloisProjection.one_mem E,← one_rise (L := L),cell_span redH hs g]
  simp only [rise,Submodule.baseChange_iSup,Submodule.map_iSup]
end
end PhaseTwo.LayerChart
