import PhaseTwo.NormalOrbitCell
import PhaseTwo.IsotypicStarSpace

/-! # The ground summand as a sum of geometric cells -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

open IsotypicStar (rise rise_cancel)
open TensorProduct.AlgebraTensorModule

theorem extension_span : (a.space u).baseChange E =
    ⨆ i : s.support, ⨆ _ : g.index i = u, g.cell i := by
  apply le_antisymm
  · intro x hx
    let y (i : s.support) :=
      g.change.e.symm (s.cells.put i 0 (s.read i (g.change.e x)))
    have he : x = ∑ i : s.support, y i := by
      apply g.change.e.injective
      apply s.read_ext
      intro i
      rw [map_sum,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [show g.change.e (y i) = _ from g.change.e.apply_symm_apply _]
        exact (s.cells.read_put i 0 _).symm
      intro l _ hl
      rw [show g.change.e (y l) = _ from g.change.e.apply_symm_apply _]
      exact s.cells.read_other (Ne.symm hl) 0 0 _
    rw [he]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : g.index i = u
    · apply (le_iSup₂_of_le i hi (show g.cell i ≤ g.cell i from le_rfl) :
        g.cell i ≤ ⨆ k : s.support, ⨆ _ : g.index k = u, g.cell k)
      intro l hl
      rw [show g.change.e (y i) = _ from g.change.e.apply_symm_apply _]
      exact s.cells.read_other hl 0 0 _
    have hz : y i = 0 := by
      unfold y
      rw [(g.support u x).mp hx i hi,map_zero,map_zero]
    rw [hz]
    exact Submodule.zero_mem _
  apply iSup₂_le
  intro i hi x hx
  apply (g.support u x).mpr
  intro l hl
  exact hx l (fun e => hl ((congrArg g.index e).trans hi))

variable [Algebra K L] [IsScalarTower K E L]

omit [IsAlgClosed L] in
theorem rise_base (U : Submodule K M) : rise L (U.baseChange E) = U.baseChange L := by
  apply le_antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
    | tmul c x =>
      rw [LinearMap.baseChange_tmul]
      obtain ⟨v,hv⟩ := x.property
      change cancelBaseChange K E L L M (c ⊗ₜ[E] x.val) ∈ _
      rw [← hv]
      clear hv
      induction v using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add,TensorProduct.tmul_add,map_add]; exact Submodule.add_mem _ ha hb
      | tmul b y =>
        rw [LinearMap.baseChange_tmul,cancelBaseChange_tmul]
        exact Submodule.tmul_mem_baseChange_of_mem _ y.property
  rintro _ ⟨x,rfl⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul c x =>
    rw [LinearMap.baseChange_tmul]
    refine ⟨(cancelBaseChange K E L L M).symm _,?_, (cancelBaseChange K E L L M).apply_symm_apply _⟩
    rw [cancelBaseChange_symm_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.tmul_mem_baseChange_of_mem _ x.property)

theorem geometric_span : (a.space u).baseChange L =
    ⨆ i : s.support, ⨆ _ : g.index i = u, rise L (g.cell i) := by
  rw [← rise_base (E := E),g.extension_span]
  simp only [rise,Submodule.baseChange_iSup,Submodule.map_iSup]

end Grouped
end PhaseTwo.NormalOrbit
