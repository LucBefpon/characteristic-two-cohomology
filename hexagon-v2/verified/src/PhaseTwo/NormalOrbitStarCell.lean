import PhaseTwo.NormalOrbitStarRow
import PhaseTwo.IsotypicStarSpace

/-! # Promotion of a supported split row to a geometric subspace -/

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

open TensorProduct.AlgebraTensorModule
open IsotypicStar (rise rise_cancel permute_space)
variable [Algebra K L] [IsScalarTower K E L] (g : Grouped j s a)

omit [IsAlgClosed L] in
theorem layerIso_cancel (p : Change j V W) (x : L ⊗[E] (E ⊗[K] M)) :
    layerIso p L (cancelBaseChange K E L L M x) = p.e.toLinearMap.baseChange L x := by
  rw [layerIso,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem cell_iff (i : s.support) (x : L ⊗[K] Piece P Q) :
    x ∈ rise L (g.cell i) ↔ Row s i (layerIso g.change L x) := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L (Piece P Q)).surjective x
  rw [rise_cancel,GaloisProjection.submodule_iff,layerIso_cancel]
  let f (l : s.support) := (s.read l).comp g.change.e.toLinearMap
  have he (l : s.support) (u : L →ₗ[E] E) :
      s.read l (g.change.e (CharTwo.slice u x)) =
        CharTwo.slice u ((s.read l).baseChange L (g.change.e.toLinearMap.baseChange L x)) := by
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp]
    exact CharTwo.slice_natural u (f l) x
  constructor
  · intro hx l hl
    apply CharTwo.slice_ext
    intro u
    rw [← he,map_zero]
    exact hx u l hl
  intro hx u l hl
  rw [he,hx l hl,map_zero]

theorem cell_permute {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
    (h : ∀ b, σ (algebraMap E L b) = algebraMap E L (τ b))
    {i : s.support} {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i)) :
    σ.toLinearMap.rTensor _ x ∈ rise L (g.cell (g.action τ i)) :=
  permute_space h (fun y hy => g.move_cell τ i ⟨y,hy⟩) hx

theorem cell_separates {i j : s.support} {x : L ⊗[K] Piece P Q}
    (hi : x ∈ rise L (g.cell i)) (hj : x ∈ rise L (g.cell j)) (hn : x ≠ 0) :
    i = j := by
  have hk := entry_of_row s ((cell_iff g i x).mp hi)
    (fun e => hn ((layerIso g.change L).injective (e.trans (map_zero _).symm)))
  exact Classical.byContradiction fun hij => hk ((cell_iff g j x).mp hj i hij)

end PhaseTwo.NormalOrbit
