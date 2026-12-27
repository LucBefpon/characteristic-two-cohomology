import PhaseTwo.IsotypicStarSpace
import PhaseTwo.IsotypicStarRow
import PhaseTwo.IsotypicCell

/-! # Geometric isotypic cells in an arbitrary grouped split decomposition -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open GroundFiltration Isotypic
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {ρ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    {s : Split d W m c}

open HeightKernel GaloisLayer TensorProduct.AlgebraTensorModule
variable {K A M : Type} [Field K] [Algebra K E] [Algebra K L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {P Q : Submodule K M}
    {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
    {a : Decomposition V P Q} (g : Grouped j s a)


theorem cell_iff (i : s.support) (x : L ⊗[K] Piece P Q) :
    x ∈ rise L (g.cell i) ↔ Row s i (layerIso g.change L x) := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L (Piece P Q)).surjective x
  rw [rise_cancel,GaloisProjection.submodule_iff,layerIso_cancel]
  let f (l : s.support) (k : Fin (c l.val)) := (entry s l k).comp g.change.e.toLinearMap
  have he (l : s.support) (k : Fin (c l.val)) (u : L →ₗ[E] E) :
      s.e (g.change.e (CharTwo.slice u x)) ⟨l,k⟩ =
        CharTwo.slice u ((entry s l k).baseChange L (g.change.e.toLinearMap.baseChange L x)) := by
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp]
    exact CharTwo.slice_natural u (f l k) x
  constructor
  · intro hx l hl k
    apply CharTwo.slice_ext
    intro u
    rw [← he,map_zero]
    exact hx u l hl k
  intro hx u l hl k
  rw [he,hx l hl k,map_zero]

theorem cell_permute {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
    (h : ∀ b, σ (algebraMap E L b) = algebraMap E L (τ b))
    {i : s.support} {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i)) :
    σ.toLinearMap.rTensor _ x ∈ rise L (g.cell (g.action τ i)) :=
  permute_space h (fun y hy => g.move_cell τ i ⟨y,hy⟩) hx

theorem cell_separates {i j : s.support} {x : L ⊗[K] Piece P Q}
    (hi : x ∈ rise L (g.cell i)) (hj : x ∈ rise L (g.cell j)) (hn : x ≠ 0) :
    i = j := by
  obtain ⟨k,hk⟩ := entry_of_row s ((cell_iff g i x).mp hi)
    (fun e => hn ((layerIso g.change L).injective (e.trans (map_zero _).symm)))
  exact Classical.byContradiction fun hij => hk ((cell_iff g j x).mp hj i hij k)

end
end PhaseTwo.IsotypicStar
