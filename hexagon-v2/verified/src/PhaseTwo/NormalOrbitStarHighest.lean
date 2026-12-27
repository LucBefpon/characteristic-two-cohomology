import PhaseTwo.NormalOrbitStarCell

/-! # The maximal torus weight of a geometric isotypic cell -/
namespace PhaseTwo.NormalOrbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isotypic HeightKernel GaloisLayer
open IsotypicStar (rise)
variable {K E L A M N : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [CharP L 2] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [IsAlgClosed L]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {H : AffineGroup K A} {V : H.Representation M}
    {W : (H.extendField E).Representation N}
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E)}
    {m : ℤ} {s : Split d W m} {P Q : Submodule K M}
    {a : Decomposition V P Q} (redH : H.Reductive) (hs : ∀ t, (ρ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
    (g : Grouped (identity (H.extendField E)) s a)


def FullWeight (V : H.Representation M)
    (F : ((H.extendField E).extendField L).Flag) (b : F.P) (x : L ⊗[K] M) : Prop :=
  ∀ t, test V L ((H.towerIso E L).inv.point (F.T.τ t)) x = (character b t : L) • x

omit [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
theorem full_iff (p : Change (identity (H.extendField E)) V W)
    (b : F.P) (x : L ⊗[K] M) : FullWeight V F b x ↔ Weight W F b (layerIso p L x) := by
  rw [FullWeight,Weight]
  apply forall_congr'
  intro t
  rw [test_change,← map_smul]
  exact (layerIso p L).injective.eq_iff.symm

omit [CharP L 2] [Algebra.FiniteType K A] in
theorem cell_stable (i : s.support) {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i))
    (y : (H.extendField L).Point L) : test a.pair.layer L y x ∈ rise L (g.cell i) := by
  rw [cell_iff,← (H.towerIso E L).inv_point y,← test_change]
  exact row_test s ((cell_iff g _ _).mp hx) _

include redH hs in
theorem cell_highest (i : s.support) :
    ∃ x ∈ rise L (g.cell i), x ≠ 0 ∧ FullWeight a.pair.layer F i.val.val x := by
  obtain ⟨y,hy,hn,hw⟩ := row_highest s (redH.extendField E) hs i
  obtain ⟨x,rfl⟩ := (layerIso g.change L).surjective y
  exact ⟨x,(cell_iff g i x).mpr hy,fun e => hn (by rw [e,map_zero]),
    (full_iff g.change i.val.val x).mpr hw⟩

include redH hs in
theorem cell_top {i : s.support} {x : L ⊗[K] Piece P Q}
    (hx : x ∈ rise L (g.cell i)) (hn : x ≠ 0) {b : F.P}
    (hw : FullWeight a.pair.layer F b x) (hh : m ≤ d.height b) : b = i.val.val :=
  row_top s (redH.extendField E) hs ((cell_iff g i x).mp hx)
    (fun e => hn ((layerIso g.change L).injective (e.trans (map_zero _).symm)))
    ((full_iff g.change b x).mp hw) hh

end
end PhaseTwo.NormalOrbit
