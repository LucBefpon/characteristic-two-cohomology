import PhaseTwo.LayerChartIndex
import PhaseTwo.LayerChartSpan

/-! # Matching indices give literally equal subspaces of the ground quotient -/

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
variable {D O : Type} [Field D] [CharP D 2] [Algebra K D] [Algebra D L]
    [IsScalarTower K D L] [AddCommGroup O] [Module D O]
    {W' : (H.extendField D).frobeniusTwist.Representation O}
    {F' : ((H.extendField D).extendField L).Flag} {d' : F'.Data}
    {ρ' : (splitTorus D F'.rank).Hom (H.extendField D).frobeniusTwist}
    {c' : F'.P → ℕ} {s' : Split d' W' m c'}
    (hs' : UpperField.Matches F' ρ') {a' : Decomposition V P Q}
    (g : Grouped (baseIso (G := H) E redH.smooth) s a)
    (g' : Grouped (baseIso (G := H) D redH.smooth) s' a')
variable [Normal K E] [Normal K D] [Normal K L]

theorem compare_space (v : a'.I) :
    a.space (compare redH hs hs' g g' v) = a'.space v := by
  obtain ⟨j,rfl⟩ := g'.onto v
  apply Submodule.ext
  intro x
  rw [geometric redH hs g,geometric redH hs' g',compare_apply,
    ← Equiv.iSup_comp (compareSupport redH hs hs' g g')]
  simp only [compareIndex_iff redH hs hs' g g',compareSupport_cell redH hs hs' g g']

theorem space_iff (u : a.I) (v : a'.I) :
    a.space u = a'.space v ↔ u = compare redH hs hs' g g' v := by
  rw [← compare_space redH hs hs' g g' v]
  exact (a.indep.injective a.nonzero).eq_iff

omit [CharP D 2] [Normal K D] in
theorem compare_self : compare redH hs hs g g = Equiv.refl a.I := by
  apply Equiv.ext
  intro u
  exact a.indep.injective a.nonzero (compare_space redH hs hs g g u)

include hs hs' g g' in
theorem unique (u : a.I) : ∃! v : a'.I, a.space u = a'.space v := by
  let e := compare redH hs hs' g g'
  refine ⟨e.symm u,(space_iff redH hs hs' g g' _ _).mpr (e.apply_symm_apply _).symm,?_⟩
  intro v hv
  exact e.injective (((space_iff redH hs hs' g g' _ _).mp hv).symm.trans (e.apply_symm_apply _).symm)
end
end PhaseTwo.LayerChart
