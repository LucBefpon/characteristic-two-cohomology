import PhaseTwo.NormalOrbitSupport
import PhaseTwo.NormalOrbitSpan

/-! # Coincidence of all matched subspaces inside the actual ground layer -/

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

variable {D O : Type} [Field D] [Algebra K D] [Algebra D L]
    [IsScalarTower K D L] [AddCommGroup O] [Module D O]
    {W' : (H.extendField D).Representation O}
    {F' : ((H.extendField D).extendField L).Flag} {d' : F'.Data}
    {ρ' : (splitTorus D F'.rank).Hom (H.extendField D)}
    {s' : Split d' W' m}
    (hs' : ∀ t, (ρ'.scalarExtension L).point (UpperField.parameter D t) = F'.T.τ t)

variable {a' : Decomposition V P Q}
    (g : Grouped (identity (H.extendField E)) s a)
    (g' : Grouped (identity (H.extendField D)) s' a')



variable [Normal K E] [Normal K D] [Normal K L]

def orbitIndex (v : a'.I) : a.I :=
  g.index (compareSupport redH hs hs' g g' (g'.onto v).choose)

theorem orbitIndex_apply (j : ↥s'.support) :
    orbitIndex redH hs hs' g g' (g'.index j) = g.index (compareSupport redH hs hs' g g' j) :=
  (compareIndex_iff redH hs hs' g g' _ _).mpr (g'.onto _).choose_spec

theorem inverse_orbitIndex (v : a'.I) :
    orbitIndex redH hs' hs g' g (orbitIndex redH hs hs' g g' v) = v := by
  obtain ⟨j,rfl⟩ := g'.onto v
  rw [orbitIndex_apply,orbitIndex_apply,← compareSupport_symm redH hs hs' g g',Equiv.symm_apply_apply]

def compareIndex : a'.I ≃ a.I where
  toFun := orbitIndex redH hs hs' g g'
  invFun := orbitIndex redH hs' hs g' g
  left_inv := inverse_orbitIndex redH hs hs' g g'
  right_inv := inverse_orbitIndex redH hs' hs g' g

theorem compareIndex_apply (j : ↥s'.support) :
    compareIndex redH hs hs' g g' (g'.index j) = g.index (compareSupport redH hs hs' g g' j) :=
  orbitIndex_apply redH hs hs' g g' j

theorem compareIndex_symm : (compareIndex redH hs hs' g g').symm = compareIndex redH hs' hs g' g := rfl

theorem compare_space (v : a'.I) :
    a.space (compareIndex redH hs hs' g g' v) = a'.space v := by
  obtain ⟨j,rfl⟩ := g'.onto v
  apply Submodule.ext
  intro x
  rw [← GaloisProjection.one_mem L,← GaloisProjection.one_mem L (a'.space _),
    g.geometric_span,g'.geometric_span,compareIndex_apply,
    ← Equiv.iSup_comp (compareSupport redH hs hs' g g')]
  simp only [compareIndex_iff redH hs hs' g g',compareSupport_cell redH hs hs' g g']

theorem space_iff (u : a.I) (v : a'.I) :
    a.space u = a'.space v ↔ u = compareIndex redH hs hs' g g' v := by
  rw [← compare_space redH hs hs' g g' v]
  exact (a.indep.injective a.nonzero).eq_iff

omit [Normal K D] in
theorem compareIndex_self : compareIndex redH hs hs g g = Equiv.refl a.I := by
  apply Equiv.ext
  intro u
  exact a.indep.injective a.nonzero (compare_space redH hs hs g g u)

include redH hs hs' g g' in
theorem unique_space (u : a.I) : ∃! v : a'.I, a.space u = a'.space v := by
  let e := compareIndex redH hs hs' g g'
  refine ⟨e.symm u,(space_iff redH hs hs' g g' _ _).mpr (e.apply_symm_apply _).symm,?_⟩
  intro v hv
  exact e.injective (((space_iff redH hs hs' g g' _ _).mp hv).symm.trans (e.apply_symm_apply _).symm)
variable {D' O' : Type} [Field D'] [Algebra K D'] [Algebra D' L]
    [IsScalarTower K D' L] [AddCommGroup O'] [Module D' O']
    {W'' : (H.extendField D').Representation O'}
    {F'' : ((H.extendField D').extendField L).Flag} {d'' : F''.Data}
    {ρ'' : (splitTorus D' F''.rank).Hom (H.extendField D')}
    {s'' : Split d'' W'' m}
    (hs'' : ∀ t, (ρ''.scalarExtension L).point (UpperField.parameter D' t) = F''.T.τ t)
    {a'' : Decomposition V P Q}
    (g'' : Grouped (identity (H.extendField D')) s'' a'')


variable [Normal K D']

theorem compareIndex_trans (u : a''.I) :
    compareIndex redH hs hs' g g' (compareIndex redH hs' hs'' g' g'' u) =
      compareIndex redH hs hs'' g g'' u := by
  apply a.indep.injective a.nonzero
  rw [compare_space,compare_space,compare_space]

end
end PhaseTwo.NormalOrbit
