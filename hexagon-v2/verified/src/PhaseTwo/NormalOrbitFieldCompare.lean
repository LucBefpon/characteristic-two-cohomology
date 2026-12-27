import PhaseTwo.NormalOrbitFieldStar
import PhaseTwo.NormalOrbitComparison

/-! # A common embedded commutant field across independent charts -/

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



variable [IsGalois K E] [IsGalois K D] [Normal K L]

include hs hs' in
theorem compare_field {u : a.I} {v : a'.I} {i : g.Fibre u} {l : g'.Fibre v}
    (he : CartanStar.compareLabels redH d d' l.val.val = i.val.val) :
    (g.field u i).map (IsScalarTower.toAlgHom K E L) =
      (g'.field v l).map (IsScalarTower.toAlgHom K D L) := by
  apply IntermediateField.ext
  intro x
  rw [embedded_field redH hs g u i,embedded_field redH hs' g' v l,← he,CartanStar.compare_val]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro σ
  rw [← CartanStar.compare_based,(CartanStar.compareWeights redH F F').injective.eq_iff]

theorem compareSupport_field {v : a'.I} (l : g'.Fibre v) :
    (g.field (compareIndex redH hs hs' g g' v)
      ⟨compareSupport redH hs hs' g g' l.val,
        (compareIndex_apply redH hs hs' g g' l.val).symm.trans
          (congrArg (compareIndex redH hs hs' g g') l.property)⟩).map (IsScalarTower.toAlgHom K E L) =
      (g'.field v l).map (IsScalarTower.toAlgHom K D L) :=
  compare_field redH hs hs' g g' rfl

end
end PhaseTwo.NormalOrbit
