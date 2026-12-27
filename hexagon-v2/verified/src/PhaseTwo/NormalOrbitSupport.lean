import PhaseTwo.NormalOrbitCompare

/-! # Galois-compatible comparison of all occurring weights in an isotypic layer -/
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


/-- Compare two splittings by the based isomorphism of their geometric weight lattices. -/
def compareSupport : ↥s'.support ≃ ↥s.support where
  toFun j := ⟨CartanStar.compareLabels redH d d' j.val,
    (compare_support redH hs hs' g g' _).mpr j.property⟩
  invFun i := ⟨CartanStar.compareLabels redH d' d i.val,
    (compare_support redH hs' hs g' g _).mpr i.property⟩
  left_inv j := by
    apply Subtype.ext
    change CartanStar.compareLabels redH d' d (CartanStar.compareLabels redH d d' j.val) = _
    rw [CartanStar.compareLabels_trans,CartanStar.compareLabels_self]
  right_inv i := by
    apply Subtype.ext
    change CartanStar.compareLabels redH d d' (CartanStar.compareLabels redH d' d i.val) = _
    rw [CartanStar.compareLabels_trans,CartanStar.compareLabels_self]

theorem compareSupport_val (j : s'.support) :
    (compareSupport redH hs hs' g g' j).val = CartanStar.compareLabels redH d d' j.val := rfl

theorem compareSupport_cell (j : s'.support) :
    rise L (g.cell (compareSupport redH hs hs' g g' j)) = rise L (g'.cell j) :=
  compare_cell redH hs hs' g g' rfl

theorem compareSupport_self (i : s.support) : compareSupport redH hs hs g g i = i := by
  apply Subtype.ext
  rw [compareSupport_val,CartanStar.compareLabels_self]

theorem compareSupport_symm :
    (compareSupport redH hs hs' g g').symm = compareSupport redH hs' hs g' g := rfl

variable {D' O' : Type} [Field D'] [Algebra K D'] [Algebra D' L]
    [IsScalarTower K D' L] [AddCommGroup O'] [Module D' O']
    {W'' : (H.extendField D').Representation O'}
    {F'' : ((H.extendField D').extendField L).Flag} {d'' : F''.Data}
    {ρ'' : (splitTorus D' F''.rank).Hom (H.extendField D')}
    {s'' : Split d'' W'' m}
    (hs'' : ∀ t, (ρ''.scalarExtension L).point (UpperField.parameter D' t) = F''.T.τ t)
    {a'' : Decomposition V P Q}
    (g'' : Grouped (identity (H.extendField D')) s'' a'')

theorem compareSupport_trans (k : s''.support) :
    compareSupport redH hs hs' g g' (compareSupport redH hs' hs'' g' g'' k) =
      compareSupport redH hs hs'' g g'' k := by
  apply Subtype.ext
  rw [compareSupport_val,compareSupport_val,compareSupport_val,CartanStar.compareLabels_trans]

variable [Normal K E] [Normal K D]
theorem compareSupport_action (σ : L ≃ₐ[K] L) (j : s'.support) :
    compareSupport redH hs hs' g g' (g'.action (σ.restrictNormal D) j) =
      g.action (σ.restrictNormal E) (compareSupport redH hs hs' g g' j) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [compareSupport_val,CartanStar.compare_val,star redH hs' g' (fun b => (σ.restrictNormal_commutes D b).symm),
    star redH hs g (fun b => (σ.restrictNormal_commutes E b).symm),compareSupport_val,CartanStar.compare_val,
    CartanStar.compare_based]

variable [Normal K L]
theorem compareIndex_iff (i j : s'.support) :
    g.index (compareSupport redH hs hs' g g' i) = g.index (compareSupport redH hs hs' g g' j) ↔
      g'.index i = g'.index j := by
  rw [index_iff redH hs g,index_iff redH hs' g']
  apply exists_congr
  intro σ
  rw [compareSupport_val,compareSupport_val,CartanStar.compare_val,CartanStar.compare_val,
    ← CartanStar.compare_based,(CartanStar.compareWeights redH F F').injective.eq_iff]

end
end PhaseTwo.NormalOrbit
