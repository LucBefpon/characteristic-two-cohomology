import PhaseTwo.GroundFiltrationForm
import PhaseTwo.HeightKernelPair
import PhaseTwo.ABDimensionLinear

/-! # Transfer of the comparison to any pair of rational subquotients -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}


open HeightKernel
variable {P Q : Submodule K M} {P' Q' : Submodule L N}

/-- Commuting squares for a subspace inclusion and a quotient projection. -/
structure OnPiece (p : Form V Z) (P Q : Submodule K M) (P' Q' : Submodule L N) where
  level : Q' → L ⊗[K] Q
  inside : ∀ x, Q.subtype.baseChange L (level x) = p.e x.val
  layer : Piece P' Q' ≃+ L ⊗[K] (Piece P Q)
  smul : ∀ (c : L) x, layer (c • x) = c^2 • layer x
  outside : ∀ x : Q', layer (HeightKernel.project P' Q' x) =
    (HeightKernel.project P Q).baseChange L (level x)

namespace OnPiece
variable {p : Form V Z} (f : OnPiece p P Q P' Q')
    (a : Pair V P Q) (b : Pair Z P' Q')

omit [CharP L 2] [IsAlgClosed L] in
theorem act_level (g : (G.extendField L).Point L) (x : Q') :
    f.level (b.level.onPoints g x) =
      a.level.onTest L (G.frobeniusTwist.restrictPoint L L
        ((G.relativeFrobenius.scalarExtension L).point g)) (f.level x) := by
  apply ABDimension.injective_subtype L Q
  have ha := (Representation.intertwines_test _ _ _).mp a.inclusion
  rw [f.inside,← ha L,f.inside]
  change p.e (b.level.action ((G.extendField L).pointDual g) x).val = _
  rw [b.act_level]
  exact p.act g x.val

def form : Form a.layer b.layer where
  e := f.layer
  smul := f.smul
  act g x := by
    obtain ⟨y,rfl⟩ := HeightKernel.project_onto P' Q' x
    have ha := (Representation.intertwines_test _ _ _).mp a.projection
    change f.layer (b.layer.action ((G.extendField L).pointDual g)
      (HeightKernel.project P' Q' y)) = _
    rw [b.act_project,f.outside,f.outside,ha L]
    exact congrArg ((HeightKernel.project P Q).baseChange L) (f.act_level a b g y)

end OnPiece

end
end PhaseTwo.GroundFiltration
