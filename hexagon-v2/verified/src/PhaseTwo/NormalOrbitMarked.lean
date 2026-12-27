import PhaseTwo.NormalOrbitRational

/-! # A height quotient with both its ground orbit factors and its split coordinates -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}
    [Field E] [Algebra K E] [CharP E 2]
open HeightField HeightKernel Isotypic

variable {L : Type} [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (G.extendField E)}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
open GaloisLayer

abbrev Pieces (red : G.Reductive) (X : G.AlgebraAction B) (m : ℤ) :=
  Decomposition X.rep (bound red X (m-1)) (bound red X m)

structure Marked (red : G.Reductive) (X : G.AlgebraAction B) (d : F.Data) (m : ℤ) where
  ground : Pieces red X m
  finite : Module.Finite K (Layer red X m)
  pair : LayerPair (red.extendField E) (action E X) m
  split : Split d pair.layer m
  group : Grouped (identity (G.extendField E)) split ground
  project : ∀ (c : E) (x : bound red X m),
    group.change.e (c ⊗ₜ[K] HeightKernel.project _ _ x) =
      HeightKernel.project _ _ (boundMap red X E m (c ⊗ₜ[K] x))

variable [FiniteDimensional K E] [IsGalois K E]

include hs in
theorem marked (w : LayerPair (red.extendField E) (action E X) m)
    (s : Split d w.layer m) : Nonempty (Marked red X d m) := by
  let v := layerPair red X m
  let p := comparison v w
  let := s.finite (red.extendField E) hs
  let := ABDimension.descend_finite p.change.e
  let b := (Module.finBasis K (Layer red X m)).equivFun.symm
  exact ⟨⟨_,inferInstance,w,s,grouped s v p.change b,p.project⟩⟩

include hs in
theorem marked_of_level
    (q : NormalSplit.Level (red.extendField E) (action E X) (action L (action E X)) d m
      (Scalar.Extends.original E L (E ⊗[K] B))) :
    Nonempty (Marked red X d m) := by
  let w := layerPair (red.extendField E) (action E X) m
  exact marked hs w (split hs q w)

end PhaseTwo.NormalOrbit
