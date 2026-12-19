import CharTwo.VertexStageActions

/-!
# The unique rational actions on the direct system

A tower contains only representations with their values on field
points. Equivariance of the maps will be a consequence, independent
of any choices involved in proving regularity.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}

structure Tower (h : Graded U X) where
  ordinary : ∀ m n, G.Representation (All U m n)
  degree : ∀ m n j, G.Representation (Degree U m n j)
  piece : ∀ m n j, G.Representation (Piece U m n j)
  cohomology : ∀ n j, G.Representation (LocalCohomology U n j)
  ordinary_point : ∀ m n g x, Representation.onPoints (ordinary m n) g x = allAct h m n g x
  degree_point : ∀ m n j g x, Representation.onPoints (degree m n j) g x = degreePoint h m n j g x
  piece_point : ∀ m n j g x, Representation.onPoints (piece m n j) g x = act h m n j g x
  local_point : ∀ n j g x, Representation.onPoints (cohomology n j) g x = h.localAction g n j x

theorem Tower.unique (hd : G.separating) {h : Graded U X} (Y Z : Tower h) : Y = Z := by
  have ea : Y.ordinary = Z.ordinary := by
    funext m n
    exact Representation.equals_on_points hd fun g x =>
      (Y.ordinary_point _ _ g x).trans (Z.ordinary_point _ _ g x).symm
  have eb : Y.degree = Z.degree := by
    funext m n j
    exact Representation.equals_on_points hd fun g x =>
      (Y.degree_point _ _ _ g x).trans (Z.degree_point _ _ _ g x).symm
  have ec : Y.piece = Z.piece := by
    funext m n j
    exact Representation.equals_on_points hd fun g x =>
      (Y.piece_point _ _ _ g x).trans (Z.piece_point _ _ _ g x).symm
  have ed : Y.cohomology = Z.cohomology := by
    funext n j
    exact Representation.equals_on_points hd fun g x =>
      (Y.local_point _ _ g x).trans (Z.local_point _ _ g x).symm
  cases Y
  cases Z
  cases ea
  cases eb
  cases ec
  cases ed
  rfl

theorem tower [CharP K 2] [IsNoetherianRing R] (L : Internal U) (h : Graded U X)
    (hd : G.separating) : Nonempty (Tower h) := by
  choose a ha using fun m n =>
    (rational hd (allAct h m n) (ordinary_regular L h)).exists
  choose b hb using fun m n j =>
    (rational hd (degreePoint h m n j) (degree_regular L h)).exists
  choose c hc using fun m n j =>
    (rational hd (act h m n j) (piece_regular L h)).exists
  choose d hd' using fun n j =>
    (rational hd (localPoint h n j) (local_regular L h)).exists
  exact ⟨⟨a,b,c,d,ha,hb,hc,hd'⟩⟩

end
end CharTwo.Canonical.Stage
