import CharTwo.VertexStageDual

/-!
# Recovering the scheme action on compatible functionals from a single stage

There is no equivariant generator hypothesis. Finiteness of the graded
local cohomology piece ensures the existence of a detecting stage.
-/
namespace CharTwo.Canonical.Stage.Tower
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [IsNoetherianRing R] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {U : IndexedAlgebra K R ℤ} [Module.Finite K (U.space 0)] {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (L : Internal U) (hd : G.separating)
    (n : ℕ) (p : ℤ) [Module.Finite K (LocalCohomology U n (-p))]

include Y L hd in
theorem limit_exists : ∃ V : G.Representation (LimitDual U n p),
    V.onPoints = limitAction h n p := by
  obtain ⟨k,hk⟩ := detection U n p
  obtain ⟨V,⟨_,hv⟩,_⟩ := Representation.restrict_points hd (Y.pieceDual L hd k n (-p))
    (coordinate U k n p) (hk k le_rfl) (limitAction h n p) (Y.coordinate_point L hd k n p)
  exact ⟨V,hv⟩

def limit : G.Representation (LimitDual U n p) :=
  (Y.limit_exists L hd n p).choose

theorem limit_point : (Y.limit L hd n p).onPoints = limitAction h n p :=
  (Y.limit_exists L hd n p).choose_spec

theorem projection (m : ℕ) :
    (Y.limit L hd n p).TestMap (Y.pieceDual L hd m n (-p)) (coordinate U m n p) := by
  apply test hd
  rw [Y.limit_point]
  exact Y.coordinate_point L hd m n p

theorem limit_unique (V : G.Representation (LimitDual U n p))
    (hv : ∀ m, V.TestMap (Y.pieceDual L hd m n (-p)) (coordinate U m n p)) :
    V = Y.limit L hd n p := by
  obtain ⟨k,hk⟩ := detection U n p
  apply Representation.equals_on_points hd
  intro g w
  apply hk k le_rfl
  rw [Y.limit_point,← Y.coordinate_point L hd]
  exact ((Representation.intertwines_points hd _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (hv k)) g w).symm

theorem compare (V : G.Representation (LimitDual U n p))
    (hv : ∀ g x, V.onPoints g x = limitAction h n p g x) :
    V = Y.limit L hd n p := by
  apply Representation.equals_on_points hd
  rw [Y.limit_point]
  exact hv

theorem dual_comparison :
    (contra hd (Y.cohomology n (-p))).TestMap (Y.limit L hd n p)
      (dualEquiv U n p).toLinearMap := by
  apply test hd
  intro g w
  rw [Y.limit_point]
  refine (dualEquiv_action h g w).symm.trans (congrArg (dualEquiv U n p) ?_)
  apply LinearMap.ext
  intro x
  rw [contra_point,Y.local_point]
  rfl

end
end CharTwo.Canonical.Stage.Tower
