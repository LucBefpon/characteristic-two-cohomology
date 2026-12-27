import CharTwo.VertexStageLimit

/-!
# Restriction to the dual of the actual internal subspace of ordinary Ext
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (L : Internal U) (hd : G.separating)
    {m k n : ℕ} {p : ℤ}

def degreeCoordinate (m n : ℕ) (p : ℤ) :
    LimitDual U n p →ₗ[K] Module.Dual K (Degree U m n (-p)) :=
  (ordinaryEquiv L m n (-p)).symm.toLinearMap.dualMap.comp (coordinate U m n p)

theorem degreeCoordinate_apply (w : LimitDual U n p) (x : Piece U m n (-p)) :
    degreeCoordinate L m n p w (ordinaryEquiv L m n (-p) x) = w.val m x := by
  change w.val m ((ordinaryEquiv L m n (-p)).symm (ordinaryEquiv L m n (-p) x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem degreeCoordinate_dual (m : ℕ) (w : Omega U n p) :
    degreeCoordinate L m n p (dualEquiv U n p w) = (degreeInclusion L m n (-p)).dualMap w := rfl

theorem degreeCoordinate_map (e : m ≤ k) (w : LimitDual U n p) :
    (degreeMap U e n (-p)).dualMap (degreeCoordinate L k n p w) = degreeCoordinate L m n p w := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (ordinaryEquiv L m n (-p)).surjective x
  rw [LinearMap.dualMap_apply,ordinaryEquiv_transition,degreeCoordinate_apply,degreeCoordinate_apply]
  exact w.property e z

namespace Tower

theorem compose_test {M N E : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup E] [Module K E]
    {V : G.Representation M} {W : G.Representation N} {Z : G.Representation E}
    {f : M →ₗ[K] N} {g : N →ₗ[K] E}
    (hg : W.TestMap Z g) (hf : V.TestMap W f) : V.TestMap Z (g.comp f) := by
  intro S _ _ a x
  rw [LinearMap.baseChange_comp,LinearMap.comp_apply,LinearMap.comp_apply,hg S,hf S]

include hd in
theorem degree_piece (m n : ℕ) (j : ℤ) :
    (Y.degree m n j).TestMap (Y.piece m n j) (ordinaryEquiv L m n j).symm.toLinearMap := by
  apply test hd
  intro g x
  have e := (Representation.intertwines_points hd _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (Y.piece_degree hd L m n j))
  obtain ⟨y,rfl⟩ := (ordinaryEquiv L m n j).surjective x
  simp only [LinearEquiv.coe_coe] at e ⊢
  rw [LinearEquiv.symm_apply_apply,e,LinearEquiv.symm_apply_apply]

variable [CharP K 2] [IsNoetherianRing R] [Module.Finite K (U.space 0)]
    [Module.Finite K (LocalCohomology U n (-p))]

theorem degree_projection (m : ℕ) :
    (Y.limit L hd n p).TestMap (Y.degreeDual L hd m n (-p)) (degreeCoordinate L m n p) := by
  let := degree_finite L m n (-p)
  let := piece_finite L m n (-p)
  have hv := contra_map hd _ _ _ (Y.degree_piece L hd m n (-p))
  exact compose_test hv (Y.projection L hd n p m)

end Tower
end
end CharTwo.Canonical.Stage
