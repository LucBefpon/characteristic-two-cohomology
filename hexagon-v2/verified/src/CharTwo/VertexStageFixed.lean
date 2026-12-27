import CharTwo.VertexStageDegree
import CharTwo.VertexStageScheme

/-!
# Invariant vectors and their restrictions at finite stages

In particular the canonical generator gives invariant functionals on
the actual internal subspaces of ordinary Ext after all scalar extensions.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K R A M N : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

def Fixed (V : G.Representation M) (x : M) : Prop :=
  V.coact x = x ⊗ₜ[K] (1 : A) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
    V.onTest S g (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] x

theorem fixed_coact {V : G.Representation M} {x : M}
    (hx : V.coact x = x ⊗ₜ[K] (1 : A)) : Fixed V x := by
  refine ⟨hx,fun S _ _ g => ?_⟩
  rw [Representation.onTest_tmul,hx,Representation.specialize_tmul,one_smul,
    show g.eval.toLinearMap 1 = 1 from map_one g.eval]

theorem fixed_of_points (hd : G.separating) {V : G.Representation M} {x : M}
    (hx : ∀ g, V.onPoints g x = x) : Fixed V x := by
  apply fixed_coact
  apply hd.tensor
  intro g
  rw [Bar.FiniteGroup.slice_simple,show g.eval.toLinearMap 1 = 1 from map_one g.eval,one_smul]
  exact hx g

theorem Fixed.map {V : G.Representation M} {W : G.Representation N} {f : M →ₗ[K] N}
    {x : M} (hx : Fixed V x) (hf : V.TestMap W f) : Fixed W (f x) := by
  apply fixed_coact
  rw [(Representation.intertwines_test _ _ _).mpr hf,hx.1,TensorProduct.map_tmul]
  rfl

theorem Fixed.pair [Module.Finite K M] (hd : G.separating) (V : G.Representation M)
    {f : Module.Dual K M} (hf : Fixed (contra hd V) f)
    {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) (z : S ⊗[K] M) :
    pairing (1 ⊗ₜ[K] f) (V.onTest S g z) = pairing (1 ⊗ₜ[K] f) z := by
  have e := contra_test hd V g⁻¹ (1 ⊗ₜ[K] f) z
  rw [hf.2 S g⁻¹,inv_inv] at e
  exact e.symm

namespace Tower
variable [CharP K 2] [IsNoetherianRing R] {U : IndexedAlgebra K R ℤ}
    [Module.Finite K (U.space 0)] {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (L : Internal U) (hd : G.separating)
    {n : ℕ} {p : ℤ} [Module.Finite K (LocalCohomology U n (-p))]
    {w : LimitDual U n p}

theorem fixed_limit (hw : ∀ g, limitAction h n p g w = w) : Fixed (Y.limit L hd n p) w :=
  fixed_of_points hd (by rw [Y.limit_point]; exact hw)

theorem fixed_degree (hw : Fixed (Y.limit L hd n p) w) (m : ℕ) :
    Fixed (Y.degreeDual L hd m n (-p)) (degreeCoordinate L m n p w) :=
  hw.map (Y.degree_projection L hd m)

theorem fixed_piece (hw : Fixed (Y.limit L hd n p) w) (m : ℕ) :
    Fixed (Y.pieceDual L hd m n (-p)) (coordinate U m n p w) :=
  hw.map (Y.projection L hd n p m)

theorem invariant (hw : Fixed (Y.limit L hd n p) w) (m : ℕ) (S : Type)
    [CommRing S] [Algebra K S] (g : G.Point S) (z : S ⊗[K] Degree U m n (-p)) :
    pairing (1 ⊗ₜ[K] degreeCoordinate L m n p w) ((Y.degree m n (-p)).onTest S g z) =
      pairing (1 ⊗ₜ[K] degreeCoordinate L m n p w) z := by
  let := degree_finite L m n (-p)
  exact Fixed.pair hd _ (Y.fixed_degree L hd hw m) g z

end Tower
end
end CharTwo.Canonical.Stage
