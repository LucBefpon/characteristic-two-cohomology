import CharTwo.VertexStageOmega

/-!
# Duality and inverse limits on the group functor in one internal degree
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K R A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [IsNoetherianRing R] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {U : IndexedAlgebra K R ℤ} [Module.Finite K (U.space 0)]
    {X : G.AlgebraAction R} {h : Graded U X}

structure Duality (L : Internal U) (hd : G.separating) (Y : Tower h) (n : ℕ) (p : ℤ)
    [Module.Finite K (LocalCohomology U n (-p))] : Prop where
  forward : (Y.omegaRep hd n p).TestMap (Y.limit L hd n p) (dualEquiv U n p).toLinearMap
  inverse : (Y.limit L hd n p).TestMap (Y.omegaRep hd n p) (dualEquiv U n p).symm.toLinearMap
  omega : ∀ V : G.Representation (Omega U n p),
    (∀ g x, V.onPoints g x = h.omegaAction n p g x) → V = Y.omegaRep hd n p
  determined : ∀ V : G.Representation (LimitDual U n p),
    (∀ m, V.TestMap (Y.pieceDual L hd m n (-p)) (coordinate U m n p)) → V = Y.limit L hd n p
  pullback : ∀ {m k} (e : m ≤ k),
    (Y.degreeDual L hd k n (-p)).TestMap (Y.degreeDual L hd m n (-p))
      (degreeMap U e n (-p)).dualMap
  projections : ∀ m, (Y.limit L hd n p).TestMap (Y.degreeDual L hd m n (-p))
    (degreeCoordinate L m n p)
  universal : ∀ {W : Type} [AddCommGroup W] [Module K W] (V : G.Representation W)
      (f : ∀ m, W →ₗ[K] Module.Dual K (Piece U m n (-p))),
    (∀ m, V.TestMap (Y.pieceDual L hd m n (-p)) (f m)) →
    (∀ {m k} (e : m ≤ k) w, (transition U e n (-p)).dualMap (f k w) = f m w) →
    ∃! a : W →ₗ[K] LimitDual U n p, V.TestMap (Y.limit L hd n p) a ∧
      ∀ m, (coordinate U m n p).comp a = f m
  base : ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (t : S ⊗[K] LimitDual U n p),
    baseEquiv S L n p ((Y.limit L hd n p).onTest S g t) =
      Y.systemAction L hd n p S g (baseEquiv S L n p t)
  pairing : ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (t : S ⊗[K] LimitDual U n p)
      (m : ℕ) (x : S ⊗[K] Piece U m n (-p)),
    Stage.pairing ((coordinate U m n p).baseChange S ((Y.limit L hd n p).onTest S g t)) x =
      Stage.pairing ((coordinate U m n p).baseChange S t) ((Y.piece m n (-p)).onTest S g⁻¹ x)

theorem duality (L : Internal U) (hd : G.separating) (Y : Tower h) (n : ℕ) (p : ℤ)
    [Module.Finite K (LocalCohomology U n (-p))] : Duality L hd Y n p where
  forward := Y.omega_limit L hd n p
  inverse := Y.limit_omega L hd n p
  omega := Y.omega_unique hd n p
  determined := Y.limit_unique L hd n p
  pullback e := Y.degree_dual_transition L hd e n (-p)
  projections := Y.degree_projection L hd
  universal V := Y.limit_universal L hd V
  base S _ _ g := Y.base_equivariant L hd n p S g
  pairing S _ _ g := Y.limit_pair L hd n p S g

end
end CharTwo.Canonical.Stage
