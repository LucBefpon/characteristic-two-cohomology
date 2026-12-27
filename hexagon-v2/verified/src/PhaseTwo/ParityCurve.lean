import PhaseTwo.ParitySupport
import PhaseTwo.ParityFibers
import PhaseTwo.ParityNormalize

/-!
# Incompatibility of the two fibers

Finite normalization makes the two special fibers vector spaces of
the same dimension. The rational branch is the only odd contribution
to the fiber over zero and all contributions over one are even.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo.ExtensionA204.ChowObstruction Module Polynomial
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {F A : Type} [Field F] [CharP F 2] [CommRing A] [Algebra F A] [IsDomain A]
    [Algebra.FiniteType F A] {a b : F}

theorem Curve.contradiction (c : Curve a b A) (ha : PurelyInsepQuadFormAniso a b)
    {B L : Type} [Field L] [CommRing B] [IsDedekindDomain B] [Algebra F[X] B] [Algebra F B]
    [IsScalarTower F F[X] B] [Module.Finite F[X] B] [Module.IsTorsionFree F[X] B]
    [Algebra A L] [IsFractionRing A L] [Algebra B L] [IsFractionRing B L]
    [Algebra F L] [IsScalarTower F A L] [IsScalarTower F B L]
    (ht : algebraMap A L c.t = algebraMap B L (algebraMap F[X] B X))
    (hm : ∀ x : B, IsIntegral A (algebraMap B L x)) : False := by
  let := Algebra.FiniteType.isNoetherianRing F A
  let T := algebraMap F[X] B X
  have hd : Module.Finite F (B ⧸ Ideal.span {T}) ∧ Module.Finite F (B ⧸ Ideal.span {T-1}) ∧
      finrank F (B ⧸ Ideal.span {T}) = finrank F (B ⧸ Ideal.span {T-1}) := by
    have h₀ : over B (0 : F) = Ideal.span {T} := by
      rw [over,map_zero,sub_zero]
    have h₁ : over B (1 : F) = Ideal.span {T-1} := by
      rw [over,map_one,map_sub,map_one]
    have h := fiber_dimensions F B
    unfold Fiber at h
    rw [h₀,h₁] at h
    exact h
  obtain ⟨h₀,h₁,he⟩ := hd
  obtain ⟨n,⟨m,hm⟩,hn⟩ := c.odd_zero L T ht ha hm
  obtain ⟨k,hk⟩ := c.even_one L T ht ha
  omega

theorem Curve.impossible (c : Curve a b A) (ha : PurelyInsepQuadFormAniso a b)
    (hF : FinitePowers F[X]) : False := by
  let : Algebra F[X] A := (aeval (R := F) c.t).toRingHom.toAlgebra
  let : IsScalarTower F F[X] A :=
    IsScalarTower.of_algebraMap_eq (fun x => ((aeval c.t).commutes x).symm)
  let L := FractionRing A
  let K := FractionRing F[X]
  have hi : Function.Injective (algebraMap F[X] L) := by
    rw [IsScalarTower.algebraMap_eq F[X] A L]
    exact (IsFractionRing.injective A L).comp c.parameter_injective
  let g : K →ₐ[F[X]] L := IsFractionRing.liftAlgHom
    (show Function.Injective (Algebra.ofId F[X] L) from hi)
  let : Algebra K L := g.toRingHom.toAlgebra
  let : IsScalarTower F[X] K L := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let : Module.Finite K L := c.finite_field (fun _ => rfl) K L
  let B := integralClosure F[X] L
  let : Module.Finite F[X] B := finite_integral_closure K L hF
  let : IsDedekindDomain B := dedekind_closure K L hF
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L B
  let : Module.IsTorsionFree F[X] B := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun x y he => hi ((IsScalarTower.algebraMap_apply F[X] B L x).trans
      ((congrArg (algebraMap B L) he).trans (IsScalarTower.algebraMap_apply F[X] B L y).symm)))
  apply c.contradiction (B := B) (L := L) ha
  · rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply F[X] A L]
    exact congrArg _ (aeval_X c.t).symm
  · intro x
    exact IsIntegral.tower_top (R := F[X]) (show IsIntegral F[X] x.val from x.property)

theorem no_challenge (ha : PurelyInsepQuadFormAniso a b) (hF : FinitePowers F[X]) :
    IsEmpty (Challenge a b) := by
  constructor
  intro h
  obtain ⟨B,_,_,_,_,⟨c⟩⟩ := h.curve
  exact c.impossible ha hF

end
end PhaseTwo.Parity
