import PhaseTwo.CoverUnique
import PhaseTwo.CoverTwistLift

/-!
# The semilinear automorphisms of the covering group

Rigidity holds even when the second candidate is a ring map and only
its restrictions to the target and the marked point are prescribed.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

theorem transform (t : Lift π σ) (z : L ⊗[K] A) :
    t.auto (π.pull z) = π.pull (coefficients σ A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul l a =>
    have e (r : L) : π.pull (r ⊗ₜ[K] a) = algebraMap L B r * π.pull (1 ⊗ₜ[K] a) := by
      rw [← Algebra.smul_def,← map_smul]
      congr 1
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [coefficients_apply,e l,e (σ l),map_mul,t.scalar,t.base]

omit [Algebra K B] in
theorem identity_criterion [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]
    (hπ : SchemeCover π) (u : B →+* B)
    (hb : ∀ z, u (π.pull z) = π.pull z) (he : ∀ b, Y.ε (u b) = Y.ε b) :
    ∀ b, u b = b := by
  let := hπ.reductive.domain
  let x : Y.Point B := ⟨{ u with
    commutes' := fun l => by rw [← π.pull.commutes l]; exact hb _ }⟩
  have h : π.point x = π.point Y.generic := Point.ext (AlgHom.ext hb)
  have hx := Rep.finite_lift_unique hπ.isogeny h Y.ε (Point.ext (AlgHom.ext he))
  exact fun b => congrArg (fun z : Y.Point B => z.eval b) hx

variable [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]

theorem rigid (hπ : SchemeCover π) (t : Lift π σ) (u : B →+* B)
    (hb : ∀ z, u (π.pull z) = π.pull (coefficients σ A z))
    (he : ∀ b, Y.ε (u b) = σ (Y.ε b)) (b : B) :
    u b = t.auto b := by
  have e := identity_criterion hπ (t.auto.symm.toAlgHom.toRingHom.comp u) (by
    intro z
    change t.auto.symm (u (π.pull z)) = _
    rw [hb,← transform t,t.auto.symm_apply_apply]) (by
    intro c
    change Y.ε (t.auto.symm (u c)) = _
    apply σ.injective
    rw [← t.counit,t.auto.apply_symm_apply,he]) b
  exact (t.auto.symm_apply_eq.mp e)

theorem action_one (hπ : SchemeCover π) (t : Lift π (AlgEquiv.refl : L ≃ₐ[K] L)) (b : B) :
    t.auto b = b := by
  refine (rigid hπ t (RingHom.id _) ?_ (fun _ => rfl) b).symm
  intro z
  rw [RingHom.id_apply]
  apply congrArg π.pull
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,← hx,← hy]
  | tmul l a => rfl

theorem action_mul (hπ : SchemeCover π) (s : Lift π σ) (t : Lift π τ)
    (u : Lift π (σ.trans τ)) (b : B) : t.auto (s.auto b) = u.auto b := by
  apply rigid hπ u (t.auto.toAlgHom.toRingHom.comp s.auto.toAlgHom.toRingHom)
  · intro z
    change t.auto (s.auto (π.pull z)) = _
    rw [transform,transform]
    apply congrArg π.pull
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul l a => rfl
  intro c
  change Y.ε (t.auto (s.auto c)) = _
  rw [t.counit,s.counit]
  rfl

theorem lifts [IsScalarTower K L B] (hπ : SchemeCover π) :
    ∀ σ : L ≃ₐ[K] L, Nonempty (Lift π σ) :=
  exists_lift hπ (Cover.unique hπ)

end
end PhaseTwo.CoverField
