import PhaseTwo.CanonicalDual
import PhaseTwo.CanonicalRationalCoaction
import CharTwo.VertexSchemeBase

/-!
# Equivariance of the local cohomology and dual comparison maps

For a point over the original field, extension commutes with the
action on every term of the resolution. In particular invariance on
the geometric canonical line descends even if rational points are
not dense.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} {h : Scalar.Extends K L e}
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}
variable (p : Compatible h U V)

open CharTwo.AffineGroup
variable {A : Type} [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
    (hx : Graded U X) (hy : Graded V Y)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

def liftPoint (L : Type) [Field L] [Algebra K L] (g : G.Point K) : (G.extendField L).Point L :=
  (G.restrictPoint L L).symm (base L g)

theorem liftPoint_inv (L : Type) [Field L] [Algebra K L] (g : G.Point K) :
    liftPoint L g⁻¹ = (liftPoint L g)⁻¹ := by
  unfold liftPoint
  rw [base_inv,map_inv]

include he

theorem scalar_action (g : G.Point K) (x : R) :
    e (X.act g x) = Y.act (liftPoint L g) (e x) := by
  have hh := ring_actionChange h he (liftPoint L g) ((1 : L) ⊗ₜ[K] x)
  unfold liftPoint at *
  rw [MulEquiv.apply_symm_apply,Representation.onTest_base,X.act_rep,h.equiv_one,h.equiv_one] at hh
  exact hh

theorem up_action (g : G.Point K) (n : ℕ) (x : I K R n) :
    up h n (action X g n x) = action Y (liftPoint L g) n (up h n x) := by
  induction n with
  | zero => exact scalar_action he g x
  | succ n ih =>
    apply up_ext h
    intro a
    rw [up_at,action_at,action_at,← liftPoint_inv,← scalar_action he,up_at,ih]

theorem Compatible.local_action (g : G.Point K) (x : LocalCohomology U n j) :
    p.localUp n j (hx.localAction g n j x) =
      hy.localAction (liftPoint L g) n j (p.localUp n j x) := by
  obtain ⟨x,rfl⟩ := cls_surjective U n j x
  rw [Graded.localAction_cls,p.up_cls,p.up_cls,Graded.localAction_cls]
  exact congrArg (cls V n j) (Subtype.ext (up_action he g _ x.val))

variable [CharP L 2] [IsNoetherianRing R] (T : Internal V)

theorem Compatible.omega_base (g : G.Point K) (w : Omega U n j) :
    p.omegaUp T (hx.omegaAction n j g w) = hy.omegaAction n j (liftPoint L g) (p.omegaUp T w) := by
  apply p.dual_ext T
  intro x
  change p.omegaUp T _ (p.localUp n _ x) =
    p.omegaUp T w (hy.localAction (liftPoint L g)⁻¹ n _ (p.localUp n _ x))
  rw [← liftPoint_inv,← p.local_action hx hy he,p.omega_eval,p.omega_eval]
  rfl

theorem Compatible.fixed_descend (w : Omega U n j)
    (hw : ∀ g, hy.omegaAction n j g (p.omegaUp T w) = p.omegaUp T w) (g : G.Point K) :
    hx.omegaAction n j g w = w := by
  apply p.omega_injective T
  rw [p.omega_base hx hy he,hw]

end
end PhaseTwo.CanonicalField
