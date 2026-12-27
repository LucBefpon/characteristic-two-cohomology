import TargetBridgeProduct
import TargetBridgePoint

/-! Specialize an actual product chart at a rational group element
using the residue field of the target point. No closedness is needed. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.AffineGroup Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000

variable {K R A L Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing L] [Algebra K L] {G : AffineGroup K A}

theorem specialize_comp (u : R →ₐ[K] L) (g : G.Point K) :
    u.comp (AffineGroup.specialize R g) = productMap u (base L g).eval := by
  have he : u.comp (base R g).eval = (base L g).eval := congrArg Point.eval (extend_base g u)
  apply AlgHom.ext
  intro t
  exact (product_apply (AlgHom.id K R) (base R g).eval u t).trans
    (congrArg (fun v => productMap u v t) he)

theorem point_comp (X : G.AlgebraAction R) (u : R →ₐ[K] L) (g : G.Point K) :
    u.comp (X.act g) = X.point u (base L g) := by
  rw [AlgebraAction.act,X.point_extend,extend_base]
  rfl

variable [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {U : Opens Y} {y : Y}

theorem Binary.residue_pair (b : Binary P (Spec K A) M) (c : Chart P R U)
    (m : y ∈ U) (g : G.Point K) :
    (b.rectangle c (Spec.chart K A)).pt (comap (AffineGroup.specialize R g).toRingHom (c.spec ⟨y,m⟩)) =
      (b.pair (canonicalPoint P y) (Spec.map (base (kappa P y) g).eval)).pt ⊥ := by
  let u := (residue P y).comp (c.eval ⟨y,m⟩)
  let w := (base (kappa P y) g).eval
  have he : comap (AffineGroup.specialize R g).toRingHom (c.spec ⟨y,m⟩) =
      comap (productMap u w).toRingHom ⊥ := by
    dsimp only [w]
    rw [←c.residue_comap m, ←specialize_comp u g]
    rfl
  rw [he]
  have hp := b.specialize c (Spec.chart K A) u w
  have hc : c.fromSpec u = canonicalPoint P y := c.residue_point m
  rw [hc] at hp
  exact congrArg (fun f => Hom.pt f ⊥) hp

#print axioms specialize_comp
#print axioms point_comp
#print axioms Binary.residue_pair

end
end TargetBridge
