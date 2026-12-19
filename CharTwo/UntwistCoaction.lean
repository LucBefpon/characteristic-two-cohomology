import CharTwo.UntwistTensor

/-!
# The rational action obtained by inverse scalar change

The assertion is independent of the construction of the factored
action. It holds for any action of the relative twist pulling back
to the original action. The identity is a tensor equality and also
a commutative diagram of points on arbitrary commutative algebras.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct AffineGroup Relative
variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}


namespace AffineGroup.AlgebraAction

variable [IsAlgClosed K] [Algebra.FiniteType K A] (X : G.AlgebraAction B)
    (s : G.Smooth) (hf : Representation.FactorsFrobenius X.rep)
    {Y : G.frobeniusTwist.AlgebraAction B}
    (hy : X.Over Y G.relativeFrobenius (AlgHom.id K B))

include hy in
theorem untwist_coaction (b : B) :
    G.untwistTensor B ((X.untwist s hf).ρ (Untwist.of K B b)) = Untwist.of K _ (Y.ρ b) := by
  apply (Untwist.of K _).symm.injective
  apply liftRight_inj B _ (G.relativeFrobenius_injective s)
  rw [RingEquiv.symm_apply_apply,over_id_iff.mp hy]
  apply (G.separating_of_smooth s).specialize_ext
  intro g
  change specialize B g (liftRight B G.relativeFrobenius.pull
    (Untwist.val (G.untwistTensor B ((X.untwist s hf).ρ (Untwist.of K B b))))) = _
  rw [G.untwistTensor_specialize]
  change Untwist.val ((X.untwist s hf).act g (Untwist.of K B b)) = X.act g b
  rw [X.untwist_act]
  rfl

include hy in
theorem untwist_points (p : B →ₐ[K] R) (g : G.frobeniusTwist.Point R) :
    (X.untwist s hf).point (Untwist.forward p) (G.untwistPoint R g) =
      Untwist.forward (Y.point p g) := by
  apply AlgHom.ext
  intro b
  obtain ⟨b,rfl⟩ := (Untwist.of K B).surjective b
  rw [point_def,← G.untwistTensor_eval,X.untwist_coaction s hf hy]
  rfl

/-- The original Frobenius factorization and the identity after
inverse scalar change give equivalent characterizations. -/
theorem untwist_points_iff :
    X.Over Y G.relativeFrobenius (AlgHom.id K B) ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S) (g : G.frobeniusTwist.Point S),
        (X.untwist s hf).point (Untwist.forward p) (G.untwistPoint S g) =
          Untwist.forward (Y.point p g) := by
  refine ⟨fun h _ _ _ => X.untwist_points s hf h,fun h => ?_⟩
  obtain ⟨Z,hz,_⟩ := (X.frobenius_factor_iff s).mp hf
  have he : Z.ρ = Y.ρ := by
    rw [← Z.point_universal,← Y.point_universal]
    apply (Untwist.pointEquiv (K := K) B _).injective
    rw [Untwist.pointEquiv_forward,Untwist.pointEquiv_forward,← X.untwist_points s hf hz,h]
  apply over_id_iff.mpr
  rw [←he]
  exact over_id_iff.mp hz

/-- Untwisting identifies a unique action of the scalar twist. -/
theorem untwist_factor :
    ∃! Y : G.frobeniusTwist.AlgebraAction B,
      X.Over Y G.relativeFrobenius (AlgHom.id K B) ∧
      (∀ b : B, G.untwistTensor B ((X.untwist s hf).ρ (Untwist.of K B b)) =
        Untwist.of K _ (Y.ρ b)) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S) (g : G.frobeniusTwist.Point S),
        (X.untwist s hf).point (Untwist.forward p) (G.untwistPoint S g) =
          Untwist.forward (Y.point p g) := by
  obtain ⟨Y,hy,hu⟩ := (X.frobenius_factor_iff s).mp hf
  exact ⟨Y,⟨hy,X.untwist_coaction s hf hy,(X.untwist_points_iff s hf).mp hy⟩,
    fun Z hz => hu Z hz.1⟩

end AffineGroup.AlgebraAction
end
end CharTwo

