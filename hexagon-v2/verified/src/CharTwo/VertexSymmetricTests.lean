import CharTwo.VertexSymmetricDifferential
import CharTwo.VertexMatrixConeBase
import CharTwo.ConeAction

/-!
# The differential as a polynomial law on all tangent points

Each test point is a tangent vector over the test ring, equivalently
an element of the Lie algebra after scalar extension. On these points
the generator formula evaluates to the actual restricted square, even
for a nonreduced test ring.
-/

namespace CharTwo.AffineGroup.Cochains
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (U : G.Cochains R)

def points (S : Type) [CommRing S] [Algebra K S] :
    (R →ₐ[K] S) ≃ G.tangentVectors S where
  toFun p := ⟨G.vector (p.comp U.fromQ.toAlgHom), G.vector_derives _⟩
  invFun v := (G.ofVector v.val).comp U.toQ.toAlgHom
  left_inv p := by
    apply AlgHom.ext
    intro x
    change G.ofVector (G.vector (p.comp U.fromQ.toAlgHom)) (U.toQ x) = _
    rw [G.ofVector_vector, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fromQ_toQ]
  right_inv v := by
    apply Subtype.ext
    change G.vector (((G.ofVector v.val).comp U.toQ.toAlgHom).comp U.fromQ.toAlgHom) = _
    have h : ((G.ofVector v.val).comp U.toQ.toAlgHom).comp U.fromQ.toAlgHom =
        G.ofVector v.val := AlgHom.ext fun x => congrArg (G.ofVector v.val) (U.toQ_fromQ x)
    rw [h, G.vector_ofVector v.property]

theorem points_val (p : R →ₐ[K] S) :
    (U.points S p).val = G.vector (p.comp U.fromQ.toAlgHom) := rfl

theorem points_apply (p : R →ₐ[K] S) (a : A) :
    (U.points S p).val a = p (U.linear (G.jetCovector a)) := by
  rw [points_val, G.vector_apply, G.linearJet_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, fromQ_linear]

theorem points_comp (p : R →ₐ[K] S) (f : S →ₐ[K] T) :
    (U.points T (f.comp p)).val = f.toLinearMap.comp (U.points S p).val := rfl

theorem points_change (V : G.Cochains T) (p : T →ₐ[K] S) :
    U.points S (p.comp (U.change V).toAlgHom) = V.points S p := by
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  rw [points_apply, points_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    SymmetricModel.change_linear]

theorem eval_jet (v : G.tangentVectors S) (a : A) :
    (U.points S).symm v (U.linear (G.jetCovector a)) = v.val a := by
  rw [← U.points_apply, Equiv.apply_symm_apply]

/-- The evaluation of the differential on every covector and test point. -/
theorem D_test (v : G.tangentVectors S) (ℓ : Module.Dual K G.lie) :
    (U.points S).symm v (U.D.d (U.linear ℓ)) =
      (U.points S).symm (tangentSquare v) (U.linear ℓ) := by
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective ℓ
  rw [U.eval_jet]
  change G.ofVector v.val (U.toQ (U.D.d _)) = G.conv v.val v.val a
  rw [toQ_D, toQ_linear, ← G.linearJet_apply, G.vector_square, G.vector_ofVector v.property]

theorem D_point (p : R →ₐ[K] S) (ℓ : Module.Dual K G.lie) :
    p (U.D.d (U.linear ℓ)) =
      (U.points S).symm (tangentSquare (U.points S p)) (U.linear ℓ) := by
  simpa only [Equiv.symm_apply_apply] using U.D_test (U.points S p) ℓ

/-- All-test-algebra uniqueness needs no independent degree hypothesis. -/
theorem D_test_unique (δ : Derivation K R R)
    (hsq : ∀ (S : Type) [CommRing S] [Algebra K S] (v : G.tangentVectors S) ℓ,
      (U.points S).symm v (δ (U.linear ℓ)) =
        (U.points S).symm (tangentSquare v) (U.linear ℓ)) :
    δ = U.D.d := by
  apply U.deriv_ext
  intro ℓ
  have h := (hsq R (U.points R (AlgHom.id K R)) ℓ).trans
    (U.D_point (AlgHom.id K R) ℓ).symm
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- Test points with the tangent vector written in the scalar-extended Lie algebra. -/
def tensorPoints (S : Type) [CommRing S] [Algebra K S] :
    (R →ₐ[K] S) ≃ S ⊗[K] G.lie :=
  (U.points S).trans (G.tangentBaseChange S).symm.toEquiv

theorem eval_tensor (v : S ⊗[K] G.lie) (ℓ : Module.Dual K G.lie) :
    (U.tensorPoints S).symm v (U.linear ℓ) =
      LinearMap.liftBaseChange S ((Algebra.ofId K S).toLinearMap.comp ℓ) v := by
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective ℓ
  change (U.points S).symm (G.extendTangent S v) _ = _
  rw [eval_jet]
  induction v using TensorProduct.inductionOn with
  | add v w hv hw =>
    rw [map_add, Submodule.coe_add, LinearMap.add_apply, hv, hw, map_add]
  | tmul s v =>
    rw [G.extendTangent_tmul, LinearMap.liftBaseChange_tmul]
    rfl

theorem eval_tmul (s : S) (v : G.lie) (ℓ : Module.Dual K G.lie) :
    (U.tensorPoints S).symm (s ⊗ₜ[K] v) (U.linear ℓ) =
      s * algebraMap K S (ℓ v) := by
  rw [eval_tensor, LinearMap.liftBaseChange_tmul]
  rfl

/-- The generator formula over `S` pairs the extended covector with
the restricted square in the scalar extension of the Lie algebra. -/
theorem D_tensor (v : S ⊗[K] G.lie) (ℓ : Module.Dual K G.lie) :
    (U.tensorPoints S).symm v (U.D.d (U.linear ℓ)) =
      LinearMap.liftBaseChange S ((Algebra.ofId K S).toLinearMap.comp ℓ)
        ((G.tangentBaseChange S).symm (tangentSquare (G.tangentBaseChange S v))) := by
  rw [← U.eval_tensor]
  change (U.points S).symm (G.tangentBaseChange S v) _ =
    (U.points S).symm ((G.tangentBaseChange S) ((G.tangentBaseChange S).symm _)) _
  rw [LinearEquiv.apply_symm_apply, D_test]

end
end CharTwo.AffineGroup.Cochains
