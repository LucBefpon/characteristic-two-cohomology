import CharTwo.VertexSymmetricUniversal

/-!
# Scalar extension of the universal model and its homogeneous subspaces

The new coefficient algebra can have zero divisors or nilpotents.
This proves freeness over the extended base in addition to
the original test-ring universal property.
-/

namespace CharTwo.SymmetricModel
open scoped TensorProduct Pointwise
noncomputable section
set_option autoImplicit false

variable {K M R T : Type} [CommRing K] [AddCommGroup M] [Module K M]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    (U : SymmetricModel K M R) (S : Type) [CommRing S] [Algebra K S]

private theorem smul_unit {X : Type} [AddCommGroup X] [Module K X] (s : S) (x : X) :
    s • ((1 : S) ⊗ₜ[K] x) = s ⊗ₜ[K] x := by
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

/-- A symmetric algebra remains one over every commutative base extension. -/
def baseChange : SymmetricModel S (S ⊗[K] M) (S ⊗[K] R) where
  linear := U.linear.baseChange S
  universal B _ _ u := by
    let : Algebra K B := ((algebraMap S B).comp (algebraMap K S)).toAlgebra
    let : IsScalarTower K S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let v : M →ₗ[K] B := (u.restrictScalars K).comp (TensorProduct.mk K S M 1)
    let f : S ⊗[K] R →ₐ[S] B := Algebra.TensorProduct.lift
      (Algebra.ofId S B) (U.lift v) (fun _ _ => Commute.all _ _)
    have hf (x : R) : f ((1 : S) ⊗ₜ[K] x) = U.lift v x := by
      unfold f; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    refine ⟨f,?_,?_⟩
    · apply TensorProduct.AlgebraTensorModule.ext
      intro s m
      rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply,
        ← smul_unit S s (U.linear m), map_smul, hf, lift_linear, ← smul_unit S s m,
        map_smul]
      rfl
    · intro g hg
      have h : (g.restrictScalars K).comp Algebra.TensorProduct.includeRight = U.lift v := by
        apply U.hom_ext
        intro m
        rw [lift_linear]
        have e := LinearMap.congr_fun hg ((1 : S) ⊗ₜ[K] m)
        rw [LinearMap.comp_apply, LinearMap.baseChange_tmul] at e
        exact e
      apply Algebra.TensorProduct.ext'
      intro s x
      rw [← smul_unit S s x, map_smul, map_smul, hf]
      exact congrArg (s • ·) (DFunLike.congr_fun h x)

theorem baseChange_linear (s : S) (m : M) :
    (U.baseChange S).linear (s ⊗ₜ[K] m) = s ⊗ₜ[K] U.linear m :=
  LinearMap.baseChange_tmul _ _ _

theorem baseChange_change (V : SymmetricModel K M T) :
    ((U.baseChange S).change (V.baseChange S)).toAlgHom =
      Algebra.TensorProduct.map (AlgHom.id S S) (U.change V).toAlgHom := by
  symm
  apply (U.baseChange S).change_unique
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul s m =>
    rw [baseChange_linear, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom,change_linear,baseChange_linear]

theorem baseChange_range :
    LinearMap.range (U.baseChange S).linear = (LinearMap.range U.linear).baseChange S := by
  rw [Submodule.baseChange_eq_span, Submodule.map_coe]
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul s m =>
      rw [baseChange_linear,← smul_unit S s (U.linear m)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,⟨m,rfl⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
    exact ⟨(1 : S) ⊗ₜ[K] m, U.baseChange_linear S 1 m⟩

theorem baseChange_part (q : ℕ) :
    (U.baseChange S).part q = (U.part q).baseChange S := by
  rw [part, part, baseChange_range, ← Submodule.span_eq (LinearMap.range U.linear),
    Submodule.span_pow, Submodule.baseChange_span, Submodule.baseChange_span,
    Submodule.span_pow]
  exact congrArg (Submodule.span S) (Set.image_pow
    (Algebra.TensorProduct.includeRight : R →ₐ[K] S ⊗[K] R)
    (LinearMap.range U.linear : Set R) q).symm

end
end CharTwo.SymmetricModel
