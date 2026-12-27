import CharTwo.VertexStageScalar

/-!
# Scalar multiplication after a test extension

The natural action of the extended ring S ⊗ R on S ⊗ M is expressed as
an S-algebra homomorphism to S-linear endomorphisms.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open scoped TensorProduct
set_option autoImplicit false
variable {K R S M : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]

def endomorphisms (K S M : Type) [Field K] [CommRing S] [Algebra K S]
    [AddCommGroup M] [Module K M] :
    Module.End K M →ₐ[K] Module.End S (S ⊗[K] M) where
  toFun f := f.baseChange S
  map_zero' := map_zero (LinearMap.baseChangeHom K S M M)
  map_add' := map_add (LinearMap.baseChangeHom K S M M)
  map_one' := LinearMap.baseChange_id
  map_mul' f g := LinearMap.baseChange_comp g f
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,LinearMap.baseChange_smul]
    exact congrArg (a • ·) (LinearMap.baseChange_id (A := S) (M := M) (R := K))

def extendedScalar (K R S M : Type) [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [AddCommGroup M] [Module K M] [Module R M]
    [IsScalarTower K R M] : S ⊗[K] R →ₐ[S] Module.End S (S ⊗[K] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    ((endomorphisms K S M).comp (Algebra.lsmul K (A := R) K M))
    (fun s _ => Algebra.commutes s _)

theorem extendedScalar_tmul (s c : S) (a : R) (x : M) :
    extendedScalar K R S M (s ⊗ₜ[K] a) (c ⊗ₜ[K] x) = (s*c) ⊗ₜ[K] (a • x) := by
  change s • ((Algebra.lsmul K (A := R) K M a).baseChange S (c ⊗ₜ[K] x)) = _
  rw [LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul]
  rfl

end
end CharTwo.Canonical.Stage
