import PhaseTwo.YonedaScalarSequence
import CharTwo.VertexStageAlgebra
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Extending a single module over an algebra after a field extension -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra L B]
    {F : A →+* B} {X Y : Obj A} {X' Y' : Obj B} {n : ℕ}

@[instance_reducible] def scalars (K : Type) [Field K] {A : Type} [Ring A] [Algebra K A]
    (X : Obj A) : Module K X.V :=
  Module.compHom X.V (algebraMap K A)
attribute [local instance] scalars

theorem tower (K : Type) [Field K] {A : Type} [Ring A] [Algebra K A]
    (X : Obj A) : IsScalarTower K A X.V :=
  IsScalarTower.of_compHom K A X.V
attribute [local instance] tower

def tensorRep (L : Type) [Field L] [Algebra K L] (X : Obj A) :
    L ⊗[K] A →ₐ[L] Module.End L (L ⊗[K] X.V) :=
  Algebra.TensorProduct.lift (Algebra.ofId L _)
    ((Canonical.Stage.endomorphisms K L X.V).comp (Algebra.lsmul K (A := A) K X.V))
    (fun c _ => Algebra.commutes c _)

theorem tensorRep_tmul (c d : L) (a : A) (x : X.V) :
    tensorRep (K := K) L X (c ⊗ₜ[K] a) (d ⊗ₜ[K] x) = (c*d) ⊗ₜ[K] (a • x) := by
  change c • ((Algebra.lsmul K (A := A) K X.V a).baseChange L (d ⊗ₜ[K] x)) = _
  rw [LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul]
  rfl

theorem realizeModule {M : Type} [AddCommGroup M] [Module L M]
    (r : B →ₐ[L] Module.End L M) :
    ∃ (Y : Obj B) (e : M ≃ₗ[L] Y.V), ∀ (b : B) x, e (r b x) = b • e x := by
  have aux (Y : Obj B) (d : M ≃+ Y.V) (hd : ∀ (b : B) x, d (r b x) = b • d x) :
      ∃ e : M ≃ₗ[L] Y.V, ∀ (b : B) x, e (r b x) = b • e x := by
    refine ⟨{ __ := d, map_smul' := ?_ }, hd⟩
    intro c z
    change d (c • z) = algebraMap L B c • d z
    rw [← hd,r.commutes]
    rfl
  let : Module B M := Module.compHom M r.toRingHom
  exact ⟨⟨M⟩,aux ⟨M⟩ (AddEquiv.refl M) (fun _ _ => rfl)⟩

theorem extended_exists (t : L ⊗[K] A ≃ₐ[L] B)
    (ht : ∀ a, t ((1 : L) ⊗ₜ[K] a) = F a) (X : Obj A) :
    ∃ (X' : Obj B) (i : X.V →ₛₗ[F] X'.V), Extended K L F i := by
  let r := (tensorRep (K := K) L X).comp t.symm.toAlgHom
  obtain ⟨Y,e,he⟩ := realizeModule r
  let i : X.V →ₛₗ[F] Y.V := {
    toFun := fun x => e ((1 : L) ⊗ₜ[K] x)
    map_add' := fun x y => by rw [TensorProduct.tmul_add,map_add]
    map_smul' := fun a x => by
      change e ((1 : L) ⊗ₜ[K] (a • x)) = F a • e ((1 : L) ⊗ₜ[K] x)
      rw [← he]
      change _ = e (tensorRep (K := K) L X (t.symm (F a)) ((1 : L) ⊗ₜ[K] x))
      rw [← ht,t.symm_apply_apply,tensorRep_tmul,one_mul] }
  exact ⟨Y,i,e,fun _ => rfl⟩

end
end PhaseTwo.YonedaScalar
