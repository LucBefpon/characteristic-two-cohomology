import CharTwo.VertexInjRetract
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Restricting an injective resolution along scalar extension

For B = R ⊗[K] L the restriction of Hom_K(B,M) identifies with
Hom_K(R,Hom_K(L,M)). This is injective as an R-module. Every
injective B-module is a direct summand of such a coinduced module.
-/

noncomputable section
namespace CharTwo.Vertex.ScalarRestriction

open Bar
open scoped TensorProduct
set_option autoImplicit false

variable {K R L M : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L]
    [AddCommGroup M]

theorem restricted_coinduced (K R L M : Type) [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra K L] [AddCommGroup M] [Module K M] :
    let _ : Module R (Coind K (R ⊗[K] L) M) :=
      Module.compHom _ (algebraMap R (R ⊗[K] L))
    IsInjectiveModule R (Coind K (R ⊗[K] L) M) := by
  let _ : Module R (Coind K (R ⊗[K] L) M) :=
    Module.compHom _ (algebraMap R (R ⊗[K] L))
  let a : Coind K (R ⊗[K] L) M →ₗ[R] Coind K R (L →ₗ[K] M) :=
    { toFun f := Coind.ofLin (TensorProduct.curry f.lin)
      map_add' f g := Coind.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' r f := by
        apply Coind.ext
        intro x
        apply LinearMap.ext
        intro c
        change f ((x ⊗ₜ[K] c) * algebraMap R (R ⊗[K] L) r) = f ((x*r) ⊗ₜ[K] c)
        rw [Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
          Algebra.TensorProduct.tmul_mul_tmul,mul_one] }
  have hi : Function.Injective a := by
    intro f g he
    apply Coind.ext
    have hh : f.lin = g.lin := TensorProduct.ext' fun x c =>
      LinearMap.congr_fun (congrArg (fun z : Coind K R (L →ₗ[K] M) => z x) he) c
    exact fun y => LinearMap.congr_fun hh y
  have hs : Function.Surjective a := by
    intro f
    refine ⟨Coind.ofLin (TensorProduct.lift f.lin),Coind.ext fun x => LinearMap.ext fun c => ?_⟩
    exact TensorProduct.lift.tmul _ _
  let e := LinearEquiv.ofBijective a ⟨hi,hs⟩
  have hh : IsInjectiveModule R (Coind K R (L →ₗ[K] M)) := Coind.injective K R (L →ₗ[K] M)
  exact @IsInjectiveModule.retract R (Coind K R (L →ₗ[K] M)) (Coind K (R ⊗[K] L) M)
    _ _ _ _ _ hh e.toLinearMap e.symm.toLinearMap e.symm_apply_apply

variable [Module (R ⊗[K] L) M] [Module R M] [IsScalarTower R (R ⊗[K] L) M]

theorem restrict_injective (h : IsInjectiveModule (R ⊗[K] L) M) :
    IsInjectiveModule R M := by
  let S := R ⊗[K] L
  let _ : Module K M := Module.compHom M (algebraMap K S)
  let _ : IsScalarTower K S M := IsScalarTower.of_compHom K S M
  let _ : Module R (Coind K S M) := Module.compHom _ (algebraMap R S)
  let _ : IsScalarTower R S (Coind K S M) := IsScalarTower.of_compHom R S _
  let i := Coind.adjoint (A := S) (LinearMap.id : M →ₗ[K] M)
  have hi : Function.Injective i := by
    intro x y he
    have hh : (1 : S) • x = (1 : S) • y := congrArg (fun f : Coind K S M => f 1) he
    rwa [one_smul,one_smul] at hh
  obtain ⟨p,hp⟩ := h i hi LinearMap.id
  have hin : IsInjectiveModule R (Coind K S M) := restricted_coinduced K R L M
  exact @IsInjectiveModule.retract R (Coind K S M) M _ _ _ _ _ hin (i.restrictScalars R)
    (p.restrictScalars R) (fun x => LinearMap.congr_fun hp x)

theorem restrict_dimension {n : ℕ} (h : InjDimLE (R ⊗[K] L) n M) :
    InjDimLE R n M := by
  induction n generalizing M with
  | zero =>
    rw [InjDimLE] at h ⊢
    exact restrict_injective h
  | succ n ih =>
    obtain ⟨E,N,_,_,_,_,i,p,he,hs,hn⟩ := Injective.resolve_iff.mp h
    let S := R ⊗[K] L
    let _ : Module R E := Module.compHom E (algebraMap R S)
    let _ : Module R N := Module.compHom N (algebraMap R S)
    let _ : IsScalarTower R S E := IsScalarTower.of_compHom R S E
    let _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
    have hs' : Injective.Short (i.restrictScalars R) (p.restrictScalars R) := by
      refine ⟨hs.mono,?_,hs.epi⟩
      exact SetLike.ext fun x => show x ∈ LinearMap.range i ↔ x ∈ LinearMap.ker p from
        (SetLike.ext_iff.mp hs.exact x)
    exact hs'.resolve (restrict_injective he) (ih hn)

end CharTwo.Vertex.ScalarRestriction
