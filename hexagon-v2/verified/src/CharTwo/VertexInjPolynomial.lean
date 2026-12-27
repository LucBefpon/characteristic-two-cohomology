import CharTwo.VertexInjVariable
import Mathlib.Algebra.Polynomial.Module.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# An injective dimension bound for polynomial rings over fields

The bound is the number of variables and holds for every module,
including modules that are not finitely generated.
-/

noncomputable section
namespace CharTwo.Vertex.Injective

open Polynomial
set_option autoImplicit false

variable {σ K P R : Type} [Field K] [CommRing P] [CommRing R]

theorem power_independent (P : Type) [CommRing P] :
    LinearIndependent P (fun n : ℕ => (X : P[X])^n) := by
  rw [linearIndependent_iff']
  intro S c hc i hi
  have he := congrArg (fun p : P[X] => p.coeff i) hc
  change (∑ n ∈ S, c n • (X : P[X])^n).coeff i = (0 : P[X]).coeff i at he
  rw [finsetSum_coeff,coeff_zero] at he
  simpa only [AddMonoidAlgebra.coeff_smul_apply,coeff_X_pow,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,ite_eq_left hi] using he

theorem power_span (P : Type) [CommRing P] :
    ⊤ ≤ Submodule.span P (Set.range fun n : ℕ => (X : P[X])^n) := by
  intro p _
  rw [p.as_sum_support_C_mul_X_pow]
  apply Submodule.sum_mem
  intro n _
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n,rfl⟩)

theorem polynomial_step {n : ℕ} (h : AllLE P n) (e : P[X] ≃+* R) : AllLE R (n+1) := by
  let := (e.toRingHom.comp Polynomial.C).toAlgebra
  let L : P[X] →ₗ[P] R := {
    toFun := e
    map_add' := map_add e
    map_smul' := fun a x => by
      change e (a • x) = a • e x
      rw [Polynomial.smul_eq_C_mul,map_mul,Algebra.smul_def]
      rfl }
  let E := LinearEquiv.ofBijective L e.bijective
  let b := Module.Basis.mk (power_independent P) (power_span P)
  apply add_variable h (b.map E) (e X)
  intro i
  have he : b i = X^i := congrFun (Module.Basis.coe_mk (power_independent P) (power_span P)) i
  rw [Module.Basis.map_apply,he]
  exact map_pow e X i

theorem field_quotient [Algebra K R] (h : Function.Surjective (algebraMap K R)) : AllLE R 0 := by
  intro M _ _
  rw [InjDimLE]
  intro U V _ _ _ _ i hi f
  let : Module K U := Module.compHom U (algebraMap K R)
  let : Module K V := Module.compHom V (algebraMap K R)
  let : Module K M := Module.compHom M (algebraMap K R)
  let : IsScalarTower K R U := IsScalarTower.of_compHom K R U
  let : IsScalarTower K R V := IsScalarTower.of_compHom K R V
  let : IsScalarTower K R M := IsScalarTower.of_compHom K R M
  obtain ⟨p,hp⟩ := (i.restrictScalars K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let g := (f.restrictScalars K).comp p
  let G : V →ₗ[R] M := {
    toFun := g
    map_add' := map_add g
    map_smul' := fun r x => by
      obtain ⟨c,rfl⟩ := h r
      change g (algebraMap K R c • x) = algebraMap K R c • g x
      rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,map_smul] }
  refine ⟨G,LinearMap.ext fun x => ?_⟩
  change f (p (i x)) = f x
  exact congrArg f (LinearMap.congr_fun hp x)

/-- The polynomial ring itself and every one of its modules satisfy
the injective dimension bound. -/
theorem polynomial (K σ : Type) [Field K] [Fintype σ] :
    AllLE (MvPolynomial σ K) (Fintype.card σ) := by
  suffices h : ∀ n, ∀ (ι : Type) [Fintype ι], Fintype.card ι = n →
      AllLE (MvPolynomial ι K) n from h _ σ rfl
  intro n
  induction n with
  | zero =>
    intro ι _ h
    let := Fintype.card_eq_zero_iff.mp h
    exact field_quotient (K := K) (MvPolynomial.C_surjective ι)
  | succ n ih =>
    intro ι _ h
    let e := (MvPolynomial.renameEquiv K (Fintype.equivFinOfCardEq h)).trans
      (MvPolynomial.finSuccEquiv K n)
    exact polynomial_step (ih (Fin n) (Fintype.card_fin n)) e.symm.toRingEquiv

end CharTwo.Vertex.Injective
