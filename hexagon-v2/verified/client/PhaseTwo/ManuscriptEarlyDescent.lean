import CharTwo.VertexInjRetract
import CharTwo.VertexOrbitOpenFlat
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # The split flat descent used in Corollary 10.2 -/

namespace PhaseTwo.Manuscript.Descent
noncomputable section
open CharTwo CharTwo.Bar CharTwo.Vertex
open scoped TensorProduct
set_option autoImplicit false

variable {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Tensor–restriction adjunction on arbitrary modules. -/
theorem restrict_injective (hf : OrbitOpen.Flat R S) (h : IsInjectiveModule S M) :
    IsInjectiveModule R M := by
  intro U W _ _ _ _ j hj f
  have hj' : Function.Injective (j.baseChange S) := hf j hj
  obtain ⟨g,hg⟩ := h _ hj' (f.liftBaseChange S)
  refine ⟨(LinearMap.liftBaseChangeEquiv S).symm g,LinearMap.ext fun u => ?_⟩
  have he := LinearMap.congr_fun hg (1 ⊗ₜ[R] u)
  rw [LinearMap.comp_apply,LinearMap.baseChange_tmul,LinearMap.liftBaseChange_one_tmul] at he
  exact he

theorem restrict_dimension (hf : OrbitOpen.Flat R S) {n : ℕ} (h : InjDimLE S n M) :
    InjDimLE R n M := by
  induction n generalizing M with
  | zero =>
    rw [InjDimLE] at h ⊢
    exact restrict_injective hf h
  | succ n ih =>
    obtain ⟨E,N,_,_,_,_,i,p,he,hs,hn⟩ := Injective.resolve_iff.mp h
    let _ : Module R E := Module.compHom E (algebraMap R S)
    let _ : Module R N := Module.compHom N (algebraMap R S)
    let _ : IsScalarTower R S E := IsScalarTower.of_compHom R S E
    let _ : IsScalarTower R S N := IsScalarTower.of_compHom R S N
    have hs' : Injective.Short (i.restrictScalars R) (p.restrictScalars R) := by
      refine ⟨hs.mono,?_,hs.epi⟩
      exact SetLike.ext fun x => show x ∈ LinearMap.range i ↔ x ∈ LinearMap.ker p from
        SetLike.ext_iff.mp hs.exact x
    exact hs'.resolve (restrict_injective hf he) (ih hn)

/-- For the normalized orbit ring the projection onto degree zero of the
central translation grading provides u. The flatness hypothesis uses the
same tensor criterion as the torsor calculations. -/
theorem gorenstein_of_split_flat [IsNoetherianRing R] (hf : OrbitOpen.Flat R S)
    (u : S →ₗ[R] R) (hu : u 1 = 1) (hs : Gorenstein S) : Gorenstein R := by
  obtain ⟨_,n,hn⟩ := hs
  refine ⟨inferInstance,n,Injective.retract (restrict_dimension hf hn)
    (Algebra.linearMap R S) u (fun r => ?_)⟩
  change u (algebraMap R S r) = r
  rw [Algebra.algebraMap_eq_smul_one,map_smul,hu,smul_eq_mul,mul_one]

end
end PhaseTwo.Manuscript.Descent
