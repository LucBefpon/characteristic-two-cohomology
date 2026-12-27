import PhaseTwo.ParityModules
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Equal dimensions of the two fibers

A finite torsion-free module over the polynomial ring in one variable
is free. Evaluating basis coordinates at the two parameters gives vector
spaces of exactly the same finite dimension.
-/
namespace PhaseTwo.Parity
noncomputable section
open Module Polynomial
set_option autoImplicit false

variable {F B : Type} [Field F] [CommRing B] [Algebra F B] [Algebra F[X] B]
    [IsScalarTower F F[X] B]

def over (B : Type) [CommRing B] [Algebra F[X] B] (r : F) : Ideal B :=
  Ideal.span {algebraMap F[X] B (X - C r)}

abbrev Fiber (B : Type) [CommRing B] [Algebra F[X] B] (r : F) := B ⧸ over B r

variable {I : Type}

def specialize (e : B ≃ₗ[F[X]] (I → F[X])) (r : F) : B →ₗ[F] (I → F) :=
  LinearMap.pi fun i => (aeval r).toLinearMap.comp
    ((LinearMap.proj i).comp (e.restrictScalars F).toLinearMap)

theorem specialize_apply (e : B ≃ₗ[F[X]] (I → F[X])) (r : F) (x : B) (i : I) :
    specialize e r x i = eval r (e x i) := rfl

theorem specialize_ker (e : B ≃ₗ[F[X]] (I → F[X])) (r : F) :
    (specialize e r).ker = (over B r).restrictScalars F := by
  ext x
  rw [LinearMap.mem_ker]
  change _ ↔ x ∈ over B r
  rw [over,Ideal.mem_span_singleton]
  constructor
  · intro h
    have hd (i : I) : X - C r ∣ e x i :=
      dvd_iff_isRoot.mpr ((specialize_apply e r x i).symm.trans (congrFun h i))
    choose c hc using hd
    refine ⟨e.symm c,?_⟩
    rw [← Algebra.smul_def]
    apply e.injective
    rw [map_smul,e.apply_symm_apply]
    exact funext hc
  · rintro ⟨y,rfl⟩
    rw [← Algebra.smul_def]
    ext i
    rw [specialize_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact dvd_iff_isRoot.mp (dvd_mul_right _ _)

theorem specialize_surjective (e : B ≃ₗ[F[X]] (I → F[X])) (r : F) :
    Function.Surjective (specialize e r) := by
  intro x
  refine ⟨e.symm (fun i => C (x i)),?_⟩
  ext i
  rw [specialize_apply,e.apply_symm_apply,eval_C]

def fiberEquiv (e : B ≃ₗ[F[X]] (I → F[X])) (r : F) : Fiber B r ≃ₗ[F] (I → F) :=
  (Submodule.quotEquivOfEq _ _ (specialize_ker e r).symm).trans
    ((specialize e r).quotKerEquivOfSurjective (specialize_surjective e r))

theorem fiber_dimensions (F B : Type) [Field F] [CommRing B] [Algebra F B] [Algebra F[X] B]
    [IsScalarTower F F[X] B] [Module.Finite F[X] B] [Module.IsTorsionFree F[X] B] :
    Module.Finite F (Fiber B (0 : F)) ∧ Module.Finite F (Fiber B (1 : F)) ∧
      finrank F (Fiber B (0 : F)) = finrank F (Fiber B (1 : F)) := by
  let e := (Module.Free.chooseBasis F[X] B).equivFun
  let f := fiberEquiv e (0 : F)
  let g := fiberEquiv e (1 : F)
  exact ⟨Module.Finite.of_injective f.toLinearMap f.injective,
    Module.Finite.of_injective g.toLinearMap g.injective,f.finrank_eq.trans g.finrank_eq.symm⟩

end
end PhaseTwo.Parity
