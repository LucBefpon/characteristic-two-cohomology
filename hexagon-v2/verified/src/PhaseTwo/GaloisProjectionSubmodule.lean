import PhaseTwo.GaloisProjectionBase

/-! # Images, kernels and submodule preservation under extension -/

namespace PhaseTwo.GaloisProjection
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K E M N : Type} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]


theorem expansion (x : E ⊗[K] M) :
    ∃ s : Finset (Module.Basis.ofVectorSpaceIndex K E),
      ∑ j ∈ s, (Module.Basis.ofVectorSpace K E) j ⊗ₜ[K]
        CharTwo.slice ((Module.Basis.ofVectorSpace K E).coord j) x = x := by
  classical
  let b := Module.Basis.ofVectorSpace K E
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
  have hv (i) : e x i = CharTwo.slice (b.coord i) x :=
    TensorProduct.equivFinsuppOfBasisLeft_apply b _ _
  refine ⟨(e x).support, ?_⟩
  have he : e.symm (e x) = (e x).sum fun i a => b i ⊗ₜ[K] a :=
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply b _
  rw [LinearEquiv.symm_apply_apply] at he
  exact (Finset.sum_congr rfl fun i _ => congrArg (fun a => b i ⊗ₜ[K] a) (hv i).symm).trans he.symm

theorem submodule_iff (P : Submodule K M) (x : E ⊗[K] M) :
    x ∈ P.baseChange E ↔ ∀ u : E →ₗ[K] K, CharTwo.slice u x ∈ P := by
  constructor
  · rintro ⟨t,rfl⟩ u
    induction t using TensorProduct.inductionOn with
    | tmul c y => rw [LinearMap.baseChange_tmul,slice_tmul]; exact P.smul_mem _ y.property
    | add x y hx hy => rw [map_add,map_add]; exact P.add_mem hx hy
  intro h
  obtain ⟨s,hs⟩ := expansion x
  rw [← hs]
  exact Submodule.sum_mem _ fun j _ => Submodule.tmul_mem_baseChange_of_mem _ (h _)

theorem one_mem (E : Type) [Field E] [Algebra K E] (P : Submodule K M) (x : M) :
    (1:E) ⊗ₜ[K] x ∈ P.baseChange E ↔ x ∈ P := by
  refine ⟨fun hx => ?_,fun hx => Submodule.tmul_mem_baseChange_of_mem _ hx⟩
  simpa only [slice_tmul,coefficient_one,one_smul] using
    (submodule_iff P _).mp hx (coefficient K E)

theorem range_base (E : Type) [Field E] [Algebra K E] (p : M →ₗ[K] N) :
    (LinearMap.range p).baseChange E = LinearMap.range (p.baseChange E) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨s,hs⟩ := expansion x
    rw [← hs]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨y,hy⟩ := (submodule_iff _ _).mp hx ((Module.Basis.ofVectorSpace K E).coord i)
    exact ⟨(Module.Basis.ofVectorSpace K E) i ⊗ₜ[K] y,by rw [LinearMap.baseChange_tmul,hy]⟩
  rintro _ ⟨x,rfl⟩
  apply (submodule_iff _ _).mpr
  intro u
  exact ⟨_,CharTwo.slice_natural u p x⟩

theorem ker_base (E : Type) [Field E] [Algebra K E] (p : M →ₗ[K] N) :
    (LinearMap.ker p).baseChange E = LinearMap.ker (p.baseChange E) := by
  ext x
  rw [submodule_iff,LinearMap.mem_ker]
  constructor
  · intro h
    apply CharTwo.slice_ext
    intro u
    rw [map_zero]
    exact (CharTwo.slice_natural u p x).symm.trans (LinearMap.mem_ker.mp (h u))
  intro h u
  exact LinearMap.mem_ker.mpr ((CharTwo.slice_natural u p x).trans
    ((congrArg (CharTwo.slice u) h).trans (map_zero _)))
end
end PhaseTwo.GaloisProjection
