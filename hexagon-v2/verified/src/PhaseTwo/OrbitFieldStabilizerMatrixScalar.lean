import PhaseTwo.OrbitFieldStabilizerMatrix

/-! # Scalar invariance of matrix rank, including Frobenius -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K L : Type} [Field K] [Field L] {ι κ : Type}

theorem basis_span {M : Type} [AddCommGroup M] [Module K M]
    {N : Submodule K M} (b : Basis ι K N) :
    Submodule.span K (Set.range fun i => (b i).val) = N := by
  calc
    _ = (Submodule.span K (Set.range b)).map N.subtype := by
      rw [Submodule.map_span,← Set.range_comp]
      rfl
    _ = N := by rw [b.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem scaled_span [Algebra K L] {M T : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup T] [Module L T] (e : L ⊗[K] M ≃ₗ[L] T)
    (f : ι → M) : ((Submodule.span K (Set.range f)).baseChange L).map e.toLinearMap =
      Submodule.span L (Set.range fun i => e (1 ⊗ₜ[K] f i)) := by
  rw [Submodule.baseChange_span,Submodule.map_span,← Set.range_comp,← Set.range_comp]
  rfl

theorem scaled_pi [Algebra K L] [Fintype κ] :
    ∃ e : L ⊗[K] (κ → K) ≃ₗ[L] (κ → L),
      ∀ (v : κ → K) j, e (1 ⊗ₜ[K] v) j = algebraMap K L (v j) := by
  classical
  let u : (κ → K) →ₗ[K] (κ → L) := LinearMap.pi fun i =>
    (Algebra.ofId K L).toLinearMap.comp (LinearMap.proj i)
  let w := LinearMap.liftBaseChange L u
  have he (v : κ → K) (j : κ) : w (1 ⊗ₜ[K] v) j = algebraMap K L (v j) := by
    rw [show w = LinearMap.liftBaseChange L u from rfl,LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  have hs : Function.Surjective w := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (Pi.basisFun L κ).span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨1 ⊗ₜ[K] Pi.basisFun K κ i,funext fun j => ?_⟩
    rw [he,Pi.basisFun_apply,Pi.basisFun_apply,Pi.single_apply,Pi.single_apply]
    split <;> simp
  have hd : finrank L (L ⊗[K] (κ → K)) = finrank L (κ → L) := by
    rw [Module.finrank_baseChange,Module.finrank_pi,Module.finrank_pi]
  exact ⟨LinearEquiv.ofBijective w ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩,he⟩

theorem matrix_rank_scalar [Fintype κ] [Fintype ι] (M : Matrix κ ι K) (f : K →+* L) :
    (M.map f).rank = M.rank := by
  let := f.toAlgebra
  obtain ⟨e,he⟩ := scaled_pi (K := K) (L := L) (κ := κ)
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  symm
  apply ABDimension.finrank_scalar
  apply ABDimension.restrict_base e
  rw [scaled_span]
  have hh : (fun i => e (1 ⊗ₜ[K] M.col i)) = (M.map f).col :=
    funext fun i => funext fun j => he _ _
  rw [hh]

end
end PhaseTwo.OrbitFieldStabilizer
