import PhaseTwo.OrbitFieldStabilizerMatrixScalar

/-! # The rank of the squared test matrix via ordinary rank and nullity -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K L M : Type} [Field K] [Field L] [Algebra K L] [CharP L 2]
    [AddCommGroup M] [Module L M] [Module.Finite L M] {ι κ : Type} [Fintype ι] [Fintype κ]

omit [CharP L 2] in
theorem image_rank (f : Module.End L M) (N : Submodule L M) :
    finrank L (N.map f) + finrank L (N ⊓ f.ker : Submodule L M) = finrank L N := by
  let t := f.domRestrict N
  have hk : t.ker.map N.subtype = N ⊓ f.ker := by
    rw [show t = _ from rfl,LinearMap.ker_domRestrict,Submodule.map_comap_subtype]
  have hr : t.range = N.map f := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨y,y.property,h⟩,fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩
  have h := t.finrank_range_add_finrank_ker
  rwa [hr,← N.finrank_map_subtype_eq t.ker,hk] at h

theorem matrix_image (e : M →ₗ[L] (κ → L)) (he : Function.Injective e) (f : Module.End L M)
    (a : ι → M) (N : Submodule L M) (hn : Submodule.span L (Set.range a) = N)
    (Z : Matrix κ ι K) (hz : ∀ i j, algebraMap K L (Z i j) = (e (f (a j)) i)^2) :
    Z.rank + finrank L (N ⊓ f.ker : Submodule L M) = finrank L N := by
  let W : Matrix κ ι L := fun i j => e (f (a j)) i
  have h : Z.map (algebraMap K L) = W.map (frobenius L 2) := Matrix.ext hz
  have hw : Submodule.span L (Set.range W.col) = (N.map f).map e := by
    rw [← hn,Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp]
    rfl
  rw [← matrix_rank_scalar Z (algebraMap K L),h,matrix_rank_scalar,
    Matrix.rank_eq_finrank_span_cols,hw,← (Submodule.equivMapOfInjective e he (N.map f)).finrank_eq]
  exact image_rank f N

end
end PhaseTwo.OrbitFieldStabilizer
