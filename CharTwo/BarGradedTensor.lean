import CharTwo.BarGradedCore
import CharTwo.ScalarTensor

/-!
# Scalar extension of an individual summand

A tensor equivalence carrying pure homogeneous generators to the same index
induces equivalences at each index. The proof only uses finite support.
-/

noncomputable section

open scoped TensorProduct DirectSum

namespace CharTwo.SumExtension

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] [DecidableEq ι]
    {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module L (W i)]
    (e : (L ⊗[K] (⨁ i, V i)) ≃ₗ[L] ⨁ i, W i)

theorem scalar_tmul {M : Type} [AddCommGroup M] [Module K M] (c : L) (x : M) :
    c • ((1 : L) ⊗ₜ[K] x) = c ⊗ₜ[K] x := by
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def Preserves : Prop := ∀ i x, ∃ y,
  e ((1:L) ⊗ₜ[K] DirectSum.lof K ι V i x) = DirectSum.lof L ι W i y

theorem project_insert (i : ι) (x : V i) :
    DirectSum.component K ι V i (DirectSum.lof K ι V i x) = x := by
  rw [DirectSum.component.of]
  simp

theorem tensor_project_insert (i : ι) (x : L ⊗[K] V i) :
    (DirectSum.component K ι V i).baseChange L ((DirectSum.lof K ι V i).baseChange L x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,project_insert]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

def piece (i : ι) : L ⊗[K] V i →ₗ[L] W i :=
  (DirectSum.component L ι W i).comp
    (e.toLinearMap.comp ((DirectSum.lof K ι V i).baseChange L))

theorem piece_apply (i : ι) (x : L ⊗[K] V i) :
    piece e i x = DirectSum.component L ι W i (e ((DirectSum.lof K ι V i).baseChange L x)) := rfl

variable (h : Preserves e)
include h

theorem insert_piece (i : ι) (x : L ⊗[K] V i) :
    DirectSum.lof L ι W i (piece e i x) = e ((DirectSum.lof K ι V i).baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c v =>
    obtain ⟨w,hw⟩ := h i v
    rw [← scalar_tmul,map_smul,map_smul,map_smul,map_smul,piece_apply,
      LinearMap.baseChange_tmul,hw,project_insert]

theorem project_piece (i : ι) (z : L ⊗[K] (⨁ i, V i)) :
    piece e i ((DirectSum.component K ι V i).baseChange L z) =
      DirectSum.component L ι W i (e z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x =>
    rw [← scalar_tmul,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (c • ·)
    induction x using DirectSum.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add,map_add,map_add,hx,hy,map_add,map_add]
    | of j v =>
      rw [← DirectSum.lof_eq_of K,LinearMap.baseChange_tmul]
      by_cases hi : i = j
      · subst j
        rw [project_insert,piece_apply,LinearMap.baseChange_tmul]
      · obtain ⟨w,hw⟩ := h j v
        rw [hw,DirectSum.component.of,DirectSum.component.of,
          dite_eq_right (Ne.symm hi),dite_eq_right (Ne.symm hi),TensorProduct.tmul_zero,map_zero]

theorem piece_bijective (i : ι) : Function.Bijective (piece e i) := by
  constructor
  · intro x y he
    have hm := congrArg (DirectSum.lof L ι W i) he
    rw [insert_piece e h,insert_piece e h,e.injective.eq_iff] at hm
    exact (Function.LeftInverse.injective (tensor_project_insert (K := K) (L := L)
      (V := V) i)) hm
  · intro y
    obtain ⟨x,hx⟩ := e.surjective (DirectSum.lof L ι W i y)
    refine ⟨(DirectSum.component K ι V i).baseChange L x,?_⟩
    rw [project_piece e h,hx,project_insert]

def equiv (h : Preserves e) (i : ι) : L ⊗[K] V i ≃ₗ[L] W i :=
  LinearEquiv.ofBijective (piece e i) (piece_bijective e h i)

theorem map_range (i : ι) :
    ((LinearMap.range (DirectSum.lof K ι V i)).baseChange L).map e.toLinearMap =
      LinearMap.range (DirectSum.lof L ι W i) := by
  rw [Submodule.baseChange_eq_span]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,Submodule.span_le]
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨y,hy⟩ := h i x
    exact ⟨y,hy.symm⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (piece_bijective e h i).surjective y
    rw [insert_piece e h]
    refine ⟨_,?_,rfl⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul c x =>
      rw [← scalar_tmul,map_smul,LinearMap.baseChange_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,⟨x,rfl⟩,rfl⟩)

end CharTwo.SumExtension
