import PhaseTwo.DerivedCoverFlat

/-!
# A finite-dimensional coalgebra has finitely many group-like elements
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
variable {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B]

theorem finite_diagonal (δ : B →ₗ[K] B ⊗[K] B) :
    {a : B | a ≠ 0 ∧ δ a = a ⊗ₜ[K] a}.Finite := by
  let T := {a : B | a ≠ 0 ∧ δ a = a ⊗ₜ[K] a}
  let W := Submodule.span K T
  let r (a : T) : W := ⟨a.val,Submodule.subset_span a.property⟩
  have h : Submodule.span K (Set.range r) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp]
    change Submodule.span K (Set.range (Subtype.val : T → B)) = W
    rw [Subtype.range_coe]
  obtain ⟨a,b,hb⟩ := Jacobson.basis_of_span r h rfl
  refine (Set.finite_range (fun i => (b i).val)).subset ?_
  intro z hz
  let x := r ⟨z,hz⟩
  have hx : x ≠ 0 := fun e => hz.1 (congrArg Subtype.val e)
  obtain ⟨i,hi⟩ : ∃ i, b.coord i x ≠ 0 := by
    by_contra! he
    apply hx
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun j _ => by rw [show b.repr x j = 0 from he j,zero_smul]
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.injective_subtype)
  let u := (b.coord i).comp p
  let L := (slice u).comp (δ.comp W.subtype)
  have hl (y : W) (hy : y.val ∈ T) : L y = b.coord i y • y.val := by
    change slice u (δ y.val) = _
    rw [hy.2,slice_tmul]
    exact congrArg (fun c => b.coord i c • y.val) (LinearMap.congr_fun hp y)
  have hl' (j) : L (b j) = b.coord i (b j) • (b j).val := hl _ (by rw [hb]; exact (a j).property)
  have he : L x = b.coord i x • (b i).val := by
    conv_lhs => rw [← b.sum_repr x,map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul,hl',Module.Basis.coord_apply,Module.Basis.repr_self, Finsupp.single_eq_same,one_smul]
      rfl
    · intro j _ hj
      rw [map_smul,hl',Module.Basis.coord_apply,Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hj.symm,zero_smul,smul_zero]
    exact fun hh => (hh (Finset.mem_univ i)).elim
  rw [hl x hz] at he
  exact ⟨i, (smul_right_injective B hi he).symm⟩

end
end PhaseTwo.DerivedCover

