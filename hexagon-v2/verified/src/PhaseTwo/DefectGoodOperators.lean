import PhaseTwo.DefectGoodProjection

/-!
# Fixed vectors and the zero-weight projection

A vector need not be fixed under the diagonal operators. For right invariance
of its zero-weight part it suffices to control all the conjugates on the span
of its simultaneous weight components. In particular a homogeneous operator
acting on the original vector like a diagonal operator in the kernel of the
shifting character has the required properties.
-/

namespace PhaseTwo.DefectGood.Diagonal

noncomputable section
set_option autoImplicit false

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    {P : I → Module.End K V} (d : Diagonal P) (x : V)

def fiber (d : Diagonal P) (x : V) : Submodule K V :=
  Submodule.span K (Set.range fun a => d.proj a x)

theorem proj_mem_fiber (a : I → K) : d.proj a x ∈ d.fiber x :=
  Submodule.subset_span ⟨a,rfl⟩

theorem mem_fiber : x ∈ d.fiber x := by
  suffices (∑ a ∈ d.support x, d.proj a x) ∈ d.fiber x by rwa [d.sum_proj x] at this
  exact Submodule.sum_mem _ fun a _ => d.proj_mem_fiber x a

def stableAt (d : Diagonal P) (x : V) : Submodule K (Module.End K V) where
  carrier := { M | M (d.proj 0 x) = 0 ∧
    ∀ a, M (d.proj a x) ∈ d.fiber x ∧ d.proj 0 (M (d.proj a x)) = 0 }
  zero_mem' := ⟨rfl,fun _ => ⟨(d.fiber x).zero_mem,map_zero _⟩⟩
  add_mem' := by
    intro M N hM hN
    refine ⟨?_,fun a => ⟨(d.fiber x).add_mem (hM.2 a).1 (hN.2 a).1,?_⟩⟩
    · rw [LinearMap.add_apply,hM.1,hN.1,add_zero]
    · rw [LinearMap.add_apply,map_add,(hM.2 a).2,(hN.2 a).2,add_zero]
  smul_mem' := by
    intro c M hM
    refine ⟨?_,fun a => ⟨(d.fiber x).smul_mem c (hM.2 a).1,?_⟩⟩
    · rw [LinearMap.smul_apply,hM.1,smul_zero]
    · rw [LinearMap.smul_apply,map_smul,(hM.2 a).2,smul_zero]

theorem stable_operator (i : I) : P i ∈ d.stableAt x := by
  refine ⟨by rw [d.weight_proj _ _ i,Pi.zero_apply,zero_smul],fun a => ?_⟩
  rw [d.weight_proj a x i]
  refine ⟨(d.fiber x).smul_mem _ (d.proj_mem_fiber x a),?_⟩
  by_cases ha : a = 0
  · rw [ha,Pi.zero_apply,zero_smul,map_zero]
  rw [map_smul,d.proj_other (d.weight_proj _ _) (Ne.symm ha),smul_zero]

theorem stable_shift (M : Module.End K V) (b : I → K)
    (h : ∀ a y, Eigen P a y → Eigen P (a+b) (M y))
    (i : I) (hi : b i = 0) (hx : M x = P i x) : M ∈ d.stableAt x := by
  refine ⟨?_,fun a => ?_⟩
  · rw [d.shift M b h,hx,zero_add,d.apply_operator,hi,zero_smul]
  rw [d.shift M b h,hx,d.apply_operator]
  refine ⟨(d.fiber x).smul_mem _ (d.proj_mem_fiber x _),?_⟩
  by_cases ha : a+b = 0
  · rw [ha,Pi.zero_apply,zero_smul,map_zero]
  rw [map_smul,d.proj_other (d.weight_proj _ _) (Ne.symm ha),smul_zero]

theorem stable_shift_zero (M : Module.End K V) (b : I → K)
    (h : ∀ a y, Eigen P a y → Eigen P (a+b) (M y))
    (hx : M x = 0) : M ∈ d.stableAt x := by
  refine ⟨by rw [d.shift M b h,hx,map_zero],fun a => ?_⟩
  rw [d.shift M b h,hx,map_zero]
  exact ⟨(d.fiber x).zero_mem,map_zero _⟩

theorem stable_fiber {M : Module.End K V} (hM : M ∈ d.stableAt x)
    {y : V} (hy : y ∈ d.fiber x) : M y ∈ d.fiber x ∧ d.proj 0 (M y) = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    exact hM.2 a
  | zero => rw [map_zero,map_zero]; exact ⟨(d.fiber x).zero_mem,rfl⟩
  | add y z _ _ iy iz =>
    rw [map_add,map_add,iy.2,iz.2,add_zero]
    exact ⟨(d.fiber x).add_mem iy.1 iz.1,rfl⟩
  | smul c y _ iy =>
    rw [map_smul,map_smul,iy.2,smul_zero]
    exact ⟨(d.fiber x).smul_mem c iy.1,rfl⟩

theorem fixed_proj_zero (L : Module.End K V) (hL : L x = x)
    (hl : ∀ i, ∃ M ∈ d.stableAt x, ∀ y, L (P i y) = M (L y))
    (hr : ∀ i, ∃ N ∈ d.stableAt x, ∀ y, P i (L y) = L (N y)) :
    L (d.proj 0 x) = d.proj 0 x := by
  classical
  have hmem (a : I → K) : L (d.proj a x) ∈ d.fiber x := by
    have hx : x ∈ (d.fiber x).comap L := by
      rw [Submodule.mem_comap,hL]; exact d.mem_fiber x
    apply d.proj_mem a _ hx
    intro i y hy
    obtain ⟨M,hM,hm⟩ := hl i
    rw [Submodule.mem_comap,hm]
    exact (d.stable_fiber x hM hy).1
  have hz : Eigen P 0 (L (d.proj 0 x)) := by
    intro i
    obtain ⟨N,hN,hn⟩ := hr i
    rw [hn,hN.1,map_zero,Pi.zero_apply,zero_smul]
  conv_rhs => rw [← hL,← d.sum_proj x,map_sum,map_sum]
  rw [Finset.sum_eq_single (0 : I → K)]
  · exact (d.proj_same hz).symm
  · intro a _ ha
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    obtain ⟨M,hM,hm⟩ := hl i
    have he := (d.stable_fiber x hM (hmem a)).2
    rw [← hm,d.weight_proj _ _ _,map_smul,map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left hi
  · intro ha
    rw [show d.proj 0 x = 0 from d.zero_outside ha,map_zero,map_zero]

end
end PhaseTwo.DefectGood.Diagonal
