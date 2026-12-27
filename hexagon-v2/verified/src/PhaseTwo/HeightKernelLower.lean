import PhaseTwo.HeightKernelRelative

/-! # Frobenius reciprocity modulo an arbitrary kernel -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


/-- Terms above μ may be present, provided their matrix coefficients
vanish. This gives the relative version of the usual height lemma. -/
theorem matrix_mem (down : (d.split V).Lowers) {f : M →ₗ[K] K}
    (hk : P ≤ LinearMap.ker ((d.split V).matrix f μ))
    (hx : Relative d V P (d.height μ) x) :
    (d.split V).matrix f μ x ∈ d.nabla μ := by
  refine ⟨⟨V.inverseCoeff (f.comp ((d.split V).proj μ)) x,
    funext fun g => V.inverseCoeff_ground _ g x⟩,?_,
    fun g _ ht => (d.split V).matrix_torus _ _ x g ht⟩
  intro g u hu
  let t := d.split V
  rw [Weights.Split.matrix_apply,Weights.Split.matrix_apply,mul_inv_rev,inv_inv,
    map_mul,mul_apply_eq_comp]
  rw [← t.sum_proj (V.onPoints g⁻¹ x),map_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_or_gt (d.height j) (d.height μ) with h|h
  · have e := down u hu j _ (t.weight_proj j (V.onPoints g⁻¹ x)) μ h
    rw [map_sub,sub_eq_zero] at e
    rw [e]
  have e := LinearMap.mem_ker.mp (hk (hx g⁻¹ j h))
  have l := congrFun e u⁻¹
  have r := congrFun e 1
  rw [Weights.Split.matrix_apply,inv_inv] at l
  rw [Weights.Split.matrix_apply,inv_one,map_one,one_apply_eq_self] at r
  exact l.trans r.symm

theorem matrix_lift (down : (d.split V).Lowers) (s : Section d V P Q μ)
    (hx : Relative d V P (d.height μ) x) :
    ∃ y ∈ Q, ∃ T : Submodule K M, Weights.Stable V.onPoints T ∧
      x - y ∈ T ∧ Q ⊓ T ≤ P := by
  obtain ⟨f,hf⟩ := coefficient s
  let T := LinearMap.ker ((d.split V).matrix f μ)
  have ht : P ≤ T := fun _ h => (coefficient_kernel s hf (s.le h)).mpr h
  obtain ⟨y,hy⟩ := s.onto ⟨_,matrix_mem down ht hx⟩
  refine ⟨y.val,y.property,T,stable_kernel d V μ f,?_,fun z hz =>
    (coefficient_kernel s hf hz.1).mp hz.2⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub,hf y,hy,sub_self]


end
end PhaseTwo.HeightKernel
