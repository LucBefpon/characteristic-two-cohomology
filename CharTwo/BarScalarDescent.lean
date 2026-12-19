import CharTwo.BarScalarCoefficients

/-!
# Base change criteria on bar cohomology

A descended coefficient of a cycle is a cycle. Selecting the same
coefficient of a primitive verifies independence after taking the
quotient by boundaries.
-/

namespace CharTwo.Bar.Change
noncomputable section
set_option autoImplicit false

variable {K V L W : Type} [Field K] [Field L] [Algebra K L] [NonUnitalRing V] [Module K V]
    [NonUnitalRing W] [Module L W] [IsScalarTower K V V] [SMulCommClass K V V]
    [IsScalarTower L W W] [SMulCommClass L W W] (j : Change K L V W)
    [Module.Finite K V]

theorem cohomology_scalar (c : K) :
    j.cohomology (algebraMap K (H K V) c) = algebraMap L (H L W) (algebraMap K L c) := by
  rw [← (cls K V).commutes,← (cls L W).commutes,j.cohomology_cls]
  exact congrArg (cls L W) (Subtype.ext (j.cochain_scalar c))

namespace Semilinear
variable {j} (h : j.Semilinear)

def coeffCycle (u : L →ₗ[K] K) (z : cycles L W) : cycles K V :=
  ⟨h.coeff u z.val,mem_cycles.mpr (by rw [← h.coeff_d,d_cycle,map_zero])⟩

theorem expand_cycle (z : cycles L W) :
    ∃ s : Finset (Scalar.Idx K L), ∑ i ∈ s, Scalar.basis K L i •
      j.cycle (h.coeffCycle ((Scalar.basis K L).coord i) z) = z := by
  obtain ⟨s,hs⟩ := h.expand z.val
  refine ⟨s,?_⟩
  apply Subtype.ext
  change (cycles L W).val (∑ i ∈ s, Scalar.basis K L i •
      j.cycle (h.coeffCycle ((Scalar.basis K L).coord i) z)) = z.val
  rw [map_sum]
  simp only [map_smul]
  exact hs

include h

theorem cohomology_span (x : H L W) :
    x ∈ Submodule.span L (Set.range j.cohomology) := by
  obtain ⟨z,rfl⟩ := cls_surjective L W x
  obtain ⟨s,hs⟩ := h.expand_cycle z
  rw [← hs,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [map_smul,← j.cohomology_cls]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

theorem cohomology_independent (s : Finset (Scalar.Idx K L)) (v : Scalar.Idx K L → H K V)
    (hz : ∑ k ∈ s, Scalar.basis K L k • j.cohomology (v k) = 0) (i : Scalar.Idx K L)
    (hi : i ∈ s) : v i = 0 := by
  choose z he using fun i => cls_surjective K V (v i)
  have he' : cls L W (∑ k ∈ s, Scalar.basis K L k • j.cycle (z k)) = 0 := by
    simp only [map_sum,map_smul,← j.cohomology_cls,he,hz]
  obtain ⟨g,hg⟩ := cls_eq_zero_iff.mp he'
  change d L W g = (cycles L W).val (∑ k ∈ s, Scalar.basis K L k • j.cycle (z k)) at hg
  simp only [map_sum,map_smul] at hg
  rw [← he i,cls_eq_zero_iff]
  refine ⟨h.coeff ((Scalar.basis K L).coord i) g,?_⟩
  rw [← h.coeff_d,hg]
  exact h.coeff_sum s (fun k => (z k).val) hi

end Semilinear
end
end CharTwo.Bar.Change
