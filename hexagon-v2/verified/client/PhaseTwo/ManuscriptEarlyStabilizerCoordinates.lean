import PhaseTwo.ManuscriptEarlyStabilizerKernel

/-! # Linear coordinates on the positive cascade tangent space -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.Highest
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (r : d.CascadeParameters)

def probe (i : ↥d.cascade) : A :=
  (G.jetCovector_surjective
    ((Module.Projective.exists_dual_eq_one K (upper_ne red r i)).choose.comp
      (d.weightProj i.val))).choose

theorem probe_eval (i j : ↥d.cascade) :
    (r.root j).plus.vector.val.lin (probe red r i) = if j = i then 1 else 0 := by
  rw [← G.jetCovector_apply,probe,Classical.choose_spec (G.jetCovector_surjective _),
    LinearMap.comp_apply]
  split
  · next he =>
    subst j
    rw [d.weightProj_same (r.root i).plus.vector_weight]
    exact (Module.Projective.exists_dual_eq_one K (upper_ne red r i)).choose_spec
  · next he =>
    rw [d.weightProj_other (fun h => he (Subtype.ext h.symm)) (r.root j).plus.vector_weight,
      map_zero]

theorem reconstruct (w : G.lie) (hw : w ∈ unipotentLie F d)
    (hv : mkVminus F (G.model.ad (∑ i, r.E i) w) ∈ L_K F r.E) (a : A) :
    w.val.lin a = ∑ i, w.val.lin (probe red r i) * (r.root i).plus.vector.val.lin a := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (tangent_kernel red r w hw hv)
  have h i : w.val.lin (probe red r i) = c i := by
    rw [← G.jetCovector_apply,← hc,map_sum]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_smul,G.jetCovector_apply,
      probe_eval,ite_eq_left rfl,smul_eq_mul,mul_one]
    intro j _ hj
    rw [map_smul,G.jetCovector_apply,probe_eval,ite_eq_right hj,smul_zero]
  simp only [h]
  rw [← G.jetCovector_apply a,← hc,map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _)

end
end PhaseTwo.Manuscript.Stabilizer
