import PhaseTwo.ManuscriptEarlyStabilizerDifferential

/-! # Separating the positive, negative and toral coefficients on the cascade -/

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

def row (u h v : ↥d.cascade → K) : G.lie :=
  ∑ i, (u i • r.E i + h i • (r.root i).corootTangent +
    v i • (r.root i).plus.vector)

omit [Algebra.FiniteType K A] in
theorem row_quotient (u h v : ↥d.cascade → K) :
    mkVminus F (row r u h v) ∈ L_K F r.E := by
  rw [row,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h1 : mkVminus F (r.root i).corootTangent = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (Hull.lie_le (torus_le_plus F) (r.root i).coroot_mem)
  have h2 : mkVminus F (r.root i).plus.vector = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      ((r.root i).plus.vector_in fun x => ((r.root i).positive x).1)
  rw [map_add,map_add,map_smul,map_smul,map_smul,h1,h2,smul_zero,smul_zero,add_zero,add_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

include red

theorem signs (r : d.CascadeParameters) (i j : ↥d.cascade) : i.val ≠ -j.val := by
  obtain ⟨_,hs,_⟩ := r.extend red
  intro he
  have hi := d.recursion.subset i.property
  rw [he] at hi
  exact hs.support.signed.asymmetric (d.recursion.subset j.property) hi

theorem upper_ne (i : ↥d.cascade) : (r.root i).plus.vector ≠ 0 := by
  obtain ⟨_,hs,he⟩ := r.extend red
  rw [← he]
  exact hs.plus_nonzero (d.recursion.subset i.property)

theorem row_positive (u h v : ↥d.cascade → K) (i : ↥d.cascade) :
    d.weightProj i.val (row r u h v) = v i • (r.root i).plus.vector := by
  have hi := ((d.positive i.val).mp (d.recursion.subset i.property)).1
  have he (j : ↥d.cascade) :
      d.weightProj i.val (u j • r.E j + h j • (r.root j).corootTangent +
        v j • (r.root j).plus.vector) =
      v j • d.weightProj i.val (r.root j).plus.vector := by
    rw [map_add,map_add,map_smul,map_smul,map_smul,
      d.weightProj_other (signs red r i j) (r.negative red j).2,
      d.weightProj_other hi (F.T.tangent_weight_zero (r.root j).coroot_mem),
      smul_zero,smul_zero,add_zero,zero_add]
  simp only [row,map_sum,he]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    d.weightProj_same (r.root i).plus.vector_weight]
  intro j _ hji
  rw [d.weightProj_other (fun h => hji (Subtype.ext h.symm)) (r.root j).plus.vector_weight,
    smul_zero]

theorem row_negative (u h v : ↥d.cascade → K) (i : ↥d.cascade) :
    d.weightProj (-i.val) (row r u h v) = u i • r.E i := by
  have hi := neg_ne_zero.mpr ((d.positive i.val).mp (d.recursion.subset i.property)).1
  have he (j : ↥d.cascade) :
      d.weightProj (-i.val) (u j • r.E j + h j • (r.root j).corootTangent +
        v j • (r.root j).plus.vector) =
      u j • d.weightProj (-i.val) (r.E j) := by
    rw [map_add,map_add,map_smul,map_smul,map_smul,
      d.weightProj_other (signs red r j i).symm (r.root j).plus.vector_weight,
      d.weightProj_other hi (F.T.tangent_weight_zero (r.root j).coroot_mem),
      smul_zero,smul_zero,add_zero,add_zero]
  simp only [row,map_sum,he]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    d.weightProj_same (r.negative red i).2]
  intro j _ hji
  rw [d.weightProj_other (fun h => hji (Subtype.ext (neg_injective h.symm)))
    (r.negative red j).2,smul_zero]

end
end PhaseTwo.Manuscript.Stabilizer
