import PhaseTwo.ManuscriptEarlyStabilizerRows

/-! # The kernel of the infinitesimal orbit map inside the positive radical -/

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
include red

theorem upper_independent :
    LinearIndependent K (fun i : ↥d.cascade => (r.root i).plus.vector) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := row_positive red r 0 0 c i
  simp only [row,Pi.zero_apply,zero_smul,add_zero,zero_add,hc,map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_right (upper_ne red r i)

theorem tangent_kernel (w : G.lie) (hw : w ∈ unipotentLie F d)
    (hv : mkVminus F (G.model.ad (∑ i, r.E i) w) ∈ L_K F r.E) :
    w ∈ Submodule.span K (Set.range fun i : ↥d.cascade => (r.root i).plus.vector) := by
  classical
  let := G.finite_lie
  obtain ⟨p,hs,he⟩ := r.extend red
  let U := unipotentLie F d
  let f := ((mkVminus F).comp (G.model.ad (∑ i, r.E i))).domRestrict U
  have hr : f.range = adImage F d r.E := LinearMap.range_domRestrict _ _
  have hzero : f ⟨w,hw⟩ = 0 := by
    have hmem : f ⟨w,hw⟩ ∈ adImage F d r.E := hr ▸ LinearMap.mem_range_self f _
    exact (Submodule.disjoint_def.mp (transverse_cascade red F d r).disjoint) _ hmem hv
  have hle : Submodule.span K (Set.range fun i : ↥d.cascade => (r.root i).plus.vector) ≤
      (LinearMap.ker f).map U.subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have hm : (r.root i).plus.vector ∈ U := by
      rw [← he]
      exact (p.member i).plus.vector_in fun x =>
        ((p.member i).plus.contracted _ (hs.support.positive i.val
          (d.recursion.subset i.property)) x).rising
    refine ⟨⟨_,hm⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    change mkVminus F (G.model.ad (∑ i, r.E i) (r.root i).plus.vector) = 0
    have hX : ∑ i, r.E i = p.orbitSum := by simp only [p.orbitSum_eq,he,CascadeParameters.E]
    rw [hX,← he,p.orbitSum_plus hs]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Hull.lie_le (torus_le_plus F) (p.member i).coroot_mem)
  have hd : Module.finrank K (unipotentLie F d) ≤ d.N := by
    rw [unipotentLie_eq_span red F d hs]
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le _).trans (Fintype.card_coe d.roots).le
  have hdU : Module.finrank K U ≤ d.N := hd
  have hd' := f.finrank_range_add_finrank_ker
  rw [hr,(finrank_adImage_and_LK red F d (r.negative red)).1] at hd'
  rw [Submodule.eq_of_le_of_finrank_le hle]
  · exact ⟨⟨w,hw⟩,LinearMap.mem_ker.mpr hzero,rfl⟩
  · refine (Submodule.finrank_map_le _ _).trans ?_
    rw [finrank_span_eq_card (upper_independent red r),Fintype.card_coe]
    omega

end
end PhaseTwo.Manuscript.Stabilizer
