import PhaseTwo.ManuscriptSteinbergDirections

/-! # Conjugates of the torus detect regular functions in arbitrary characteristic -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

namespace Density

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem full (g : Geometry d) : ∃ t, ∀ x : G.lie, x ∈ directions F.T t := by
  obtain ⟨b,⟨t,ht⟩,h⟩ := PhaseTwo.SplitOpen.split_test F.T (insert 0 d.signedRoots)
  refine ⟨t,fun x => ?_⟩
  obtain ⟨S,v,hv,rfl⟩ := ad_expansion F.T x
  refine AddSubmonoid.sum_mem _ fun i hi => ?_
  obtain ⟨hw,hn⟩ := hv i hi
  by_cases h0 : i = 0
  · subst i
    exact zero_weight _ _ g.central hw
  have hm := (d.mem_signedRoots i).mpr (g.support i h0 _ hn hw)
  apply nonzero_weight g hm _ hw
  intro he
  apply h0
  apply h t ht (Finset.mem_insert_of_mem hm) (Finset.mem_insert_self _ _)
  simp only [character_zero,Units.val_one,he]

theorem detects [IsDomain A] (g : Geometry d) : Detects F := by
  intro a ha
  obtain ⟨t,ht⟩ := full g
  let S := {x : G.Point K | ∃ b u, b * F.T.τ u * b⁻¹ * (F.T.τ t)⁻¹ = x}
  have hs (x : G.lie) : Along S x := by
    obtain ⟨v,w,f,hf,hi,⟨k,hk,hu⟩,rfl⟩ := ht x
    refine ⟨_,(hf.mul hk).mul (hi.conj (F.T.τ t)),fun z => ?_⟩
    obtain ⟨u,he⟩ := hu z
    refine ⟨f z,u*t,?_⟩
    rw [map_mul,he]
    simp only [mul_assoc]
  have h0 : G.regularR (F.T.τ t) a = 0 := by
    apply PhaseTwo.Manuscript.Forms.dense hs
    rintro _ ⟨b,u,rfl⟩
    rw [← G.regular_apply,G.regular_right]
    change (b * F.T.τ u * b⁻¹ * (F.T.τ t)⁻¹ * F.T.τ t).eval a = 0
    rw [inv_mul_cancel_right]
    exact ha _ _
  have he := congrArg (G.regularR (F.T.τ t)⁻¹) h0
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at he


end Density

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
