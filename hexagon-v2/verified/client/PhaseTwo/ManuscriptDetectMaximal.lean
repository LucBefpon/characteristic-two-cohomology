import CharTwo.VertexTorusMaximal
import PhaseTwo.ManuscriptEarlyFormsCharts
import PhaseTwo.ManuscriptBoundRootProjection

/-!
# A maximal torus for the geometric group in Corollary 10.3

The proof follows `CharTwo.VertexTorusMaximal`. The torus lifting test
identifies comparable tori of equal rank in every positive characteristic.
-/

noncomputable section
namespace PhaseTwo.ManuscriptDetect

open CharTwo CharTwo.AffineGroup
open PhaseTwo.Manuscript.Forms

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 40000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r s : ℕ}

theorem range_eq_of_rank [IsAlgClosed K] [Algebra.FiniteType K A]
    {T : G.Torus r} {S : G.Torus s} (h : T.τ.range ≤ S.τ.range) (h' : s ≤ r) :
    S.τ.range = T.τ.range := by
  let := finiteLie G
  have hl : subgroupLie T.τ.range ≤ subgroupLie S.τ.range :=
    fun _ hx a ha => hx a fun _ ht => ha _ (h ht)
  have he := Submodule.eq_of_le_of_finrank_le hl (by rw [T.lie_rank,S.lie_rank]; exact h')
  exact le_antisymm (ManuscriptBound.toral_dense S.connected_points h he.ge) h

theorem exists_maximal (G : AffineGroup K A) [IsAlgClosed K] [Algebra.FiniteType K A] :
    ∃ r, ∃ T : G.Torus r, T.Maximal := by
  classical
  let := finiteLie G
  let R := (Finset.range (Module.finrank K G.lie + 1)).filter
    (fun r => Nonempty (G.Torus r))
  have hR (s : ℕ) (S : G.Torus s) : s ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),⟨S⟩⟩
    rw [← S.lie_rank]
    exact Submodule.finrank_le _
  have hn : R.Nonempty := ⟨0,hR 0 (Torus.trivial G)⟩
  obtain ⟨T⟩ := (Finset.mem_filter.mp (R.max'_mem hn)).2
  refine ⟨_,T,fun S h => ?_⟩
  exact range_eq_of_rank h (Finset.le_max' _ _ (hR _ S))

end PhaseTwo.ManuscriptDetect
