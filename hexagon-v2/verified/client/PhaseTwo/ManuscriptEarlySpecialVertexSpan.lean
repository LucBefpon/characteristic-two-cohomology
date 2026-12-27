import PhaseTwo.ManuscriptEarlySpecialSpanTrace
import PhaseTwo.ManuscriptEarlySpecialRankCorner

/-! # The orbit tangents at the vertex in nonzero rank -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

omit [IsAlgClosed K] [NeZero n] [CharP K 2] in
theorem matrix_zero_of_rank {M : MatrixN n K} (h : M.rank = 0) : M = 0 := by
  rw [Matrix.rank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at h
  apply Matrix.mulVec_injective
  funext u
  rw [Matrix.zero_mulVec]
  exact LinearMap.congr_fun h u

def rankOne (K : Type) [Field K] [CharP K 2] (n : ℕ) : Set (group K n).lie :=
  {v | (group K n).rsq v = 0 ∧ (tangent K n v).rank = 1}

omit [IsAlgClosed K] [NeZero n] in
theorem rank_one_span : Submodule.span K (rankOne K n) = ⊤ := by
  apply eq_top_iff.mpr
  intro v _
  let P := (Submodule.span K (rankOne K n)).map (tangent K n)
  have hP (M : MatrixN n K) (h : M*M = 0) (hr : M.rank ≤ 1) : M ∈ P := by
    by_cases e : M.rank = 0
    · rw [matrix_zero_of_rank e]
      exact P.zero_mem
    refine ⟨nullVector h,Submodule.subset_span ⟨nullVector_square _,?_⟩,tangent_nullVector _⟩
    rw [tangent_nullVector]
    omega
  obtain ⟨u,hu,he⟩ := span_trace P hP _ (tangent_trace v)
  exact (tangent_injective K n he) ▸ hu

theorem vertex_span (hy : 0 < rk y) :
    LinearMap.range (lieDifferential (reductive K n) y) = ⊤ ∧
      groupTangent (expPoint (reductive K n) y).val = ⊤ := by
  have e : Submodule.span K (PhaseTwo.Span.closure y) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← rank_one_span]
    apply Submodule.span_mono
    rintro v ⟨hv,hr⟩
    exact (rank_stratum K y ⟨v,hv⟩).mpr (hr.le.trans hy)
  rw [lie_image,e]
  rw [closure_span (reductive K n)] at e
  exact ⟨rfl,eq_top_iff.mpr (e ▸ PhaseTwo.Span.lower (reductive K n) y)⟩

end
end PhaseTwo.Manuscript.Special
