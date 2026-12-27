import PhaseTwo.OrbitFieldStabilizerModel

/-! # Rank comparison for the actual orbit morphisms over arbitrary fields -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

abbrev coneRank (p : Null G) : ℕ :=
  finrank K ((G.coneAction red.smooth).orbitDifferential (atNull p)).range

abbrev groupRank (q : Invol G) : ℕ :=
  finrank K ((G.involutionAction red.smooth).orbitDifferential
    (involutionEval q.val q.property)).range

theorem cone_rank_plus (p : Null G) :
    coneRank red p + finrank K (G.model.ad p.val).ker = finrank K G.lie := by
  let := G.finite_lie
  rw [← coneDifferential_ker red.smooth p.val p.property]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem group_rank_plus (q : Invol G) :
    groupRank red q + finrank K (diffOp q.val).ker = finrank K G.lie := by
  let := G.finite_lie
  rw [diffOp,← involutionDifferential_ker red.smooth q.val q.property]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem cone_rank_scalar (L : Type) [Field L] [Algebra K L] [CharP L 2] (p : Null G) :
    coneRank (red.extendField L) (extendNull red L p) = coneRank red p := by
  have h := cone_rank_plus (red.extendField L) (extendNull red L p)
  rw [vector_null,ad_dimension,lie_dimension,← cone_rank_plus red p] at h
  exact Nat.add_right_cancel h

theorem group_rank_scalar (L : Type) [Field L] [Algebra K L] [CharP L 2] (q : Invol G) :
    groupRank (red.extendField L) (extendGroup L q) = groupRank red q := by
  have h := group_rank_plus (red.extendField L) (extendGroup L q)
  rw [show (extendGroup L q).val = extendPoint L q.val from rfl,
    Ad_dimension,lie_dimension,← group_rank_plus red q] at h
  exact Nat.add_right_cancel h

variable {p : Null G} {q : Invol G} (hp : Pair red p q)
include hp

theorem paired_rank : coneRank red p = groupRank red q := by
  have h := group_rank_plus red q
  rw [dimension red hp,← cone_rank_plus red p] at h
  exact (Nat.add_right_cancel h).symm

theorem paired_differential (g h : G.Point K) :
    finrank K (OrbitRank.differential ((G.coneAction red.smooth).orbitAt (atNull p)) g.eval).range =
    finrank K (OrbitRank.differential ((G.involutionAction red.smooth).orbitAt
      (involutionEval q.val q.property)) h.eval).range := by
  rw [OrbitRank.differential_group,OrbitRank.differential_group]
  exact paired_rank red hp

end
end PhaseTwo.OrbitFieldStabilizer

