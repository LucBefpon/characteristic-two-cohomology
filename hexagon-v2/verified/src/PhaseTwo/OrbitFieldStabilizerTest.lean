import PhaseTwo.OrbitFieldStabilizerSquared

/-! # Comparison with the unsquared kernel conditions over arbitrary extensions -/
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
variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable {p : Null G} {q : Invol G} {x : Null (G.extendField L)} {y : Invol (G.extendField L)}

theorem cone_test (hp : Pair (red.extendField L) (extendNull red L p) y) :
    ConeTest red p ↔ Fixes (extendNull red L p) y := by
  rw [fixes_iff_le,vector_null,← ad_kernel,Submodule.map_le_iff_le_comap,
    Submodule.baseChange_le_iff_le_comap]
  constructor
  · intro h v hv
    exact (Rep.mem_diff_kernel y.val _).mpr ((forward_test red hp v).mp (h v hv))
  intro h v hv
  exact (forward_test red hp v).mpr ((Rep.mem_diff_kernel y.val _).mp (h hv))

theorem group_test (hp : Pair (red.extendField L) x (extendGroup L q)) :
    GroupTest red q ↔ Fixes x (extendGroup L q) := by
  rw [fixes_reverse _ hp]
  change GroupTest red q ↔ (diffOp (extendPoint L q.val)).ker ≤ _
  rw [← Ad_kernel,Submodule.map_le_iff_le_comap,Submodule.baseChange_le_iff_le_comap]
  constructor
  · intro h v hv
    exact (backward_test red hp v).mp (h v ((Rep.mem_diff_kernel _ _).mp hv))
  intro h v hv
  exact (backward_test red hp v).mpr (h ((Rep.mem_diff_kernel _ _).mpr hv))

theorem paired_cone (hp : Pair red p q) : ConeTest red p ↔ Fixes p q :=
  (cone_test red ((pair_extend K red p q).mpr hp)).trans (fixes_extend K red p q)

theorem paired_group (hp : Pair red p q) : GroupTest red q ↔ Fixes p q :=
  (group_test red ((pair_extend K red p q).mpr hp)).trans (fixes_extend K red p q)

theorem paired_tests (hp : Pair red p q) : List.TFAE [
    ConeTest red p, GroupTest red q, Fixes p q, FixesOnTests p q,
    (G.model.ad p.val).ker = (diffOp q.val).ker,
    (LieStab red p).ideal = (GroupStab red q).ideal, EqualStabilizers red p q] := by
  tfae_have 1 ↔ 3 := paired_cone red hp
  tfae_have 2 ↔ 3 := paired_group red hp
  tfae_have 3 ↔ 4 := fixes_tests p q
  tfae_have 3 ↔ 5 := fixes_eq red hp
  tfae_have 3 ↔ 6 := (tests red hp).out 1 7
  tfae_have 3 ↔ 7 := (tests red hp).out 1 6
  tfae_finish

end
end PhaseTwo.OrbitFieldStabilizer
