import PhaseTwo.DLineModel
import PhaseTwo.DLineVelocity
import PhaseTwo.DLineTangent

/-! # Theorem D (3) detects centrality in either unreduced stabilizer -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]


open CharTwo.AstraSprint.TheoremD CharTwo.Extension.OrbitGeometry
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open CharTwo.OrbitOpen

variable (red : G.Reductive) (x : Null G)

abbrev lieCenter := (G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property)

abbrev groupCenter :=
  (G.involutionAction red.smooth).schemeStabilizer (atE red x)

omit [IsAlgClosed K] in
theorem lie_field : (lieCenter red x).points K = J red x :=
  schemeStabilizer_field _ _

theorem group_field : (groupCenter red x).points K = J red x :=
  (schemeStabilizer_field _ _).trans (stabilizer_pair red x)

theorem point_test : FixesKernelAt red x ↔ CentralAt red x := by
  refine ⟨central_at red x,fun h => ?_⟩
  have hi : ∀ (S : Type) [CommRing S] [Algebra K S],
      (lieCenter red x).points S ≤ (groupCenter red x).points S := by
    intro S _ _ g hg
    exact (involution_stabilizer_test _ _ red.smooth g).mpr
      (h S g ((cone_stabilizer_test red.smooth _ _ g).mp hg))
  have hk := tangent_order hi
  rw [atE,coneDifferential_ker,involutionDifferential_ker] at hk
  exact fun v hv => (Rep.mem_diff_kernel _ _).mp (hk hv)

theorem full_stabilizers (h : FixesKernelAt red x) (S : Type) [CommRing S] [Algebra K S] :
    (groupCenter red x).points S = (lieCenter red x).points S := by
  have hs : EqualSchemeStabilizers red x := ((open_orbit_tests red x).out 3 8).mp h
  apply Subgroup.ext
  intro g
  rw [lieCenter,groupCenter,atE,cone_stabilizer_test,involution_stabilizer_test,
    ← group_stabilizer red x g,← lie_stabilizer red x g,hs]

theorem centralizes_lie : Centralizes (curve red x) (lieCenter red x) ↔ CentralLine red x := by
  unfold Centralizes CentralLine lieCenter
  simp only [cone_stabilizer_test]

theorem centralizes_group (h : Centralizes (curve red x) (groupCenter red x)) :
    FixesKernelAt red x := by
  have hi : ∀ (S : Type) [CommRing S] [Algebra K S],
      (groupCenter red x).points S ≤ (lieCenter red x).points S := by
    intro S _ _ g hg
    have he := h.tangent g hg (lineArc K).tangent
    rw [velocity] at he
    exact (cone_stabilizer_test red.smooth _ _ g).mpr he
  have hk := tangent_order hi
  rw [atE,coneDifferential_ker,involutionDifferential_ker] at hk
  apply (Rep.fixes_kernel_iff_reverse red x).mpr
  exact fun v hv => hk ((Rep.mem_diff_kernel _ _).mpr hv)

theorem full_tests : List.TFAE [
    FixesKernelAt red x, ∀ t, FixesAt red x t,
    CentralAt red x, CentralLine red x,
    Centralizes (curve red x) (lieCenter red x),
    Centralizes (curve red x) (groupCenter red x),
    EqualSchemeStabilizers red x] := by
  tfae_have 1 ↔ 7 := (open_orbit_tests red x).out 3 8
  tfae_have 1 ↔ 3 := point_test red x
  tfae_have 2 ↔ 1 := all_scalars red x
  tfae_have 1 → 4 := central_line red x
  tfae_have 4 → 3 := at_of_line red x
  tfae_have 5 ↔ 4 := centralizes_lie red x
  tfae_have 1 → 6 := by
    intro h S _ _ g hg
    rw [full_stabilizers red x h] at hg
    exact (centralizes_lie red x).mpr (central_line red x h) S g hg
  tfae_have 6 → 1 := centralizes_group red x
  tfae_finish

theorem embedding_tests (hx : x.val ≠ 0) : List.TFAE [
    FixesKernelAt red x, EmbedsCentrally (curve red x) (lieCenter red x),
    EmbedsCentrally (curve red x) (groupCenter red x)] := by
  have hl := center_criterion (curve red x) (lieCenter red x) (closed red x hx)
    (additiveLine_separating K) (by rw [lie_field]; exact in_stabilizer red x)
  have hg := center_criterion (curve red x) (groupCenter red x) (closed red x hx)
    (additiveLine_separating K) (by rw [group_field]; exact in_stabilizer red x)
  tfae_have 2 ↔ 1 := hl.trans ((full_tests red x).out 5 1)
  tfae_have 3 ↔ 1 := hg.trans ((full_tests red x).out 6 1)
  tfae_finish


end
end PhaseTwo.DLine
