import PhaseTwo.ManuscriptVolumeRootBorel

/-!
# The tangent space over the open Borel orbit
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Highest CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart Module
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem full_sum (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (y : Null G) (hc : IsConj (expPoint red y).val n) (hx : OpenAt F (expPoint red y).val)
    (hb : ((G.coneAction red.smooth).schemeStabilizer (coneEval y.val y.property)).ideal.radical ⊔
        Hull.ideal F.plus = Hull.ideal (fixed_torus F n ⊔ upperOn d J)) :
    subgroupLie ((G.coneAction red.smooth).stabilizer (coneEval y.val y.property)) ⊔
      subgroupLie F.plus = ⊤ := by
  let := G.finite_lie
  let := Multiplicity.lie_finite red y
  let := Multiplicity.group_finite red y
  obtain ⟨D,hl,_⟩ := point_cover red d hn hi ho y hc hx
  have he := hl.tangent_excess
  rw [tangent_stabilizer] at he
  have hw := (open_label red d hi hn (open_cell_self ho)).1
  have h₁ := f_w_add_a_w w hw.involutive
  have h₂ := (dimension_of_pair red d hn hi y hc).2.2.1
  have h₃ := ((G.coneAction red.smooth).orbitDifferential
    (coneEval y.val y.property)).finrank_range_add_finrank_ker
  have h₄ := fixed_rank hn hi
  have h₅ := borel_lower F d
  have h₆ := count (root_structure K G red F d).1.support.signed hj
  have h₇ := bound red hn hi ho hj
  let H := (G.coneAction red.smooth).stabilizer (coneEval y.val y.property)
  rw [AlgebraAction.stabilizer_radical] at hb
  have hh : (inter (closed H) (closed F.plus)).ideal =
      (inter (closed (central n)) (closed F.plus)).ideal :=
    hb.trans (borel_scheme red hn hi ho hj).2.symm
  have eq := tangent_eq hh
  rw [tangent_inter,tangent_inter,tangent_closed,tangent_closed,tangent_closed] at eq
  rw [← eq] at h₇
  have h₈ := Submodule.finrank_sup_add_finrank_inf_eq (subgroupLie H) (subgroupLie F.plus)
  change finrank K _ = finrank K (subgroupLie H) + f_w w at he
  change subgroupLie H ⊔ subgroupLie F.plus = ⊤
  apply Submodule.eq_top_of_finrank_eq
  have := Submodule.finrank_le (subgroupLie H ⊔ subgroupLie F.plus)
  omega

end
end PhaseTwo.ManuscriptVolume
