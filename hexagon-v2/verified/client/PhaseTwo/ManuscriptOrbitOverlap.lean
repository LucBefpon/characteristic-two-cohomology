import PhaseTwo.ManuscriptOrbitCounting
import PhaseTwo.ManuscriptOrbitProduct

/-!
# The intersection of the two subgroups in the fiber

The reduced Borel stabilizer meets the moving Levi in the fixed torus.
On tangent spaces a nonzero root projection would have to be positive
and also negative. This proves the intersection scheme is reduced.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open Module

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {J : Finset F.P} {X : G.AlgebraAction B} {y : B →ₐ[K] K}

theorem overlap_tangent (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n) :
    subgroupLie (central n ⊓ F.plus) ⊓ subgroupLie (moving_group F n) ≤
      subgroupLie (fixed_torus F n) := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨s,π,hπ,hker,hτ⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
  have hL : moving_group F n = (subtorus F.T hπ).central ⊤ := by
    rw [moving_group,← hτ,Torus.central_top]
  have ht := (moving_data red d hn ((invol_iff _).mp hi)).2.2.1
  rintro v ⟨hv,hm⟩
  have hc : v ∈ subgroupLie (central n) := Hull.lie_le inf_le_left hv
  have hb : v ∈ subgroupLie F.plus := Hull.lie_le inf_le_right hv
  have hf : localAd n v = v := centralizer_ad hc (Set.mem_singleton _)
  apply toral_intersection red d hn hi ho
  refine ⟨?_,hc⟩
  apply d.weightProj_induction
  intro a
  by_cases h₀ : a = 0
  · subst a
    exact rank.central _ (d.weightProj_weight 0 v)
  by_cases hz : d.weightProj a v = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have hp := d.weightProj_subgroup ht hm a
  rw [hL] at hp
  have hw := (hker a).mp (subcentral_weight F.T hπ hp (d.weightProj_weight a v) hz)
  have hpos := (d.positive a).mpr
    ⟨h₀,_,d.weightProj_subgroup F.torus_plus hb a,hz,d.weightProj_weight a v⟩
  have hneg : d.weightProj (-a) v ≠ 0 := by
    have he := normalizer_projection hn d a v
    rw [hf,hw] at he
    exact fun h => hz ((localAdEquiv n).map_eq_zero_iff.mp (he.symm.trans h))
  exact (rank.support.signed.asymmetric hpos ((d.positive (-a)).mpr
    ⟨neg_ne_zero.mpr h₀,_,d.weightProj_subgroup F.torus_plus hb (-a),hneg,
      d.weightProj_weight (-a) v⟩)).elim

theorem overlap_scheme (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) :
    Hull.ideal (fixed_torus F n ⊔ upperOn d J) ⊔ Hull.ideal (moving_group F n) =
      Hull.ideal (fixed_torus F n) := by
  have ht := (moving_data red d hn ((invol_iff _).mp hi)).2.2.1
  have he := (borel_scheme red hn hi ho hj).1
  have hp : (central n ⊓ F.plus) ⊓ moving_group F n = fixed_torus F n := by
    refine le_antisymm ?_ (fun _ h => ⟨⟨h.2,F.torus_plus h.1⟩,ht h.1⟩)
    rintro x ⟨hx,hm⟩
    rw [he] at hx
    obtain ⟨t,ht',u,hu,rfl⟩ := (upperOn_torus d J (S := fixed_torus F n)
      inf_le_left).product.le hx
    have h := (moving_group F n).mul_mem ((moving_group F n).inv_mem (ht ht'.1)) hm
    rw [inv_mul_cancel_left] at h
    change t * u ∈ fixed_torus F n
    rw [upper_disjoint red hn hi hj hu h,mul_one]
    exact ht'
  have hc : G.Closed (↑(central n ⊓ F.plus) : Set (G.Point K)) := by
    rw [inf_comm]
    exact F.positive.1.1.inf_centralizer _
  have hl : G.Closed (↑(moving_group F n) : Set (G.Point K)) :=
    neutral_closed (Hull.centralizer_closed _)
  rw [← he]
  refine (intersection_scheme hc hl ?_ ?_).trans (congrArg Hull.ideal hp)
  · obtain ⟨s,π,hπ,_,hτ⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
    rw [hp,← hτ]
    exact (subtorus F.T hπ).connected_points
  rw [hp]
  exact overlap_tangent red d hn hi ho

/-- The full scheme intersection B ∩ L ∩ C_y. -/
def movingStab (F : G.Flag) (n : G.Point K) (D : G.SubgroupEquations) :
    G.SubgroupEquations :=
  inter (inter D (closed F.plus)) (closed (moving_group F n))

theorem moving_overlap (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (hb : Hull.ideal (X.stabilizer y) ⊔ Hull.ideal F.plus =
      Hull.ideal (fixed_torus F n ⊔ upperOn d J)) :
    (inter (movingStab F n (X.schemeStabilizer y)) (closed (X.stabilizer y))).ideal =
      (closed (fixed_torus F n)).ideal := by
  have h : (X.schemeStabilizer y).ideal ≤ Hull.ideal (X.stabilizer y) := by
    rw [← X.stabilizer_radical]
    exact Ideal.le_radical
  simp only [inter,movingStab,closed]
  rw [sup_comm _ (Hull.ideal (X.stabilizer y)),← sup_assoc,← sup_assoc,
    sup_eq_left.mpr h,hb,overlap_scheme red hn hi ho hj]

end PhaseTwo.ManuscriptOrbit
