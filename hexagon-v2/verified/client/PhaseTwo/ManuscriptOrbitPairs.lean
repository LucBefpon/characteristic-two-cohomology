import PhaseTwo.ManuscriptOrbitJetLevi

/-!
# Dimensions and differential ranks for every involutive lift

The open representative of the same orbit supplies the dimension of its
reduced stabilizer. Transporting that dimension to the original lift and
adding the calculated obstruction rank gives both orbit dimensions.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines

omit [IsAlgClosed K] in
theorem central_le_of_conj {m : G.Point K} (h : IsConj m n) :
    finrank K (subgroupLie (central m)) ≤ finrank K (subgroupLie (central n)) := by
  let := G.finite_lie
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have hm : (conjugate g⁻¹).point m = n := by rw [conjugate_at,inv_inv,hg]
  have hmem (v : G.lie) (hv : v ∈ subgroupLie (central m)) :
      (localAdEquiv g : G.lie →ₗ[K] G.lie) v ∈ subgroupLie (central n) := by
    intro a ha
    change v.val.lin ((conjugate g⁻¹).pull a) = 0
    apply hv
    intro b hb
    rw [← Hom.point_eval]
    apply ha
    have he := (Subgroup.mem_centralizer_singleton_iff.mp hb).map (conjugate g⁻¹).point
    rw [hm] at he
    exact Subgroup.mem_centralizer_singleton_iff.mpr he
  exact LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective ((localAdEquiv g).toLinearMap.restrict hmem) from fun _ _ he =>
      Subtype.ext ((localAdEquiv g).injective (congrArg Subtype.val he)))

theorem dimension_of_pair (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (x : Null G) (hc : IsConj (expPoint red x).val n) :
    ringKrullDim (Coord x.property) = ↑(p_w d w + r_w w + (Omega d w).card) ∧
    ringKrullDim (GroupCoord red x) = ↑(p_w d w + r_w w + (Omega d w).card) ∧
    finrank K ((G.coneAction red.smooth).orbitDifferential (coneEval x.val x.property)).range =
      p_w d w + a_w w ∧
    finrank K ((G.involutionAction red.smooth).orbitDifferential
      (involutionEval n hi)).range = p_w d w + a_w w := by
  let := G.finite_lie
  let := Multiplicity.lie_finite red x
  let := Multiplicity.group_finite red x
  have hw := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
  obtain ⟨r,_⟩ := root_structure K G red F d
  have hr := involution_orbitDifferential_rank red.smooth r hw.involutive hw.signed_mem hn hi
  obtain ⟨g,u,_,_,J,_,_,_,_,_,_,hl,hg⟩ := covers red d x
  have hc' : IsConj (expPoint red (tr x g)).val n :=
    (show IsConj (expPoint red x).val (expPoint red (tr x g)).val from
      isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩).symm.trans hc
  have he := hg.tangent_excess
  rw [atE,tangent_stabilizer,central_stabilizer,
    le_antisymm (central_le_of_conj hc') (central_le_of_conj hc'.symm)] at he
  have hk := ((G.involutionAction red.smooth).orbitDifferential
    (atE red (tr x g))).finrank_range_add_finrank_ker
  have hn' := ((G.involutionAction red.smooth).orbitDifferential
    (involutionEval n hi)).finrank_range_add_finrank_ker
  rw [hr,involutionDifferential_ker,← show diffOp n = LinearMap.id + localAd n from rfl,
    tangent_pairs red d hw hn hi] at hn'
  have hgg := hg.rank
  rw [Multiplicity.model_rank (moved_group_model red x g)] at hgg
  have hdim : D_J d J = p_w d w + r_w w + (Omega d w).card := by
    have h := f_w_add_a_w w hw.involutive
    rw [atE] at hgg hk
    omega
  rw [← hdim]
  refine ⟨hl.row.dimension,hg.row.dimension,?_,hr⟩
  rw [← orbit_differential_rank red x,involution_rank_conjugate red.smooth _ hi hc,hr]

/-- The two coordinate rings are those of the orbit closures through
the group lift n and the image of the moving Levi cascade, respectively. -/
theorem proposition_pairs (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    let L := moving_group F n
    ∃ redL : (Hull.scheme L).Reductive, IsLevi (Hull.incl L) ∧
    ∃ (FL : (Hull.scheme L).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
      RootPosition d (Hull.incl L) dL e w ∧
      ringKrullDim (GroupCoord red (psiPoint red ⟨n,hi⟩)) =
        ↑(p_w d w + r_w w + (Omega d w).card) ∧
      finrank K ((G.involutionAction red.smooth).orbitDifferential
        (involutionEval n hi)).range = p_w d w + a_w w ∧
      ∀ r : dL.CascadeParameters,
        let x := lieImage (Hull.incl L) ⟨r.X,(r.manuscript redL).2.1⟩
        ringKrullDim (Coord x.property) = ↑(p_w d w + r_w w + (Omega d w).card) ∧
        finrank K ((G.coneAction red.smooth).orbitDifferential
          (coneEval x.val x.property)).range = p_w d w + a_w w := by
  intro L
  obtain ⟨redL,hι,_,_,FL,dL,e,h,_⟩ := moving_data red d hn ((invol_iff _).mp hi)
  have hg := dimension_of_pair red d hn hi (psiPoint red ⟨n,hi⟩) (by rw [expPoint_psiPoint])
  refine ⟨redL,hι,FL,dL,e,h,hg.2.1,hg.2.2.2,?_⟩
  intro r x
  obtain ⟨b,_,hb⟩ := match_levi red redL hι h hn hi r
  have hx : tr x b = psiPoint red ⟨n,hi⟩ := Subtype.ext hb
  have hc : IsConj (expPoint red x).val n := by
    refine isConj_iff.mpr ⟨b,?_⟩
    refine (expPoint_equivariant red b x).symm.trans ?_
    change (expPoint red (tr x b)).val = n
    rw [hx,expPoint_psiPoint]
  have hl := dimension_of_pair red d hn hi x hc
  exact ⟨hl.1,hl.2.2.1⟩

end PhaseTwo.ManuscriptOrbit
