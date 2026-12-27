import PhaseTwo.ManuscriptTableSpRank
import PhaseTwo.ManuscriptOrbitPairsOccurrence

/-! # §9, passage from the root calculations to both orbit closures -/
namespace PhaseTwo.ManuscriptTable
noncomputable section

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
open _root_.PhaseTwo.ManuscriptOrbit
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v

variable {J L : Finset F.P} {m r : ℕ}

/-- An entry of the table includes an involutive lift, both orbit
closures with their surviving faces, and the ranks on the two actual
orbit differentials. All lifts and all choices on the moving Levi are
allowed. -/
structure Row (red : G.Reductive) (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P)
    (L : Finset F.P) (m r : ℕ) : Prop where
  lift : ∃ n : G.Point K, F.Implements n w.toLinearMap ∧ n^2 = 1
  orbits : ∀ {n : G.Point K}, F.Implements n w.toLinearMap → ∀ hi : n^2 = 1,
    let z := psiPoint red ⟨n,hi⟩
    let M := moving_group F n
    FaceConclusion.{v} red d L (groupAction red z) (groupU red z) ∧
    ringKrullDim (GroupCoord red z) = ↑m ∧
    finrank K ((G.involutionAction red.smooth).orbitDifferential
      (involutionEval n hi)).range = r ∧
    ∃ redM : (Hull.scheme M).Reductive, IsLevi (Hull.incl M) ∧
    ∃ (FM : (Hull.scheme M).Flag) (dM : FM.Data) (e : FM.P ≃ₗ[ℤ] F.P),
      RootPosition d (Hull.incl M) dM e w ∧ Nonempty dM.CascadeParameters ∧
      ∀ c : dM.CascadeParameters,
        let x := lieImage (Hull.incl M) ⟨c.X,(c.manuscript redM).2.1⟩
        IsConj (expPoint red x).val n ∧
        FaceConclusion.{v} red d L (lieAct red x) (lieU red x) ∧
        ringKrullDim (Coord x.property) = ↑m ∧
        finrank K ((G.coneAction red.smooth).orbitDifferential
          (coneEval x.val x.property)).range = r

/-- Apply Proposition 9.2 and the deletion rule of Corollary 9.3 to
the numerical and root calculations in a row. -/
theorem row (red : G.Reductive) (h : d.RootSupport) (hj : OppositionStable d J)
    (hf : ∀ a ∈ J, wOppFace h hj a = a)
    (hL : J \ OmegaPos d (wOppFace h hj) = L)
    (hm : p_w d (wOppFace h hj) + r_w (wOppFace h hj) + (Omega d (wOppFace h hj)).card = m)
    (hr : p_w d (wOppFace h hj) + a_w (wOppFace h hj) = r) :
    Row.{v} red d (wOppFace h hj) L m r := by
  obtain ⟨_,_,E,⟨p⟩⟩ := reductive_root_hypotheses d red
  refine ⟨involutive_lift red d (wOppFace_involutive h (h.opposes E) p hj)
    (d.reflections_normalize (wOppFace_mem_reflections h E hj)),?_⟩
  intro n hn hi z M
  obtain ⟨redM,hι,FM,dM,e,hp,hg,hg',hl⟩ := proposition_pairs red d hn hi
  have hz : IsConj (expPoint red z).val n := by
    rw [show expPoint red z = ⟨n,hi⟩ from expPoint_psiPoint red _]
  rw [← hL,← hm,← hr]
  refine ⟨(deleted_face h hj hf hn hz).2,hg,hg',redM,hι,FM,dM,e,hp,
    dM.cascadeParameters_exist redM,?_⟩
  intro c x
  obtain ⟨b,_,hb⟩ := match_levi red redM hι hp hn hi c
  have hx : tr x b = psiPoint red ⟨n,hi⟩ := Subtype.ext hb
  have hc : IsConj (expPoint red x).val n := by
    refine isConj_iff.mpr ⟨b,(expPoint_equivariant red b x).symm.trans ?_⟩
    change (expPoint red (tr x b)).val = n
    rw [hx,expPoint_psiPoint]
  exact ⟨hc,(deleted_face h hj hf hn hc).1,hl c⟩

end
end PhaseTwo.ManuscriptTable
