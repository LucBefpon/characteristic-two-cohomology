import PhaseTwo.ManuscriptTableCDense
import PhaseTwo.ManuscriptTableCCascade
import PhaseTwo.ManuscriptTableCBracket
import PhaseTwo.ManuscriptTableCChamber

/-! # The C₃ example after Corollary 9.3 -/

namespace PhaseTwo.ManuscriptTableC
noncomputable section
open CharTwo CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

open CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptOrbit
open scoped Classical
universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    (red : G.Reductive) (t : HasType d (typeC 3))

open CharTwo.AstraSprint.TheoremD

include red t

/-- Every involutive lift gives the asserted group orbit. The Lie point is
the indicated sum of negative root vectors for any choice of root groups. -/
theorem representatives (hn : F.Implements n (action red t).toLinearMap) (hi : n^2 = 1)
    {p : d.RootGroups} (h : p.RootSpaces) :
    DenseGroupOrbit red n hi ∧
    ringKrullDim (GroupCoord red (psiPoint red ⟨n,hi⟩)) = 12 ∧
    ∃ x : Null G, x.val = rootVec p (-t.rootMap θ) + rootVec p (-t.rootMap η) ∧
      IsConj (expPoint red x).val n ∧
      DenseConeOrbit red x ∧ ringKrullDim (Coord x.property) = 12 := by
  obtain ⟨hg,hgd⟩ := dense_group red t hn hi
  obtain ⟨redL,hι,_,_,FL,dL,e,hp,_⟩ := moving_data red d hn ((invol_iff _).mp hi)
  obtain ⟨r⟩ := dL.cascadeParameters_exist redL
  obtain ⟨b,_,hb⟩ := match_levi red redL hι hp hn hi r
  obtain ⟨s,hs⟩ := embedded_cascade redL hι.1 hp h r
  rw [levi_eq red t redL hp] at hs
  let x : Null G := ⟨cascadeSumVec p (pairSet t),
    cascadeSumVec_rsq_zero h (d.parity red).reduced (cascade red t)⟩
  have hx : tr x (b * F.T.τ s) = psiPoint red ⟨n,hi⟩ := by
    apply Subtype.ext
    change localAd (b * F.T.τ s) (cascadeSumVec p (pairSet t)) = _
    rw [localAd_mul,← hs,hb]
  have hc : IsConj (expPoint red x).val n := by
    refine isConj_iff.mpr ⟨_,(expPoint_equivariant red (b * F.T.τ s) x).symm.trans ?_⟩
    change (expPoint red (tr x (b * F.T.τ s))).val = n
    rw [hx,expPoint_psiPoint]
  refine ⟨hg,hgd,x,?_,hc,dense_lie red t hn hi x hc⟩
  have hθ : t.rootMap θ ∈ d.roots := (cascade red t).sub (Finset.mem_insert_self _ _)
  have hη : t.rootMap η ∈ d.roots := (cascade red t).sub
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  change cascadeSumVec p (pairSet t) = _
  rw [rootVec_neg_pos h.support.signed p hθ,rootVec_neg_pos h.support.signed p hη,
    cascadeSumVec,pairSet,Finset.sum_insert (by
      rw [Finset.mem_singleton]
      exact t.rootMap_injective.ne distinction),Finset.sum_singleton]

/-- The printed example, with the actual lift built from the computed cascade. -/
theorem typeC3 :
    InvolutionCascade d (action red t) {t.rootMap θ,t.rootMap η} ∧
    action red t (t.rootMap γ) = -t.rootMap δ ∧
    t.simple 1 = t.rootMap γ + action red t (t.rootMap γ) ∧
    Omega d (action red t) = {t.simple 1,-t.simple 1} ∧
    (¬ ∃ x : Null G, FaceConclusion.{u} red d {t.simple 1} (lieAct red x) (lieU red x)) ∧
    (¬ ∃ x : Null G, FaceConclusion.{u} red d {t.simple 1} (groupAction red x) (groupU red x)) ∧
    p_w d (action red t) = 8 ∧ r_w (action red t) = 2 ∧
    (Omega d (action red t)).card = 2 ∧
    ∃ p : d.RootGroups, p.RootSpaces ∧
      G.model.ad (rootVec p (t.rootMap γ)) (rootVec p (action red t (t.rootMap γ))) ≠ 0 ∧
      let n := cascadeLift p (cascade red t).sub
      F.Implements n (action red t).toLinearMap ∧
      ∃ hi : n^2 = 1, DenseGroupOrbit red n hi ∧
        ringKrullDim (GroupCoord red (psiPoint red ⟨n,hi⟩)) = 12 ∧
        ∃ x : Null G, x.val = rootVec p (-t.rootMap θ) + rootVec p (-t.rootMap η) ∧
          IsConj (expPoint red x).val n ∧
          DenseConeOrbit red x ∧ ringKrullDim (Coord x.property) = 12 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have h := rank.spaces hd
  obtain ⟨hi,hn⟩ := cascadeLift_spec h hd (cascade red t)
  exact ⟨cascade red t,(exchange red t).1,(exchange red t).2,obstructions red t,
    (missing.{u} red t).1,(missing.{u} red t).2,(counts red t).1,(counts red t).2,
    obstruction_count red t,_,h,bracket red t h,hn,hi,representatives red t hn hi h⟩

end
end PhaseTwo.ManuscriptTableC
