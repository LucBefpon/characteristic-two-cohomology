import PhaseTwo.RepCascadeImage
import PhaseTwo.RepRankTransport

/-!
# Equality of orbit-map differential ranks for each pair

The formula is relative to a single ambient flag, with no assumption
that either original representative lies in a special cell.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

open Module

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

theorem rank_at_levi (red : G.Reductive) (redL : L.Reductive) (hι : ι.ClosedImmersion)
    (r : dL.CascadeParameters) (h : RootPosition d ι dL e w)
    (hn : F.Implements (ι.point r.n) w.toLinearMap) (x : Null G)
    (hg : ∃ g : G.Point K, x.val = localAd g (ι.tangent r.X))
    (hc : IsConj (expPoint red x).val (ι.point r.n)) :
    finrank K ((G.involutionAction red.smooth).orbitDifferential
      (involutionEval (expPoint red x).val (expPoint red x).property)).range =
        p_w d w + a_w w ∧
    finrank K ((G.coneAction red.smooth).orbitDifferential
      (coneEval x.val x.property)).range = p_w d w + a_w w := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨rankL,_⟩ := root_structure K L redL FL dL
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  have hi : (ι.point r.n : G.Point K) ^ 2 = 1 := by
    rw [← map_pow,(r.manuscript redL).1,map_one]
  have hw := weyl_of_normalizer red d hn (inv_eq_of_mul_eq_one_right (by rwa [← sq]))
  constructor
  · rw [involution_rank_conjugate red.smooth _ hi hc]
    exact involution_orbitDifferential_rank red.smooth rank hw.involutive hw.signed_mem hn hi
  have hC := cascade_push h
    (InvolutionCascade.of_w₀ rankL.support.signed (dL.orbit_expansion redL).1)
  obtain ⟨t,ht⟩ := embedded_cascade redL hι h hs r
  obtain ⟨g,hg⟩ := hg
  have he : x.val = localAd (g * F.T.τ t) (cascadeSumVec p (levi_cascade dL e)) := by
    rw [hg,ht,localAd_mul]
  rw [cone_rank_conjugate red.smooth _ (cascadeSumVec_rsq_zero hs hd hC) _ he]
  exact cone_orbitDifferential_rank red.smooth hs rank.central hd hw hC

theorem orbit_differential_formula (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ (w : F.P ≃ₗ[ℤ] F.P) (n : G.Point K), WeylInvolution d w ∧
      F.Implements n w.toLinearMap ∧ IsConj (expPoint red x).val n ∧
      finrank K ((G.involutionAction red.smooth).orbitDifferential
        (involutionEval (expPoint red x).val (expPoint red x).property)).range =
          p_w d w + a_w w ∧
      finrank K ((G.coneAction red.smooth).orbitDifferential
        (coneEval x.val x.property)).range = p_w d w + a_w w := by
  obtain ⟨B,hB,aB,fB,L,redL,ι,hι,FL,dL,r,e,w,hg,hc,h,hn,_⟩ := lie_representative_at red d x
  have hi : (ι.point r.n : G.Point K) ^ 2 = 1 := by
    rw [← map_pow,(r.manuscript redL).1,map_one]
  have hw := weyl_of_normalizer red d hn (inv_eq_of_mul_eq_one_right (by rwa [← sq]))
  exact ⟨w,ι.point r.n,hw,hn,hc,rank_at_levi red redL hι.1 r h hn x hg hc⟩

theorem orbit_differential_rank (red : G.Reductive) (x : Null G) :
    finrank K ((G.involutionAction red.smooth).orbitDifferential
      (involutionEval (expPoint red x).val (expPoint red x).property)).range =
    finrank K ((G.coneAction red.smooth).orbitDifferential
      (coneEval x.val x.property)).range := by
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨_,_,_,_,_,hy,hx⟩ := orbit_differential_formula red d x
  exact hy.trans hx.symm


end PhaseTwo.Rep
