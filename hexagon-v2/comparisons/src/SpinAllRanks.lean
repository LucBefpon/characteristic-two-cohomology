import SpinOrbitMap
import SpinSchemeRank

/-!
# Actual rank pullbacks for the Clifford cover, independently of a based source
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open CharTwo.AffineGroup.Representation CharTwo.PhaseTwo.AC CharTwo.AstraSprint.Lines
open CharTwo.ExtensionA204.ConcreteExamples
open PhaseTwo.ManuscriptLate.Spin (parameter Cover equation incl t Double)
open BaseChange (along)
attribute [local instance] special_finite
variable {r : ℕ} [CharP K 2] {π : G.Hom (special K n alt)} {a : Axis π}

open DerivedCover CharTwo.Extension.Rigidity
variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem reference_lift (red : G.Reductive) (redS : (special K n alt).Reductive)
    (hπ : CentralIsogeny π) (h : Full K n alt) (hr : r ≤ n) :
    ∃ x : Null G, (SpinComparison.natural K n alt).coneMatrix (basis K n alt)
      ((coneEval x.val x.property).comp π.pullN) = SO.reference alt n r K := by
  have he := SO.ref_mem alt n r K
  obtain ⟨y,hy⟩ := (h.cone_image _).mpr (show SO.OnLocus n (SO.reference alt n r K) from
    ⟨he.1,he.2.1,he.2.2.trans hr⟩)
  obtain ⟨p,hp⟩ := ConeDescent.lift_point red redS hπ y
  exact ⟨lieOfConePoint p,by rw [coneEval_lieOfConePoint,hp,hy]⟩

namespace Identification
variable (q : Identification a) (hs : Semisimple G) (hc : SimplyConnected G)
    (hπ : CentralIsogeny π) (red : (special K n alt).Reductive) (h : Full K n alt)
include q hs hc hπ red h

theorem reference_orbit (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    ∃ x : Null G, (SpinComparison.natural K n alt).coneMatrix (basis K n alt)
        ((coneEval x.val x.property).comp π.pullN) = SO.reference alt n r K ∧
      Ideal.map π.pullN (rankIdeal K n r alt) =
        Orbit.ideal (G.coneAction hs.reductive.smooth) (coneEval x.val x.property) := by
  obtain ⟨x,hx⟩ := reference_lift hs.reductive red hπ h hr
  refine ⟨x,hx,orbit_above hs.reductive red hπ _ hx h hl hr he ?_ ?_⟩
  · exact (q.rank_torsor hs hc hπ red h hr).cover.injective
  exact (q.normal hs hc hπ red h hl hr he).1

theorem preimage_result (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    Small.Result hs.reductive (Ideal.map π.pullN (rankIdeal K n r alt)) := by
  obtain ⟨_,hi,hg⟩ := q.normal hs hc hπ red h hl hr he
  obtain ⟨x,_,hx⟩ := q.reference_orbit hs hc hπ red h hl hr he
  exact ⟨hi,hg,x,hx⟩

theorem geometry : Geometry π :=
  ⟨hs,red,⟨hs.reductive,hπ,hc⟩,Rep.isogeny_fppf hπ,fun _ hu => h.rank_quotient hu,
    fun _ => BaseChange.cartesian _ _,fun _ hu => ⟨_,q.rank_torsor hs hc hπ red h hu⟩,
    fun _ => q.preimage_result hs hc hπ red h⟩

#print axioms reference_orbit
#print axioms preimage_result
#print axioms geometry
end Identification

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
