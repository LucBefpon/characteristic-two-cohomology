import PhaseTwo.ManuscriptOrbitMatch
import PhaseTwo.CReviewAction
import PhaseTwo.HeightImageGeometric
import PhaseTwo.HeightKernelLabel

/-!
# Equality of the moving Levi and ambient degrees on the face

The given chamber is positive on the moving Levi. A weight lying on
the face is self-dual and dominant in both groups. Its highest line
restricts nontrivially, and restriction is homogeneous for the actual
cohomological degree. Reading off the label twice compares the two
pairings with the respective cascade sums.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.Extension.Integration
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open PhaseTwo.Rep PhaseTwo.Chart PhaseTwo.Orbit

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

universe v
variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

theorem moving_degree (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dL e w) (i : d.Λ) (hw : w i.val = -i.val) :
    e.symm i.val ∈ dL.Λ ∧ dL.degree (e.symm i.val) = d.degree i.val := by
  have hL : e.symm i.val ∈ dL.Λ := by
    apply (dL.mem_Λ _).mpr
    constructor
    · apply e.injective
      rw [map_neg,h.longest,e.apply_symm_apply,hw,neg_neg]
    intro a ha
    rw [← levi_pair h ha,e.apply_symm_apply]
    exact ((d.mem_Λ _).mp i.property).2 _ ((h.positive a).mp ha).1
  let j : dL.Λ := ⟨e.symm i.val,hL⟩
  have he : e j.val = i.val := e.apply_symm_apply _
  obtain ⟨x,hx,hn⟩ := HeightImage.ext_nonzero redL red hι h.matches j i he
  let p := d.orderSectionData red
  let X := G.extUntwist red.smooth
  let Y := L.extUntwist redL.smooth
  let f := Untwist.extend ι.pullExt
  have hh := (d.split X.rep).proj_highest ((p.parameters.contracts p.positive).rational X.rep).1
    x.property (i := i.val) rfl
  rw [(d.split X.rep).proj_same hx] at hh
  have hp := HeightLevi.over_points (HeightImage.ext_over redL red ι)
  have hh' : dL.weights.Highest Y.rep.onPoints j.val (f x.val) := by
    constructor
    · apply HeightLevi.weight (f := f.toLinearMap) hp h.matches dL d
      rwa [he]
    intro g hg
    have hu : ι.point g ∈ F.U := by
      obtain ⟨hg',k,hk⟩ := hg
      exact ⟨positive_map red redL h hg',k,by rw [← map_pow,hk,map_one]⟩
    exact (hp g x.val).trans (congrArg f (hh.2 _ hu))
  let q := (d.degree i.val).toNat
  have hq : d.degree i.val = q := (Int.toNat_of_nonneg (d.degree_nonneg i)).symm
  have hxq : x.val.val ∈ G.FirstExtq q := HeightKernel.highest_homogeneous red d hh hq
  have hyq : f x.val ∈ L.uDegree q := ι.pullExt_degree hxq
  exact ⟨hL,(dL.ext_highest_labels redL hyq hn hh').2.1.trans hq.symm⟩

theorem degree_on_face {red : G.Reductive} {x : Null G} {J : Finset F.P}
    (hj : OppositionStable d J)
    (hx : FaceConclusion.{v} red d J (lieAct red x) (lieU red x))
    (hc : IsConj (expPoint red x).val n) (ho : OpenAt F n)
    (hn : F.Implements n w.toLinearMap)
    (redL : L.Reductive) (hι : IsLevi ι) (h : RootPosition d ι dL e w)
    {i : F.P} (hi : i ∈ CharTwo.Extension.FaceData.face d J) :
    e.symm i ∈ dL.Λ ∧ dL.degree (e.symm i) = d.degree i := by
  have hw : w i = -i := by
    rw [← mem_antiFixed,CReview.anti_eq_faceLattice hj hx hc ho hn]
    exact face_subset_faceLattice d J hi
  exact moving_degree red redL hι h ⟨i,hi.1⟩ hw

end PhaseTwo.ManuscriptOrbit
