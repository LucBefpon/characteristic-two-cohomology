import PhaseTwo.OrbitGroundFaceRows
import PhaseTwo.HeightCartanTriple

/-! # Normalization detects the geometric support of every split bar presentation -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
variable [CharP K 2] [Algebra.FiniteType K A]
open GroundSection WeightBlock
variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (red : G.Reductive) (hs : UpperField.Matches F σ)
    (p : GroundSection.Isomorphism d (barActions red).grTwist (BarH red).grade (Bdegree red))
    (v : CohomologyHeight.Presentation (red.extendField L).smooth d
      (barActions (red.extendField L)).gr (BarH (red.extendField L)).grade
      (Bdegree (red.extendField L)))


def barGeometric :
    UpperField.Geometric (barActions red).grTwist (barActions (red.extendField L)).gr
      (BarH_base red L).theta :=
  UpperField.geometric red.smooth (BarH_base red L).extends_theta
    (FrobeniusAction.compatible red.smooth (BarH_base red L) (G.scalarBarH_coaction L)
      (barActions red) (barActions (red.extendField L))).grTwist
    (barActions (red.extendField L)).grFactor

include red hs in
theorem normalized_support {S : Type} [CommRing S] [Algebra L S]
    {e : B →+* S} {X : G.frobeniusTwist.AlgebraAction B}
    {Y : (G.extendField L).AlgebraAction S}
    {U : ℤ → Submodule K B} {D : ℕ → Submodule K B}
    (p : GroundSection.Isomorphism d X U D) (u : Model d X Y e)
    (hm : ∀ m a, u.E (e a) ∈ d.cartanPiece d.height m ↔ a ∈ U m)
    (hq : ∀ (q : ℕ) a, u.E (e a) ∈ d.cartanPiece d.degree q ↔ a ∈ D q)
    (i : d.Λ) (a : B) :
    project p i a = 0 ↔ (u.E (e a)).val.coeff i = 0 := by
  obtain ⟨N⟩ := normalization u hs
  let t := present N red.smooth hm hq
  exact (same_support red hs p t i a).trans ((project_zero t i a).trans (N.equiv_support red.smooth a i))

include red hs in
theorem layer_support {S : Type} [CommRing S] [Algebra L S] {e : B →+* S}
    {U : Increasing K B} {V : Increasing L S}
    {X : G.frobeniusTwist.AlgebraAction U.Gr} {Y : (G.extendField L).AlgebraAction V.Gr}
    {J : ℕ → Submodule K U.Gr} {D : ℕ → Submodule L V.Gr}
    (b : Base U V e) (p : GroundSection.Isomorphism d X U.grade J)
    (v : CohomologyHeight.Presentation (red.extendField L).smooth d Y V.grade D)
    (hX : UpperField.Geometric X Y b.theta)
    (hD : ∀ q, extendSpace b.extends_theta (J q) = D q)
    (i : d.Λ) (a : U.Gr) :
    project p i a = 0 ↔ (v.equiv (Untwist.of L _ (b.theta a))).val.coeff i = 0 := by
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  let u := fromPresentation b v (r.sectionData hr (red.extendField L)) hX
  have hm (m : ℤ) (x : U.Gr) :
      u.E (b.theta x) ∈ d.cartanPiece d.height m ↔ x ∈ U.grade m :=
    (chart_row v m _).trans (b.grade_iff _ _)
  have hq (q : ℕ) (x : U.Gr) :
      u.E (b.theta x) ∈ d.cartanPiece d.degree q ↔ x ∈ J q := by
    refine (v.degree q (Untwist.of L _ (b.theta x))).trans ?_
    change b.theta x ∈ D q ↔ _
    rw [← hD]
    exact mem_ground_extend _ _ _
  exact normalized_support red hs p u hm hq i a

include hs in
theorem geometric_support (i : d.Λ) (a : (BarH red).Gr) :
    project p i a = 0 ↔
      (v.equiv (Untwist.of L _ ((BarH_base red L).theta a))).val.coeff i = 0 :=
  layer_support red hs (BarH_base red L) p v (barGeometric red) (Bdegree_base red L) i a

end
end PhaseTwo.OrbitGroundFace
