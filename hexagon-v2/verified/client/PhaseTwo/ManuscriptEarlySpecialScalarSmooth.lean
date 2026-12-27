import PhaseTwo.ManuscriptEarlySpecialScalarStabilizer

/-! # Smooth stabilizers in both open orbits below half rank -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

namespace ScalarQuotient
variable (q : ScalarQuotient π p) (red : G.Reductive) (a : Label K y)

include q red in
theorem move_lie (g : (group K n).Point K) :
    lieImage π (movePoint y g) = AstraSprint.Lines.tr (lieImage π y) (π.point g) := by
  apply (expEquiv red).injective
  apply Subtype.ext
  change (expPoint red _).val = (expPoint red _).val
  erw [← q.relates red,expPoint_equivariant _ g y,expPoint_equivariant red _ (lieImage π y),
    map_mul,map_mul,
    map_inv,q.relates red]

include q red in
theorem smooth (hs : 2*rk y < n+1) :
    ((G.coneAction red.smooth).schemeStabilizer
      (coneEval (lieImage π y).val (lieImage π y).property)).scheme.Smooth ∧
    ((G.involutionAction red.smooth).schemeStabilizer
      (atE red (lieImage π y))).scheme.Smooth := by
  let x := lieImage π y
  let := _root_.PhaseTwo.Multiplicity.lie_finite red x
  let := _root_.PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨g,w,_,_,J,_,_,_,_,_,_,lc,gc⟩ := covers red d x
  have e : f_w w = 0 := by
    apply (gc.row.stabilizer_reduced_iff red gc.rank).mp
    rw [gc.stabilizer]
    obtain ⟨b,hb⟩ := q.isogeny.point_surjective g
    rw [← hb]
    have h := q.stabilizer_reduced red (y := movePoint y b) (by rwa [rank_move])
    rw [q.move_lie red] at h
    exact h
  have sl : ((lieAct red x).schemeStabilizer
      (move (lieAct red x) (AstraSprint.Orbit.atRep x.property) g)).scheme.Smooth := by
    apply lc.row.smooth_of_full_rank red.smooth
    simpa only [e,Nat.add_zero] using lc.rank
  have sg : ((groupAction red x).schemeStabilizer
      (move (groupAction red x) (groupPoint red x) g)).scheme.Smooth := by
    apply gc.row.smooth_of_full_rank red.smooth
    simpa only [e,Nat.add_zero] using gc.rank
  have sep := G.separating_of_smooth red.smooth
  have eqL := SubgroupEquations.ext (CReview.stabilizer_model sep (cone_model red.smooth x.property))
  have eqG := SubgroupEquations.ext (CReview.stabilizer_model sep (group_model red x))
  rw [← eqL,← eqG]
  exact ⟨ManuscriptSquares.smooth _ _ g sl,ManuscriptSquares.smooth _ _ g sg⟩

end ScalarQuotient

end
end PhaseTwo.Manuscript.Special
