import PhaseTwo.ManuscriptEarlySpecialOpenProjection

/-! # Projection is an isomorphism of both represented open orbits -/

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

open QuotientOrbit
open CharTwo.AstraSprint.Orbit (atRep)

private theorem unramified_pair (red : G.Reductive) (x : Null G)
    (hl : ((G.coneAction red.smooth).schemeStabilizer (coneEval x.val x.property)).scheme.Smooth)
    (hg : ((G.involutionAction red.smooth).schemeStabilizer (atE red x)).scheme.Smooth) :
    (lieAct red x).schemeStabilizer (atRep x.property) =
      (G.involutionAction red.smooth).schemeStabilizer (atE red x) := by
  have h (U : G.SubgroupEquations) (hu : U.scheme.Smooth) : U.ideal.radical = U.ideal :=
    ((Ideal.isRadical_iff_quotient_reduced _).mpr (OrbitRow.smooth_reduced U hu)).radical
  apply SubgroupEquations.ext
  rw [CReview.stabilizer_model (G.separating_of_smooth red.smooth) (cone_model red.smooth x.property),
    ← h _ hl,← h _ hg]
  exact (reduced_stabilizers red x).1.symm

include q red in
theorem open_orbits (hs : 2*rk y < n+1) :
    Projected π (groupAction (reductive K n) y) (groupPoint (reductive K n) y)
      (groupAction red (lieImage π y)) (groupPoint red (lieImage π y)) ∧
    Projected π (lieAct (reductive K n) y) (atRep y.property)
      (lieAct red (lieImage π y)) (atRep (lieImage π y).property) := by
  let x := lieImage π y
  let r := reductive K n
  let := _root_.PhaseTwo.Multiplicity.lie_finite red x
  let := _root_.PhaseTwo.Multiplicity.lie_finite r y
  let := _root_.PhaseTwo.Multiplicity.group_finite red x
  let := _root_.PhaseTwo.Multiplicity.group_finite r y
  have hy := (small K y hs).2.2
  have hx := q.smooth red hs
  constructor
  · apply projected red q.isogeny (group_model r y).inj (group_model red x).inj
    rw [SubgroupEquations.ext (CReview.stabilizer_model
      (G.separating_of_smooth red.smooth) (group_model red x)),
      SubgroupEquations.ext (CReview.stabilizer_model
        ((group K n).separating_of_smooth r.smooth) (group_model r y))]
    exact q.group_preimage red hs
  apply projected red q.isogeny (cone_model r.smooth y.property).inj (cone_model red.smooth x.property).inj
  rw [unramified_pair red x hx.1 hx.2,unramified_pair r y hy.1 hy.2.1]
  exact q.group_preimage red hs

end ScalarQuotient

end
end PhaseTwo.Manuscript.Special
