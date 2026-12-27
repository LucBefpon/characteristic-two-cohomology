import PhaseTwo.ManuscriptEarlySpecialByReductive
import PhaseTwo.ManuscriptEarlySpecialScalarOpen

/-! # Example 11.3, the scalar quotient of SL in every matrix size -/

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

open QuotientOrbit
open CharTwo.AstraSprint.Orbit (atRep)

theorem Label.constant_entry (a : Label K y) (hs : 2*rk y < n+1) :
    ∃ i : I n, ∀ (D : Type) [CommRing D] [Algebra K D] (t : Fin n → Dˣ),
      t ∈ oneSubWTorusScheme a.w D →
      points K n D ((torus K n).splitMap.hom D t) i i = 1 := by
  rw [a.rank] at hs
  obtain ⟨i,hi⟩ := a.hs.exists_fixed hs
  refine ⟨i,fun D _ _ t ht => ?_⟩
  have e := ht (letter i) ((mem_fixedLattice _ _).mpr (by rw [a.hp,hi]))
  rw [points_entry,entry_ring,e,Units.val_one]

/-- The actual group quotient, given a divisor of the matrix size.
The conclusions apply to the images of all positive ranks below half. -/
theorem example11_3 (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {n p : ℕ} [NeZero n] (h : p ∣ n + 1) :
    letI := ByScalars.finite_type K h
    let H := ByScalars.quotientGroup K h
    let f := ByScalars.projection K h
    let r := reductive K n
    let s := ByScalars.reductive K h
    ScalarQuotient f p ∧ H.Reductive ∧ IsIntegrallyClosed H.Involutions ∧
    IsIntegrallyClosed H.Cone ∧
    ∀ y : Null (group K n), 0 < rk y → 2*rk y < n+1 →
      let x := lieImage f y
      ((H.coneAction s.smooth).schemeStabilizer (coneEval x.val x.property)).scheme.Smooth ∧
      ((H.involutionAction s.smooth).schemeStabilizer (atE s x)).scheme.Smooth ∧
      (¬IsIntegrallyClosed (GroupCoord s x) ↔ Even p) ∧
      (¬IsIntegrallyClosed (AstraSprint.Orbit.Coord x.property) ↔ Even p) ∧
      Projected f (groupAction r y) (groupPoint r y) (groupAction s x) (groupPoint s x) ∧
      Projected f (lieAct r y) (atRep y.property) (lieAct s x) (atRep x.property) := by
  let := ByScalars.finite_type K h
  have q := ByScalars.quotient K h
  let s := ByScalars.reductive K h
  have hf := q.full s
  refine ⟨q,s,hf.1,hf.2,?_⟩
  intro y hy hs
  obtain ⟨hl,hg⟩ := q.smooth s hs
  obtain ⟨hg',hl'⟩ := q.both_iff s hy hs
  exact ⟨hl,hg,(not_congr hg').trans not_not,(not_congr hl').trans not_not,q.open_orbits s hs⟩

end
end PhaseTwo.Manuscript.Special
