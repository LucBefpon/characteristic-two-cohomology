import CharTwo.VertexOrbitOpenConclusion

/-!
# The proposition on the degrees of the orbit cover

This module combines the field calculation with the scheme statements
of orbits.tex, Proposition prop:degrees, for both rows of the orbit
theorem. The bases are open unions of principal charts of the actual
affine closures. All test functors use arbitrary commutative K-algebras.

* OpenBase to OpenCover prove generic freeness and produce a cover by
  translations. OpenFlat to OpenCartesian prove the tensor tests for
  faithful flatness, finite presentation and the fppf pullback property.
* OpenCharts represents the open by principal affine charts. OpenRelation
  identifies the equivalence relation. OpenTarget to OpenQuotient prove
  effective descent and unique factorization for invariant maps.
* OpenFiber to OpenProduct identify the homogeneous quotient fibre and
  trivialize the pullback to G. OpenTriangle and OpenPrincipal identify
  the map with the given ring inclusion on inverse images of charts.
  OpenFunctions and OpenGlobal compute all global functions by descent.
* OpenRow and OpenRowFiber apply this to the two projections of any
  orbit row. OpenCorrection to OpenRowSmooth prove infinitesimal
  smoothness of both opens and the asserted projections.
* OpenFiberRing through OpenTruncated identify the actual pointed
  fibre. They combine the field degree, Nakayama's lemma and
  BarTruncated's tangent bound and classification.
* OpenLocalDegree through OpenFinite produce the finite simultaneous
  chart cover, its bases, radiciality, and square containment.
* OpenConclusion packages the results in OrbitRow.GeometricDegrees.
  The theorem below handles all flags and all compatible choices of
  rank-one parameters, with independent nonzero negative root vectors.

OpenImage and OpenSupport give the equalities of images on full
spectra and the equality with the subgroup equations of the actual
reduction. No choice of group law on the pointed fibre is used.

## Crosswalk to inputs/source/orbits.tex

* Lines 148–151 use OrbitRow.GeometricDegrees.finite, whose finite
  chart cover has an affine inverse image on all tests, localized
  square containment, a basis indexed by Fin (2^f), and universal
  homeomorphism after arbitrary scalar extension.
* Lines 151–155 use the fields fiber, length, model, represent and
  pointed. The theorem quotientFiberTuples_natural also gives the
  direct description by tuples over arbitrary algebras.
* Lines 155–162 and 209–224 use fields, through OrbitRow.Conclusions
  and DegreeFacts. The three maps of fraction fields are the actual
  maps induced by the orbit comparison, with their sources identified.
* Lines 164–183 use lower, upper, triangle, product, functions, the
  two smoothness tests, the images and the reduction. For lines
  184–200 the proof instead uses the field degree lower bound for
  fibre length and the upper bound from infinitesimal motion.

## Direct project imports

Each line gives a module followed by the project modules it imports.
Unqualified names share the prefix CharTwo.VertexOrbitOpen.

```
Umbrella ← Conclusion
Action ← Fiber
Base ← Mathlib only
BaseChange ← FlatCover
Basis ← Leading
Cartesian ← Descent
Change ← Basis
Charts ← Cartesian
Compatible ← Quotient LocalDegree
Conclusion ← Finite Truncated Support CharTwo.DegreeTheorem
Correction ← Quotient CharTwo.LocalSmoothUniversal
Cover ← Generic CharTwo.VertexOrbit
Descent ← BaseChange
Fiber ← Quotient
FiberLength ← FiberRing CharTwo.DegreeBasic
FiberRing ← Cartesian
Finite ← FiniteChart Row CharTwo.DegreeChain
FiniteChart ← Compatible
Flat ← Base
FlatCover ← FlatLocal Cover
FlatLocal ← Flat
Functions ← Quotient
Generic ← Change
Global ← Functions
Image ← Triangle
Leading ← Order
LocalDegree ← Generic CharTwo.DegreeEquality CharTwo.LocalUniversal
Order ← Base
Principal ← Triangle
Product ← Action
Projection ← Row Smooth
Quotient ← Universal
Relation ← Charts CharTwo.BarStabilizerDescent
Row ← Principal Global CharTwo.CoverStabilizer
RowFiber ← Row
RowFiberRing ← RowFiber CharTwo.DegreeChain FiberLength
RowSmooth ← Projection CharTwo.DegreeStabilizer
Smooth ← Correction
Support ← Image RowSmooth
Target ← Relation
Triangle ← Product
Truncated ← RowFiberRing CharTwo.BarTruncated
Universal ← Target
```
-/
namespace CharTwo
open AffineGroup
noncomputable section
set_option autoImplicit false

namespace AffineGroup.Flag.Data
open AlgebraAction

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {red : G.Reductive} {n : G.Point K} {hn : n^2 = 1} {x : G.lie} {hx : G.rsq x = 0}

def OrbitOnExt.GeometricDegrees (o : d.OrbitOnExt red n hn x hx) : Prop :=
  letI : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  letI : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  o.group.GeometricDegrees red d.f ∧ o.lie.GeometricDegrees red d.f

theorem OrbitOnExt.geometric_degrees (o : d.OrbitOnExt red n hn x hx)
    (r : d.OrbitRanks red.smooth n hn x hx) : o.GeometricDegrees := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact ⟨o.group.geometric_degrees red (by rw [r.group.rank,Nat.sub_add_cancel d.f_le_D]),
    o.lie.geometric_degrees red (by rw [r.lie.rank,Nat.sub_add_cancel d.f_le_D])⟩

structure GeometricDegrees (d : F.Data) (red : G.Reductive) : Prop where
  defect : d.OrbitDefect
  existence : Nonempty d.CascadeParameters
  both : ∀ (r : d.CascadeParameters) {E : ↥d.cascade → G.lie}, d.NegativeVectors E →
    ∃ (hn : r.n^2 = 1) (hx : G.rsq (∑ i, E i) = 0)
      (o : d.OrbitOnExt red r.n hn (∑ i, E i) hx),
      d.OrbitRanks red.smooth r.n hn (∑ i, E i) hx ∧ o.GeometricDegrees

theorem geometric_degrees (d : F.Data) (red : G.Reductive) : d.GeometricDegrees red := by
  refine ⟨d.orbit_defect red,d.cascadeParameters_exist red,?_⟩
  intro r E he
  obtain ⟨a,b,_,o,m⟩ := r.orbit_with_ranks red he
  exact ⟨a,b,o,m,o.geometric_degrees m⟩

end AffineGroup.Flag.Data

structure PropositionDegrees : Prop where
  degrees : DegreeStatements
  at_flag : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type}
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive) (F : G.Flag) (d : F.Data),
    d.GeometricDegrees red
  at_pair : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type}
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.SchemeCriterion),
    let red := G.reductive_iff_scheme.mpr h
    (∃ r, Nonempty (G.SchemePairs r)) ∧
    ∀ {r : ℕ} (p : G.SchemePairs r),
      (p.flag red).T.splitMap = p.val.1 ∧ (p.flag red).plus = p.val.2.points K ∧
      Nonempty (p.flag red).Data ∧
      ∀ d : (p.flag red).Data, d.IndexConventions red ∧ d.GeometricDegrees red

theorem propositionDegrees : PropositionDegrees where
  degrees := degreeStatements
  at_flag := fun _ _ _ _ _ _ _ _ _ red _ d => d.geometric_degrees red
  at_pair := by
    intro K _ _ _ A _ _ _ G h
    let red := G.reductive_iff_scheme.mpr h
    exact ⟨G.scheme_pair_exists red,fun {_} p =>
      ⟨p.flag_torus red,rfl,p.has_data red,
        fun d => ⟨d.index_conventions red,d.geometric_degrees red⟩⟩⟩

end
end CharTwo

#print axioms CharTwo.OrbitOpen.quotient
#print axioms CharTwo.OrbitOpen.Homogeneous.descends_iff
#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.quotient_finite
#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.quotientFiberTuples_natural
#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.geometric_degrees
#print axioms CharTwo.propositionDegrees
