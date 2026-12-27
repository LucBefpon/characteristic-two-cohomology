import Manuscript

/-!
# Types, definitions and transitive axioms for the printed clauses

The declaration index is in review/clauses.tsv. All checks in this file
use the smaller manuscript import. The all-constant audit separately
covers the full import, including proof auxiliaries and the checkpoint.
-/
set_option pp.proofs false
set_option format.width 130
set_option maxHeartbeats 5000000

set_option pp.universes true in
#check @PhaseTwo.Manuscript.main
#print axioms PhaseTwo.Manuscript.main
set_option pp.universes true in
#check @PhaseTwo.Manuscript.theoremA
#print axioms PhaseTwo.Manuscript.theoremA
set_option pp.universes true in
#check @PhaseTwo.Manuscript.geometric_torus
#print axioms PhaseTwo.Manuscript.geometric_torus
set_option pp.universes true in
#check @PhaseTwo.Manuscript.leviTests
#print axioms PhaseTwo.Manuscript.leviTests
set_option pp.universes true in
#check @PhaseTwo.Manuscript.theoremB
#print axioms PhaseTwo.Manuscript.theoremB
set_option pp.universes true in
#check @PhaseTwo.Manuscript.theoremC
#print axioms PhaseTwo.Manuscript.theoremC
set_option pp.universes true in
#check @PhaseTwo.Manuscript.allLocal
#print axioms PhaseTwo.Manuscript.allLocal
set_option pp.universes true in
#check @PhaseTwo.theoremC_hilbert
#print axioms PhaseTwo.theoremC_hilbert
set_option pp.universes true in
#check @PhaseTwo.Manuscript.theoremD
#print axioms PhaseTwo.Manuscript.theoremD
set_option pp.universes true in
#check @PhaseTwo.Manuscript.pullback
#print axioms PhaseTwo.Manuscript.pullback
set_option pp.universes true in
#check @PhaseTwo.DLevi.all_orbits
#print axioms PhaseTwo.DLevi.all_orbits
set_option pp.universes true in
#check @PhaseTwo.Manuscript.refinements
#print axioms PhaseTwo.Manuscript.refinements
set_option pp.universes true in
#check @PhaseTwo.Manuscript.theoremD_field
#print axioms PhaseTwo.Manuscript.theoremD_field
set_option pp.universes true in
#check @PhaseTwo.Criteria.frobenius_exp
#print axioms PhaseTwo.Criteria.frobenius_exp
set_option pp.universes true in
#check @PhaseTwo.Criteria.frobenius_psi
#print axioms PhaseTwo.Criteria.frobenius_psi

set_option pp.universes false

#print PhaseTwo.Manuscript.Statements
#print axioms PhaseTwo.Manuscript.Statements
#print PhaseTwo.Manuscript.GeometricStatements
#print axioms PhaseTwo.Manuscript.GeometricStatements
#print CharTwo.AffineGroup
#print axioms CharTwo.AffineGroup
#print CharTwo.AffineGroup.Reductive
#print axioms CharTwo.AffineGroup.Reductive
#print CharTwo.AffineGroup.Smooth
#print axioms CharTwo.AffineGroup.Smooth
#print CharTwo.AffineGroup.GeometricallyConnected
#print axioms CharTwo.AffineGroup.GeometricallyConnected
#print CharTwo.AffineGroup.TrivialRadical
#print axioms CharTwo.AffineGroup.TrivialRadical
#print CharTwo.AffineGroup.AlgebraAction
#print axioms CharTwo.AffineGroup.AlgebraAction
#print PhaseTwo.Manuscript.Evaluation
#print axioms PhaseTwo.Manuscript.Evaluation
#print CharTwo.Direct.AOver
#print axioms CharTwo.Direct.AOver
#print CharTwo.Direct.AAt
#print axioms CharTwo.Direct.AAt
#print CharTwo.Direct.Maps
#print axioms CharTwo.Direct.Maps
#print CharTwo.AffineGroup.FirstExt
#print axioms CharTwo.AffineGroup.FirstExt
#print CharTwo.AffineGroup.FirstExtq
#print axioms CharTwo.AffineGroup.FirstExtq
#print CharTwo.AffineGroup.Cone
#print axioms CharTwo.AffineGroup.Cone
#print CharTwo.AffineGroup.AlgebraAction.firstInvariants
#print axioms CharTwo.AffineGroup.AlgebraAction.firstInvariants
#print CharTwo.AffineGroup.AlgebraAction.lieInvariants
#print axioms CharTwo.AffineGroup.AlgebraAction.lieInvariants
#print CharTwo.AffineGroup.T
#print axioms CharTwo.AffineGroup.T
#print CharTwo.AffineGroup.Involutions
#print axioms CharTwo.AffineGroup.Involutions
#print CharTwo.Direct.Equivariance
#print axioms CharTwo.Direct.Equivariance
#print CharTwo.Direct.Natural
#print axioms CharTwo.Direct.Natural
#print CharTwo.AffineGroup.AlgebraAction.Over
#print axioms CharTwo.AffineGroup.AlgebraAction.Over
#print CharTwo.AffineGroup.AlgebraAction.Equivariant
#print axioms CharTwo.AffineGroup.AlgebraAction.Equivariant
#print CharTwo.AffineGroup.coneDegree
#print axioms CharTwo.AffineGroup.coneDegree
#print CharTwo.AffineGroup.F
#print axioms CharTwo.AffineGroup.F
#print CharTwo.AffineGroup.orderAt
#print axioms CharTwo.AffineGroup.orderAt
#print CharTwo.AffineGroup.OrderSum
#print axioms CharTwo.AffineGroup.OrderSum
#print CharTwo.AffineGroup.orderSummand
#print axioms CharTwo.AffineGroup.orderSummand
#print CharTwo.AffineGroup.orderRepresentative
#print axioms CharTwo.AffineGroup.orderRepresentative
#print CharTwo.Extension.ConstantRees.IsSplitting
#print axioms CharTwo.Extension.ConstantRees.IsSplitting
#print PhaseTwo.splitting
#print axioms PhaseTwo.splitting
#print CharTwo.AffineGroup.CentralIsogeny
#print axioms CharTwo.AffineGroup.CentralIsogeny
#print CharTwo.AffineGroup.Hom.pullExt
#print axioms CharTwo.AffineGroup.Hom.pullExt
#print CharTwo.AffineGroup.Hom.pullT
#print axioms CharTwo.AffineGroup.Hom.pullT
#print PhaseTwo.ABComplement.Geometric
#print axioms PhaseTwo.ABComplement.Geometric
#print PhaseTwo.ABComplement.SchemeComplement
#print axioms PhaseTwo.ABComplement.SchemeComplement
#print PhaseTwo.ABReview.IsCentralizer
#print axioms PhaseTwo.ABReview.IsCentralizer
#print PhaseTwo.Manuscript.LeviTests
#print axioms PhaseTwo.Manuscript.LeviTests
#print CharTwo.NormalGorensteinDomain
#print axioms CharTwo.NormalGorensteinDomain
#print CharTwo.Gorenstein
#print axioms CharTwo.Gorenstein
#print PhaseTwo.Clauses.TightRegular
#print axioms PhaseTwo.Clauses.TightRegular
#print PhaseTwo.Clauses.tightClosure
#print axioms PhaseTwo.Clauses.tightClosure
#print CharTwo.AffineGroup.relativeFrobenius
#print axioms CharTwo.AffineGroup.relativeFrobenius
#print PhaseTwo.Manuscript.Weights
#print axioms PhaseTwo.Manuscript.Weights
#print CharTwo.Direct.BOver
#print axioms CharTwo.Direct.BOver
#print CharTwo.Direct.BAt
#print axioms CharTwo.Direct.BAt
#print CharTwo.AffineGroup.Flag.Data.IndexConventions
#print axioms CharTwo.AffineGroup.Flag.Data.IndexConventions
#print CharTwo.AffineGroup.Flag.Data.N
#print axioms CharTwo.AffineGroup.Flag.Data.N
#print CharTwo.AffineGroup.Flag.Data.r
#print axioms CharTwo.AffineGroup.Flag.Data.r
#print CharTwo.AffineGroup.Flag.Data.D
#print axioms CharTwo.AffineGroup.Flag.Data.D
#print CharTwo.AffineGroup.Flag.Data.InverseScalar
#print axioms CharTwo.AffineGroup.Flag.Data.InverseScalar
#print CharTwo.AffineGroup.Flag.Data.UpperPresentation
#print axioms CharTwo.AffineGroup.Flag.Data.UpperPresentation
#print CharTwo.AffineGroup.Flag.Data.Λ
#print axioms CharTwo.AffineGroup.Flag.Data.Λ
#print CharTwo.AffineGroup.Flag.Data.HeightPresentation
#print axioms CharTwo.AffineGroup.Flag.Data.HeightPresentation
#print CharTwo.AffineGroup.Flag.Data.HeightSum
#print axioms CharTwo.AffineGroup.Flag.Data.HeightSum
#print CharTwo.AffineGroup.Flag.Data.SectionSum
#print axioms CharTwo.AffineGroup.Flag.Data.SectionSum
#print CharTwo.AffineGroup.Flag.Data.RationalInduction
#print axioms CharTwo.AffineGroup.Flag.Data.RationalInduction
#print CharTwo.AffineGroup.Flag.Data.nabla
#print axioms CharTwo.AffineGroup.Flag.Data.nabla
#print CharTwo.AffineGroup.Flag.Data.GoodFiltration
#print axioms CharTwo.AffineGroup.Flag.Data.GoodFiltration
#print CharTwo.AffineGroup.Flag.Data.GoodFiltration.Rational
#print axioms CharTwo.AffineGroup.Flag.Data.GoodFiltration.Rational
#print PhaseTwo.Rep.StrictToEnd
#print axioms PhaseTwo.Rep.StrictToEnd
#print LeviCheck.RationalRestriction
#print axioms LeviCheck.RationalRestriction
#print LeviCheck.RationalSub
#print axioms LeviCheck.RationalSub
#print LeviCheck.StrictStages
#print axioms LeviCheck.StrictStages
#print CharTwo.AffineGroup.Flag.Data.DegreePresentation
#print axioms CharTwo.AffineGroup.Flag.Data.DegreePresentation
#print CharTwo.AffineGroup.Flag.Data.charDegree
#print axioms CharTwo.AffineGroup.Flag.Data.charDegree
#print CharTwo.Formal.sum
#print axioms CharTwo.Formal.sum
#print CharTwo.AffineGroup.Flag.Data.extChar
#print axioms CharTwo.AffineGroup.Flag.Data.extChar
#print CharTwo.AffineGroup.Flag.Data.nablaChar
#print axioms CharTwo.AffineGroup.Flag.Data.nablaChar
#print CharTwo.Canonical.Graded.ModuleShift
#print axioms CharTwo.Canonical.Graded.ModuleShift
#print Rev59.Release.CanonicalPackage
#print axioms Rev59.Release.CanonicalPackage
#print PhaseTwo.ABCanonical.Classification
#print axioms PhaseTwo.ABCanonical.Classification
#print PhaseTwo.Manuscript.Closures
#print axioms PhaseTwo.Manuscript.Closures
#print PhaseTwo.OrbitClosures
#print axioms PhaseTwo.OrbitClosures
#print PhaseTwo.Orbit.groupClosures
#print axioms PhaseTwo.Orbit.groupClosures
#print PhaseTwo.Orbit.order
#print axioms PhaseTwo.Orbit.order
#print PhaseTwo.Orbit.initialMap
#print axioms PhaseTwo.Orbit.initialMap
#print PhaseTwo.Orbit.PairedAlgebras
#print axioms PhaseTwo.Orbit.PairedAlgebras
#print CharTwo.AffineGroup.AlgebraAction.schemeStabilizer
#print axioms CharTwo.AffineGroup.AlgebraAction.schemeStabilizer
#print CharTwo.AffineGroup.AlgebraAction.orbitDifferential
#print axioms CharTwo.AffineGroup.AlgebraAction.orbitDifferential
#print PhaseTwo.Manuscript.Descent
#print axioms PhaseTwo.Manuscript.Descent
#print PhaseTwo.Manuscript.restrictOrder
#print axioms PhaseTwo.Manuscript.restrictOrder
#print PhaseTwo.Orbit.orderAtOne
#print axioms PhaseTwo.Orbit.orderAtOne
#print PhaseTwo.Orbit.actualSymbols
#print axioms PhaseTwo.Orbit.actualSymbols
#print PhaseTwo.Orbit.InducedOrder
#print axioms PhaseTwo.Orbit.InducedOrder
#print PhaseTwo.Orbit.RestrictedSplitting
#print axioms PhaseTwo.Orbit.RestrictedSplitting
#print PhaseTwo.Spectrum.pairOf
#print axioms PhaseTwo.Spectrum.pairOf
#print PhaseTwo.Multiplicity.EqualAt
#print axioms PhaseTwo.Multiplicity.EqualAt
#print PhaseTwo.Multiplicity.reducedAt
#print axioms PhaseTwo.Multiplicity.reducedAt
#print CharTwo.AffineGroup.OrbitRank.tangentSpace
#print axioms CharTwo.AffineGroup.OrbitRank.tangentSpace
#print PhaseTwo.Multiplicity.multiplicity
#print axioms PhaseTwo.Multiplicity.multiplicity
#print PhaseTwo.Manuscript.AllLocal
#print axioms PhaseTwo.Manuscript.AllLocal
#print PhaseTwo.Manuscript.LocalComparison
#print axioms PhaseTwo.Manuscript.LocalComparison
#print PhaseTwo.Cone.Comparison
#print axioms PhaseTwo.Cone.Comparison
#print PhaseTwo.Multiplicity.IsLengthPolynomial
#print axioms PhaseTwo.Multiplicity.IsLengthPolynomial
#print PhaseTwo.Span.Vertex
#print axioms PhaseTwo.Span.Vertex
#print PhaseTwo.EtaleNeighborhood.SchemeProducts
#print axioms PhaseTwo.EtaleNeighborhood.SchemeProducts
#print PhaseTwo.EtaleNeighborhood.SchemeModelAt
#print axioms PhaseTwo.EtaleNeighborhood.SchemeModelAt
#print PhaseTwo.Interval.Matched
#print axioms PhaseTwo.Interval.Matched
#print PhaseTwo.EtaleNeighborhood.InvariantCharts
#print axioms PhaseTwo.EtaleNeighborhood.InvariantCharts
#print PhaseTwo.Orbit.lieAct
#print axioms PhaseTwo.Orbit.lieAct
#print PhaseTwo.Orbit.groupAction
#print axioms PhaseTwo.Orbit.groupAction
#print PhaseTwo.RestrictionSplitting
#print axioms PhaseTwo.RestrictionSplitting
#print PhaseTwo.Orbit.FaceConclusion
#print axioms PhaseTwo.Orbit.FaceConclusion
#print PhaseTwo.Orbit.RegularRing
#print axioms PhaseTwo.Orbit.RegularRing
#print CharTwo.Extension.FaceData.face
#print axioms CharTwo.Extension.FaceData.face
#print PhaseTwo.Orbit.Upper
#print axioms PhaseTwo.Orbit.Upper
#print PhaseTwo.Orbit.Rows
#print axioms PhaseTwo.Orbit.Rows
#print PhaseTwo.Rep.SchemeFaceCharacter
#print axioms PhaseTwo.Rep.SchemeFaceCharacter
#print CharTwo.Extension.FaceData.D_J
#print axioms CharTwo.Extension.FaceData.D_J
#print PhaseTwo.Orbit.Chain
#print axioms PhaseTwo.Orbit.Chain
#print CharTwo.AffineGroup.AlgebraAction.orbitAt
#print axioms CharTwo.AffineGroup.AlgebraAction.orbitAt
#print CharTwo.AffineGroup.rightInvariants
#print axioms CharTwo.AffineGroup.rightInvariants
#print PhaseTwo.Manuscript.Integration
#print axioms PhaseTwo.Manuscript.Integration
#print CharTwo.AstraSprint.Lines.Null
#print axioms CharTwo.AstraSprint.Lines.Null
#print PhaseTwo.Rep.IntegrationEquivariant
#print axioms PhaseTwo.Rep.IntegrationEquivariant
#print PhaseTwo.Rep.IntegratesGroups
#print axioms PhaseTwo.Rep.IntegratesGroups
#print PhaseTwo.Manuscript.Tests
#print axioms PhaseTwo.Manuscript.Tests
#print PhaseTwo.Rep.FunctionFieldMap
#print axioms PhaseTwo.Rep.FunctionFieldMap
#print CharTwo.AstraSprint.TheoremD.DenseConeOrbit
#print axioms CharTwo.AstraSprint.TheoremD.DenseConeOrbit
#print CharTwo.PhaseTwo.AC.TypeAC
#print axioms CharTwo.PhaseTwo.AC.TypeAC
#print PhaseTwo.DerivedCover.EtaleCover
#print axioms PhaseTwo.DerivedCover.EtaleCover
#print PhaseTwo.Commutator.group
#print axioms PhaseTwo.Commutator.group
#print PhaseTwo.DerivedCover.SchemeCover
#print axioms PhaseTwo.DerivedCover.SchemeCover
#print PhaseTwo.Etale.Certificate
#print axioms PhaseTwo.Etale.Certificate
#print PhaseTwo.DRefine.GoodAt
#print axioms PhaseTwo.DRefine.GoodAt
#print PhaseTwo.DRefine.coneAction
#print axioms PhaseTwo.DRefine.coneAction
#print PhaseTwo.DRefine.StableGood
#print axioms PhaseTwo.DRefine.StableGood
#print PhaseTwo.DRefine.Stable
#print axioms PhaseTwo.DRefine.Stable
#print CharTwo.ExtensionA204.ChowObstruction.AbstractVarietyIso
#print axioms CharTwo.ExtensionA204.ChowObstruction.AbstractVarietyIso
#print PhaseTwo.Manuscript.PairedTests
#print axioms PhaseTwo.Manuscript.PairedTests
#print PhaseTwo.Rep.OpenCell
#print axioms PhaseTwo.Rep.OpenCell
#print PhaseTwo.DLevi.NegatedRoots
#print axioms PhaseTwo.DLevi.NegatedRoots
#print PhaseTwo.Rep.OpenOrbitRational
#print axioms PhaseTwo.Rep.OpenOrbitRational
#print PhaseTwo.Rep.OpenExpIso
#print axioms PhaseTwo.Rep.OpenExpIso
#print CharTwo.AstraSprint.TheoremD.FixesKernelAt
#print axioms CharTwo.AstraSprint.TheoremD.FixesKernelAt
#print PhaseTwo.Manuscript.Refinements
#print axioms PhaseTwo.Manuscript.Refinements
#print PhaseTwo.DLine.FixesAt
#print axioms PhaseTwo.DLine.FixesAt
#print PhaseTwo.DRefine.orbitAction
#print axioms PhaseTwo.DRefine.orbitAction
#print PhaseTwo.Criteria.OrbitAbstract
#print axioms PhaseTwo.Criteria.OrbitAbstract
#print CharTwo.ExtensionA204.ChowObstruction.StableAbstractVarietyIso
#print axioms CharTwo.ExtensionA204.ChowObstruction.StableAbstractVarietyIso
#print PhaseTwo.Criteria.OrbitStable
#print axioms PhaseTwo.Criteria.OrbitStable
#print CharTwo.ExtensionA204.ChowObstruction.A1Contractible
#print axioms CharTwo.ExtensionA204.ChowObstruction.A1Contractible
#print PhaseTwo.Criteria.OrbitContract
#print axioms PhaseTwo.Criteria.OrbitContract
#print PhaseTwo.DerivedCover.Absolute
#print axioms PhaseTwo.DerivedCover.Absolute
#print PhaseTwo.DerivedCover.TypeACOnly
#print axioms PhaseTwo.DerivedCover.TypeACOnly
#print PhaseTwo.DerivedCover.GroundCover
#print axioms PhaseTwo.DerivedCover.GroundCover
#print PhaseTwo.DerivedCover.SimplyConnected
#print axioms PhaseTwo.DerivedCover.SimplyConnected
#print PhaseTwo.Criteria.after_exp
#print axioms PhaseTwo.Criteria.after_exp
#print PhaseTwo.Criteria.after_psi
#print axioms PhaseTwo.Criteria.after_psi
