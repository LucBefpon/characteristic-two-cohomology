import Frontier.LiftSolution
import CharTwo.ComparisonAudit
import CharTwo.BarGroupResolution
import CharTwo.EvaluationMaps
import CharTwo.Squares
import CharTwo.SymbolArcComparison
import CharTwo.Vertex
import CharTwo.TargetsAudit
import CharTwo.SymbolSqueeze
import CharTwo.SymbolOrdinary
import CharTwo.SymbolActionGrading
import CharTwo.LocalSecond
import CharTwo.BarAudit
import CharTwo.LocalAudit
import CharTwo.OrbitAudit
import CharTwo.CascadeAudit
import CharTwo.LocalRootsAudit
import CharTwo.LocalHighest
import CharTwo.LocalNilOrbit
import CharTwo.LocalRootSeries
import CharTwo.SymbolPathSubgroup
import CharTwo.VertexKoszulResidue
import CharTwo.JointAudit
import CharTwo.LocalChartAudit
import CharTwo.LocalLevi
import CharTwo.SymbolRootRank
import CharTwo.VertexFCellLinear
import CharTwo.RankAudit
import CharTwo.LocalLongAudit
import CharTwo.LocalShortPrimitive
import CharTwo.SymbolRootLines
import CharTwo.VertexGallery
import CharTwo.SectionAudit
import CharTwo.LocalCascadeMap
import CharTwo.SymbolExtremeOrbit
import CharTwo.IntegralRay
import CharTwo.LocalInductionAudit
import CharTwo.LocalPointGroup
import CharTwo.LocalSmoothUniversal
import CharTwo.MiddleShift
import CharTwo.SymbolConePoints
import CharTwo.SymbolOrbitRank
import CharTwo.VertexHaar
import CharTwo.MiddleAudit
import CharTwo.LocalRadicalReduction
import CharTwo.SymbolOrbitCone
import CharTwo.SymbolSubgroupFamilies
import CharTwo.VertexTorusRelations
import CharTwo.PerpAudit
import CharTwo.LocalHullAudit
import CharTwo.LocalLeviSwitch
import CharTwo.SymbolJetDensity
import CharTwo.VertexTorusCriteria
import CharTwo.LocalLeviAudit
import CharTwo.PerpComparison
import CharTwo.FlagComparison
import CharTwo.LocalTorusDecomposeAudit
import CharTwo.LocalTorusOppositeAudit
import CharTwo.FlagAudit
import CharTwo.FieldsAudit
import CharTwo.DerivedAudit
import CharTwo.BarFinalAudit
import CharTwo.LocalScalarConeAudit
import CharTwo.BarYonedaAudit
import CharTwo.ScalarAudit
import CharTwo.SymbolIndexReductive
import CharTwo.SymbolIndexChoices
import CharTwo.SymbolIndexFlags
import CharTwo.SymbolIndexInduced
import CharTwo.SymbolIndexSimple
import CharTwo.DescentSmooth
import CharTwo.DescentReductive
import CharTwo.BarScalarRationalAudit
import CharTwo.SymbolIndexAudit
import CharTwo.SymbolCanonicalAudit
import CharTwo.SymbolCanonicalTotal
import CharTwo.VertexSchemeB
import CharTwo.Manuscript
import CharTwo.VertexRadicalFixed
import CharTwo.BarAlternateAudit
import CharTwo.SymbolSchemeAudit
import CharTwo.SymbolAdjunctionAudit
import CharTwo.FunctorTheorems
import CharTwo.CharacterSeries
import CharTwo.SchemeDegrees
import CharTwo.SchemeEvaluation
import CharTwo.Interpretations
import CharTwo.VertexMatrixCone
import CharTwo.BarFunctorAudit
import CharTwo.BarFunctorVerify
import CharTwo.BarFiniteYonedaAudit
import CharTwo.VertexSmooth
import CharTwo.VertexSymmetric
import CharTwo.VertexDirect
import CharTwo.SymbolSLAudit
import CharTwo.SymbolPGLAudit
import CharTwo.VertexStage
import CharTwo.BarGradedAudit
import CharTwo.TowerCompatibility
import CharTwo.DirectStatements
import CharTwo.VertexOrbit
import CharTwo.StrongTheorem
import CharTwo.SymbolPairAudit
import CharTwo.BarNerveAudit
import CharTwo.SymbolBiOrderGood
import CharTwo.SymbolBiOrderAudit
import CharTwo.VertexDualityComparison
import CharTwo.BarJacobson
import CharTwo.BarStabilizer
import CharTwo.SymbolOrbitRanksAudit
import CharTwo.SymbolParityAudit
import CharTwo.VertexOrbitOpen
import CharTwo.CentralAudit
import CharTwo.ExampleGL2Audit
import CharTwo.ExampleCoupledAudit
import CharTwo.ExampleSL3Audit
import CharTwo.DegreeTableAudit
import CharTwo.ExampleSp4Audit
import CharTwo.HighestAudit
import CharTwo.FamilyFieldsAudit
import CharTwo.ExampleG2SL4Audit
import CharTwo.ExampleSpinAudit
import CharTwo.Examples
import CharTwo.Consequences

/-! Integrated verification entry point. See STATUS.md for the scope of each result. -/
#print axioms Frontier.Lift.comparison
#print axioms CharTwo.AffineGroup.Reductive.normal
#print axioms CharTwo.AffineGroup.Smooth.tensor_reduced
#print axioms CharTwo.AffineGroup.Smooth.squares_iff
#print axioms CharTwo.AffineGroup.Hom.evalH_natural
#print axioms CharTwo.AffineGroup.Hom.evalT_natural
#print axioms CharTwo.AffineGroup.first_injective_resolution
#print axioms CharTwo.AffineGroup.Hom.pullH_iff
#print axioms CharTwo.AffineGroup.inversion_d
#print axioms CharTwo.AffineGroup.SymbolIso.natural
#print axioms CharTwo.Vertex.vertex_and_detection
#print axioms CharTwo.AffineGroup.Arc.symbolIsoOfTower
#print axioms CharTwo.AffineGroup.BigCell.Ordinary.detect
#print axioms CharTwo.Local.Pairs.Model.equiv
#print axioms CharTwo.Vertex.detection_by_filtered_socle
#print axioms CharTwo.root_data_existence
#print axioms CharTwo.theoremA
#print axioms CharTwo.theoremB
#print axioms CharTwo.verified
#print axioms CharTwo.theoremAFields
#print axioms CharTwo.verifiedWithFields
#print axioms CharTwo.theoremAOnExt
#print axioms CharTwo.theoremBOnExt
#print axioms CharTwo.gradedConsequences
#print axioms CharTwo.scalarCompatibility
#print axioms CharTwo.manuscript
#print axioms CharTwo.theoremAOnSchemes
#print axioms CharTwo.theoremBOnSchemePairs
#print axioms CharTwo.formalCharacters
#print axioms CharTwo.representedStatements
#print axioms CharTwo.inducedSections
#print axioms CharTwo.verifiedStatements
#print axioms CharTwo.directStatements
#print axioms CharTwo.propositionDegrees
#print axioms CharTwo.corollaryParity
#print axioms CharTwo.centralDescent
#print axioms CharTwo.highestTheorem
#print axioms CharTwo.familyFieldsTheorem
#print axioms CharTwo.Sp4.propositionSp4_anyField
#print axioms CharTwo.Sp4.propositionSp4
#print axioms CharTwo.G2SL4.exampleChangeType_anyField
#print axioms CharTwo.G2SL4.exampleChangeType
#print axioms CharTwo.Spin.exampleSpin_cocycles
#print axioms CharTwo.Spin.exampleSpin_minuscule_e7
#print axioms CharTwo.Spin.exampleSpin
#print axioms CharTwo.examples
#print axioms CharTwo.consequences
