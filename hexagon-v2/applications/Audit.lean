import GeometricApplications
import Lean

/-!
# Lean's transitive axiom sets

The audit runs outside the proof modules. Select kernel constants by
their defining modules. This includes generated declarations and private
names and also counts modules with no logical declarations.
-/
open Lean Elab Command

private def encodeField (n : Name) : String :=
  (((n.toString.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := #[`JointEightDense, `JointEightOrbits, `Applications, `EveCommonTransport, `EveCommonMarks, `EveCommon, `EvePicard, `EvePicardWeight, `EvePicardMarked, `EveSpinWedge, `EveSpinReduction, `EveSpinReference, `EveSpinRank, `EveSpinLift, `EveSpinWeights, `EveSpinRoots, `EveSpinChamber, `EveSpinSigns, `EveSpinOpen, `EveSpinMoving, `EveSpinLayers, `EveSpinCascade, `EveSpinBlades, `EveSpinNormalize, `EveSpinMatch, `EveSpinOrbit, `EveSpinWitness, `EveSpinSigned, `EveSpinOrientation, `EveSpinParity, `EveSpinFamilies, `EveSpinOpposite, `EveSpinPath, `EveSpinReflect, `EveSpinLong, `EveSpinShort, `EveSpinProduct, `EveSpinLevi, `EveSpinChoice, `EveSpinCount, `EveSpinDimension, `EveSpinSupport, `EveSpinFixed, `EveSpinCriterion, `EveSpinExact, `EveSpinCoordinates, `EveSpinVectorSigned, `EveSpinReverse, `EveSpinVector, `EveSpinDisplaced, `EveSpinIndependence, `EveSpinConclusion, `EveSpinIntersection, `EveCartierFrame, `EveCartierCompare, `EveCartierSymbol, `EveCartierField, `EveCartierVolume, `EveCartierSource, `EveCartierDegree, `EveCartierOpen, `EveCartierProjection, `EveCartierDescent, `EveCartierLocal, `EveCartierOrbit, `EveCartierTransport, `EveCartierDivisor, `EveCartierQuotient, `EveCartierGauss, `EveCartierLowest, `EveCartierIdentity, `EveCartierBase, `EveCartierFormula, `EveCartierDense, `EveCartierResult, `EveCartierSheaf, `EveCartierCoefficient, `EveCartierExact, `EveCartierPolynomial, `EveAffineCharts, `EveAffineProbe, `EveAffineRealize, `EveAffineProduct, `EveAffineEquivariance, `EveAffineTests, `EveAffineBased, `EveAffineImage, `EveAffineStalk, `EveAffineGlobal, `EveAffineCriterion, `EveAffineUniversal, `EveAffineQuotient, `EveAffineTransfer, `EvePairFlat, `EvePairBaseChange, `EvePairCover, `EvePairUniversal, `EvePairTopology, `EvePairFibres, `EvePairGlue, `EvePairCoordinate, `EvePairDescent, `EvePairCriterion, `EvePairSpecialize, `EvePairFactor, `EvePairMarked, `EvePairExtension, `EvePairOrbit, `EvePairPullback, `EvePairAll, `GeometricApplications]
  let allowed := #[``propext,``Classical.choice,``Quot.sound]
  let output ← IO.getStdout
  let mut count := 0
  let mut theorems := 0
  let mut modules := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless roots.contains m.getRoot do continue
    modules := modules + 1
    let mut rows := s!"M\t{m}\n"
    for ci in data.constants do
      let n := ci.name
      if ci.isAxiom then throwError "Project axiom {m} / {n}"
      let axioms ← collectAxioms n
      unless axioms.all allowed.contains do
        throwError "Unapproved axioms for {m} / {n} were {axioms}"
      count := count + 1
      if ci.isTheorem then theorems := theorems + 1
      let text := String.intercalate "," (axioms.toList.map toString)
      rows := rows ++ s!"C\t{m}\t{ci.isTheorem}\t{ci.isUnsafe}\t{ci.isPartial}\t{encodeField n}\t{text}\n"
    output.putStr rows
  if theorems == 0 then throwError "Empty audit"
  output.putStrLn s!"PASS\t{modules}\t{count}\t{theorems}"
