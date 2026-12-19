import CharTwo.JointGeometry
import CharTwo.HaarSpec
import CharTwo.LocalShortAudit

/-! # Audit of the principal minors and joint comparison -/
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Data.RootGroups

#print axioms Fiber.integral_power
#print axioms Minor.root
#print axioms RootSpaces.dyadic
#print axioms RootSpaces.saturate
#print axioms Signed.determinant_pos
#print axioms Signed.reduce
#print axioms RootSpaces.minor_form
#print axioms RootSpaces.realize
#print axioms RootSpaces.sections
#print axioms RootRank.spaces
#print axioms RootRank.sections
#print axioms OrdinaryData.dimension_of_roots
#print axioms OrdinaryData.pairing_of_roots
#print axioms OrdinaryData.comparison_of_roots
#print axioms CorootBasis.joint
#print axioms RootRank.joint_geometry
#print axioms joint_of_geometry
