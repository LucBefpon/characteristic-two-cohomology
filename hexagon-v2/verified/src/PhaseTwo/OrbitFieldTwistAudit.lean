import PhaseTwo.OrbitFieldTwistQuotient
import PhaseTwo.OrbitFieldTwist
import PhaseTwo.OrbitFieldTwistChange
import PhaseTwo.OrbitFieldTwistGeometric
import PhaseTwo.OrbitFieldTwistScalar
import PhaseTwo.OrbitFieldTwistExtension
import PhaseTwo.OrbitFieldTwistToForm
import PhaseTwo.OrbitFieldTwistTransitions
import PhaseTwo.OrbitFieldTwistDegree
import PhaseTwo.OrbitFieldTwistGraded
import PhaseTwo.OrbitFieldTwistOrder
import PhaseTwo.OrbitFieldTwistStrict
import PhaseTwo.OrbitFieldTwistNested
import PhaseTwo.OrbitFieldTwistGradedScalar
import PhaseTwo.OrbitFieldTwistTranslation
import PhaseTwo.OrbitFieldTwistTranslationEquiv
import PhaseTwo.OrbitFieldTwistRight
import PhaseTwo.OrbitFieldTwistRightRational
import PhaseTwo.OrbitFieldTwistRightBase
import PhaseTwo.OrbitFieldTwistRightAction
import PhaseTwo.OrbitFieldTwistRightScalar
import PhaseTwo.OrbitFieldTwistRightForm
import PhaseTwo.OrbitFieldTwistRightSquare

open PhaseTwo.OrbitField

#check @PhaseTwo.OrbitField.quotient_twist
#print axioms PhaseTwo.OrbitField.quotient_twist
#check @PhaseTwo.OrbitField.ConeForm.twist
#print axioms PhaseTwo.OrbitField.ConeForm.twist
#check @PhaseTwo.OrbitField.GroupForm.twist
#print axioms PhaseTwo.OrbitField.GroupForm.twist
#check @PhaseTwo.OrbitField.ConeForm.factor
#print axioms PhaseTwo.OrbitField.ConeForm.factor
#check @PhaseTwo.OrbitField.GroupForm.factor
#print axioms PhaseTwo.OrbitField.GroupForm.factor
#check @PhaseTwo.OrbitField.ConeForm.twist_ext
#print axioms PhaseTwo.OrbitField.ConeForm.twist_ext
#check @PhaseTwo.OrbitField.GroupForm.twist_ext
#print axioms PhaseTwo.OrbitField.GroupForm.twist_ext
#check @PhaseTwo.OrbitField.GroupForm.twist_tate
#print axioms PhaseTwo.OrbitField.GroupForm.twist_tate
#check @PhaseTwo.OrbitField.Forms.twist_rational
#print axioms PhaseTwo.OrbitField.Forms.twist_rational
#check @PhaseTwo.OrbitField.ConeForm.twist_unique
#print axioms PhaseTwo.OrbitField.ConeForm.twist_unique
#check @PhaseTwo.OrbitField.GroupForm.twist_unique
#print axioms PhaseTwo.OrbitField.GroupForm.twist_unique
#check @PhaseTwo.OrbitField.quotient_change
#print axioms PhaseTwo.OrbitField.quotient_change
#check @PhaseTwo.OrbitField.geometricCone
#print axioms PhaseTwo.OrbitField.geometricCone
#check @PhaseTwo.OrbitField.geometricGroup
#print axioms PhaseTwo.OrbitField.geometricGroup
#check @PhaseTwo.OrbitField.geometricCone_factor
#print axioms PhaseTwo.OrbitField.geometricCone_factor
#check @PhaseTwo.OrbitField.geometricGroup_factor
#print axioms PhaseTwo.OrbitField.geometricGroup_factor
#check @PhaseTwo.OrbitField.geometricCone_ext
#print axioms PhaseTwo.OrbitField.geometricCone_ext
#check @PhaseTwo.OrbitField.geometricGroup_tate
#print axioms PhaseTwo.OrbitField.geometricGroup_tate
#check @PhaseTwo.OrbitField.geometric_rational
#print axioms PhaseTwo.OrbitField.geometric_rational
#check @PhaseTwo.OrbitField.ConeForm.twist_scalar
#print axioms PhaseTwo.OrbitField.ConeForm.twist_scalar
#check @PhaseTwo.OrbitField.GroupForm.twist_scalar
#print axioms PhaseTwo.OrbitField.GroupForm.twist_scalar
#check @PhaseTwo.OrbitField.ConeForm.representation_scalar
#print axioms PhaseTwo.OrbitField.ConeForm.representation_scalar
#check @PhaseTwo.OrbitField.GroupForm.representation_scalar
#print axioms PhaseTwo.OrbitField.GroupForm.representation_scalar
#check @PhaseTwo.OrbitField.cone_presentation
#print axioms PhaseTwo.OrbitField.cone_presentation
#check @PhaseTwo.OrbitField.group_presentation
#print axioms PhaseTwo.OrbitField.group_presentation
#check @PhaseTwo.OrbitField.ConeForm.above
#print axioms PhaseTwo.OrbitField.ConeForm.above
#check @PhaseTwo.OrbitField.GroupForm.above
#print axioms PhaseTwo.OrbitField.GroupForm.above
#check @PhaseTwo.OrbitField.ConeForm.toForm
#print axioms PhaseTwo.OrbitField.ConeForm.toForm
#check @PhaseTwo.OrbitField.GroupForm.toForm
#print axioms PhaseTwo.OrbitField.GroupForm.toForm
#check @PhaseTwo.OrbitField.ConeForm.toForm_val
#print axioms PhaseTwo.OrbitField.ConeForm.toForm_val
#check @PhaseTwo.OrbitField.GroupForm.toForm_val
#print axioms PhaseTwo.OrbitField.GroupForm.toForm_val
#check @PhaseTwo.OrbitField.ConeForm.toForm_extends
#print axioms PhaseTwo.OrbitField.ConeForm.toForm_extends
#check @PhaseTwo.OrbitField.GroupForm.toForm_extends
#print axioms PhaseTwo.OrbitField.GroupForm.toForm_extends
#check @PhaseTwo.OrbitField.ConeForm.toForm_ext
#print axioms PhaseTwo.OrbitField.ConeForm.toForm_ext
#check @PhaseTwo.OrbitField.GroupForm.toForm_tate
#print axioms PhaseTwo.OrbitField.GroupForm.toForm_tate
#check @PhaseTwo.OrbitField.GroupForm.toForm_ext
#print axioms PhaseTwo.OrbitField.GroupForm.toForm_ext
#check @PhaseTwo.OrbitField.Forms.toForm_equiv
#print axioms PhaseTwo.OrbitField.Forms.toForm_equiv
#check @PhaseTwo.OrbitField.ConeForm.toForm_twist
#print axioms PhaseTwo.OrbitField.ConeForm.toForm_twist
#check @PhaseTwo.OrbitField.GroupForm.toForm_twist
#print axioms PhaseTwo.OrbitField.GroupForm.toForm_twist
#check @PhaseTwo.OrbitField.ConeForm.toForm_representation
#print axioms PhaseTwo.OrbitField.ConeForm.toForm_representation
#check @PhaseTwo.OrbitField.GroupForm.toForm_representation
#print axioms PhaseTwo.OrbitField.GroupForm.toForm_representation
#check @PhaseTwo.OrbitField.ConeForm.toForm_point
#print axioms PhaseTwo.OrbitField.ConeForm.toForm_point
#check @PhaseTwo.OrbitField.GroupForm.toForm_point
#print axioms PhaseTwo.OrbitField.GroupForm.toForm_point
#check @PhaseTwo.OrbitField.ConeForm.polynomial_toForm
#print axioms PhaseTwo.OrbitField.ConeForm.polynomial_toForm
#check @PhaseTwo.OrbitField.ConeForm.polynomial_toForm_iff
#print axioms PhaseTwo.OrbitField.ConeForm.polynomial_toForm_iff
#check @PhaseTwo.OrbitField.GroupForm.filtration_toForm
#print axioms PhaseTwo.OrbitField.GroupForm.filtration_toForm
#check @PhaseTwo.OrbitField.GroupForm.filtration_toForm_iff
#print axioms PhaseTwo.OrbitField.GroupForm.filtration_toForm_iff
#check @PhaseTwo.OrbitField.GroupForm.toGr
#print axioms PhaseTwo.OrbitField.GroupForm.toGr
#check @PhaseTwo.OrbitField.GroupForm.toGr_extends
#print axioms PhaseTwo.OrbitField.GroupForm.toGr_extends
#check @PhaseTwo.OrbitField.GroupForm.toGr_term
#print axioms PhaseTwo.OrbitField.GroupForm.toGr_term
#check @PhaseTwo.OrbitField.GroupForm.toGr_gr
#print axioms PhaseTwo.OrbitField.GroupForm.toGr_gr
#check @PhaseTwo.OrbitField.GroupForm.grade_toGr
#print axioms PhaseTwo.OrbitField.GroupForm.grade_toGr
#check @PhaseTwo.OrbitField.GroupForm.grade_toGr_iff
#print axioms PhaseTwo.OrbitField.GroupForm.grade_toGr_iff
#check @PhaseTwo.OrbitField.Forms.toForm_symbols
#print axioms PhaseTwo.OrbitField.Forms.toForm_symbols
#check @PhaseTwo.OrbitField.GroupForm.gradeRep
#print axioms PhaseTwo.OrbitField.GroupForm.gradeRep
#check @PhaseTwo.OrbitField.GroupForm.induced
#print axioms PhaseTwo.OrbitField.GroupForm.induced
#check @PhaseTwo.OrbitField.GroupForm.fromGr_equivariant
#print axioms PhaseTwo.OrbitField.GroupForm.fromGr_equivariant
#check @PhaseTwo.OrbitField.Forms.symbols_rational
#print axioms PhaseTwo.OrbitField.Forms.symbols_rational
#check @PhaseTwo.OrbitField.GroupForm.gradeTwist
#print axioms PhaseTwo.OrbitField.GroupForm.gradeTwist
#check @PhaseTwo.OrbitField.GroupForm.grade_factor
#print axioms PhaseTwo.OrbitField.GroupForm.grade_factor
#check @PhaseTwo.OrbitField.GroupForm.twist_gr
#print axioms PhaseTwo.OrbitField.GroupForm.twist_gr
#check @PhaseTwo.OrbitField.Forms.twist_symbols
#print axioms PhaseTwo.OrbitField.Forms.twist_symbols
#check @PhaseTwo.OrbitField.GroupForm.twist_order
#print axioms PhaseTwo.OrbitField.GroupForm.twist_order
#check @PhaseTwo.OrbitField.GroupForm.twist_term
#print axioms PhaseTwo.OrbitField.GroupForm.twist_term
#check @PhaseTwo.OrbitField.GroupForm.toGr_twist
#print axioms PhaseTwo.OrbitField.GroupForm.toGr_twist
#check @PhaseTwo.OrbitField.GroupForm.toGr_representation
#print axioms PhaseTwo.OrbitField.GroupForm.toGr_representation
#check @PhaseTwo.OrbitField.GroupForm.twist_grade
#print axioms PhaseTwo.OrbitField.GroupForm.twist_grade
#check @PhaseTwo.OrbitField.Forms.twist_polynomial
#print axioms PhaseTwo.OrbitField.Forms.twist_polynomial
#check @PhaseTwo.OrbitField.ConeForm.twist_polynomial
#print axioms PhaseTwo.OrbitField.ConeForm.twist_polynomial
#check @PhaseTwo.OrbitField.Forms.coneRes_twist
#print axioms PhaseTwo.OrbitField.Forms.coneRes_twist
#check @PhaseTwo.OrbitField.Forms.groupRes_twist
#print axioms PhaseTwo.OrbitField.Forms.groupRes_twist
#check @PhaseTwo.OrbitField.Forms.grRes_twist
#print axioms PhaseTwo.OrbitField.Forms.grRes_twist
#check @PhaseTwo.OrbitField.Forms.coneRes_toForm
#print axioms PhaseTwo.OrbitField.Forms.coneRes_toForm
#check @PhaseTwo.OrbitField.Forms.groupRes_toForm
#print axioms PhaseTwo.OrbitField.Forms.groupRes_toForm
#check @PhaseTwo.OrbitField.Forms.grRes_toGr
#print axioms PhaseTwo.OrbitField.Forms.grRes_toGr
#check @PhaseTwo.OrbitField.ordinaryGrade
#print axioms PhaseTwo.OrbitField.ordinaryGrade
#check @PhaseTwo.OrbitField.ordinaryGrade_induced
#print axioms PhaseTwo.OrbitField.ordinaryGrade_induced
#check @PhaseTwo.OrbitField.geometricGrade
#print axioms PhaseTwo.OrbitField.geometricGrade
#check @PhaseTwo.OrbitField.geometricGrade_factor
#print axioms PhaseTwo.OrbitField.geometricGrade_factor
#check @PhaseTwo.OrbitField.geometricGrade_gr
#print axioms PhaseTwo.OrbitField.geometricGrade_gr
#check @PhaseTwo.OrbitField.geometric_symbols
#print axioms PhaseTwo.OrbitField.geometric_symbols
#check @PhaseTwo.OrbitField.GroupForm.gradeTwist_scalar
#print axioms PhaseTwo.OrbitField.GroupForm.gradeTwist_scalar
#check @PhaseTwo.OrbitField.GroupForm.gradeRep_scalar
#print axioms PhaseTwo.OrbitField.GroupForm.gradeRep_scalar
#check @PhaseTwo.OrbitField.GroupForm.grade_base
#print axioms PhaseTwo.OrbitField.GroupForm.grade_base
#check @PhaseTwo.OrbitField.translation_tensor
#print axioms PhaseTwo.OrbitField.translation_tensor
#check @PhaseTwo.OrbitField.right_stable
#print axioms PhaseTwo.OrbitField.right_stable
#check @PhaseTwo.OrbitField.translation_exists
#print axioms PhaseTwo.OrbitField.translation_exists
#check @PhaseTwo.OrbitField.translation
#print axioms PhaseTwo.OrbitField.translation
#check @PhaseTwo.OrbitField.translation_inclusion
#print axioms PhaseTwo.OrbitField.translation_inclusion
#check @PhaseTwo.OrbitField.regular_over
#print axioms PhaseTwo.OrbitField.regular_over
#check @PhaseTwo.OrbitField.translation_equiv
#print axioms PhaseTwo.OrbitField.translation_equiv
#check @PhaseTwo.OrbitField.orbitTranslation
#print axioms PhaseTwo.OrbitField.orbitTranslation
#check @PhaseTwo.OrbitField.ConeForm.at_mark
#print axioms PhaseTwo.OrbitField.ConeForm.at_mark
#check @PhaseTwo.OrbitField.GroupForm.at_mark
#print axioms PhaseTwo.OrbitField.GroupForm.at_mark
#check @PhaseTwo.OrbitField.ConeForm.ring_at_mark
#print axioms PhaseTwo.OrbitField.ConeForm.ring_at_mark
#check @PhaseTwo.OrbitField.GroupForm.ring_at_mark
#print axioms PhaseTwo.OrbitField.GroupForm.ring_at_mark
#check @PhaseTwo.OrbitField.ConeForm.rightEquiv
#print axioms PhaseTwo.OrbitField.ConeForm.rightEquiv
#check @PhaseTwo.OrbitField.GroupForm.rightEquiv
#print axioms PhaseTwo.OrbitField.GroupForm.rightEquiv
#check @PhaseTwo.OrbitField.ConeForm.right_pull
#print axioms PhaseTwo.OrbitField.ConeForm.right_pull
#check @PhaseTwo.OrbitField.GroupForm.right_pull
#print axioms PhaseTwo.OrbitField.GroupForm.right_pull
#check @PhaseTwo.OrbitField.ConeForm.right_rational
#print axioms PhaseTwo.OrbitField.ConeForm.right_rational
#check @PhaseTwo.OrbitField.GroupForm.right_rational
#print axioms PhaseTwo.OrbitField.GroupForm.right_rational
#check @PhaseTwo.OrbitField.Forms.right_rational
#print axioms PhaseTwo.OrbitField.Forms.right_rational
#check @PhaseTwo.OrbitField.Forms.rational_transport
#print axioms PhaseTwo.OrbitField.Forms.rational_transport
#check @PhaseTwo.OrbitField.rightScalar
#print axioms PhaseTwo.OrbitField.rightScalar
#check @PhaseTwo.OrbitField.rightScalar_extends
#print axioms PhaseTwo.OrbitField.rightScalar_extends
#check @PhaseTwo.OrbitField.rightPoints
#print axioms PhaseTwo.OrbitField.rightPoints
#check @PhaseTwo.OrbitField.right_mem_base
#print axioms PhaseTwo.OrbitField.right_mem_base
#check @PhaseTwo.OrbitField.right_part_base
#print axioms PhaseTwo.OrbitField.right_part_base
#check @PhaseTwo.OrbitField.rightBase
#print axioms PhaseTwo.OrbitField.rightBase
#check @PhaseTwo.OrbitField.rightBase_extends
#print axioms PhaseTwo.OrbitField.rightBase_extends
#check @PhaseTwo.OrbitField.regular_change
#print axioms PhaseTwo.OrbitField.regular_change
#check @PhaseTwo.OrbitField.translation_change
#print axioms PhaseTwo.OrbitField.translation_change
#check @PhaseTwo.OrbitField.orbit_scalar_ideal
#print axioms PhaseTwo.OrbitField.orbit_scalar_ideal
#check @PhaseTwo.OrbitField.orbitBase
#print axioms PhaseTwo.OrbitField.orbitBase
#check @PhaseTwo.OrbitField.orbitBase_extends
#print axioms PhaseTwo.OrbitField.orbitBase_extends
#check @PhaseTwo.OrbitField.orbitBase_pull
#print axioms PhaseTwo.OrbitField.orbitBase_pull
#check @PhaseTwo.OrbitField.orbitTranslation_change
#print axioms PhaseTwo.OrbitField.orbitTranslation_change
#check @PhaseTwo.OrbitField.orbitTranslation_point
#print axioms PhaseTwo.OrbitField.orbitTranslation_point
#check @PhaseTwo.OrbitField.coneRightBase
#print axioms PhaseTwo.OrbitField.coneRightBase
#check @PhaseTwo.OrbitField.groupRightBase
#print axioms PhaseTwo.OrbitField.groupRightBase
#check @PhaseTwo.OrbitField.coneRightBase_extends
#print axioms PhaseTwo.OrbitField.coneRightBase_extends
#check @PhaseTwo.OrbitField.groupRightBase_extends
#print axioms PhaseTwo.OrbitField.groupRightBase_extends
#check @PhaseTwo.OrbitField.ConeForm.right_base
#print axioms PhaseTwo.OrbitField.ConeForm.right_base
#check @PhaseTwo.OrbitField.GroupForm.right_base
#print axioms PhaseTwo.OrbitField.GroupForm.right_base
#check @PhaseTwo.OrbitField.ConeForm.right_square
#print axioms PhaseTwo.OrbitField.ConeForm.right_square
#check @PhaseTwo.OrbitField.GroupForm.right_square
#print axioms PhaseTwo.OrbitField.GroupForm.right_square
