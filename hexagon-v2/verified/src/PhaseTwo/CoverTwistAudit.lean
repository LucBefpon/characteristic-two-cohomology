import PhaseTwo.CoverTwistDef
import PhaseTwo.CoverTwistScalar
import PhaseTwo.CoverTwistTransport
import PhaseTwo.CoverTwistFunctor
import PhaseTwo.CoverTwistMaps
import PhaseTwo.CoverTwistIsogeny
import PhaseTwo.CoverTwistGeometry
import PhaseTwo.CoverTwistReductive
import PhaseTwo.CoverTwistSimple
import PhaseTwo.CoverTwistBase
import PhaseTwo.CoverTwistCompose
import PhaseTwo.CoverTwistLift

open PhaseTwo.CoverTwist

#check @PhaseTwo.CoverTwist.Lift
#print axioms PhaseTwo.CoverTwist.Lift
#check @PhaseTwo.CoverTwist.UniqueCover
#print axioms PhaseTwo.CoverTwist.UniqueCover
#check @PhaseTwo.CoverTwist.Semi
#print axioms PhaseTwo.CoverTwist.Semi
#check @PhaseTwo.CoverTwist.Semi.symm
#print axioms PhaseTwo.CoverTwist.Semi.symm
#check @PhaseTwo.CoverTwist.Semi.map
#print axioms PhaseTwo.CoverTwist.Semi.map
#check @PhaseTwo.CoverTwist.Semi.map_apply
#print axioms PhaseTwo.CoverTwist.Semi.map_apply
#check @PhaseTwo.CoverTwist.Semi.inverse_map
#print axioms PhaseTwo.CoverTwist.Semi.inverse_map
#check @PhaseTwo.CoverTwist.Semi.map_inverse
#print axioms PhaseTwo.CoverTwist.Semi.map_inverse
#check @PhaseTwo.CoverTwist.Turn
#print axioms PhaseTwo.CoverTwist.Turn
#check @PhaseTwo.CoverTwist.Turn.ring
#print axioms PhaseTwo.CoverTwist.Turn.ring
#check @PhaseTwo.CoverTwist.Turn.algebra
#print axioms PhaseTwo.CoverTwist.Turn.algebra
#check @PhaseTwo.CoverTwist.Turn.field
#print axioms PhaseTwo.CoverTwist.Turn.field
#check @PhaseTwo.CoverTwist.Turn.closed
#print axioms PhaseTwo.CoverTwist.Turn.closed
#check @PhaseTwo.CoverTwist.Turn.val
#print axioms PhaseTwo.CoverTwist.Turn.val
#check @PhaseTwo.CoverTwist.Turn.semi
#print axioms PhaseTwo.CoverTwist.Turn.semi
#check @PhaseTwo.CoverTwist.Turn.reverse
#print axioms PhaseTwo.CoverTwist.Turn.reverse
#check @PhaseTwo.CoverTwist.Turn.map
#print axioms PhaseTwo.CoverTwist.Turn.map
#check @PhaseTwo.CoverTwist.Turn.map_apply
#print axioms PhaseTwo.CoverTwist.Turn.map_apply
#check @PhaseTwo.CoverTwist.Transport
#print axioms PhaseTwo.CoverTwist.Transport
#check @PhaseTwo.CoverTwist.Transport.points
#print axioms PhaseTwo.CoverTwist.Transport.points
#check @PhaseTwo.CoverTwist.Transport.eval
#print axioms PhaseTwo.CoverTwist.Transport.eval
#check @PhaseTwo.CoverTwist.Transport.symm
#print axioms PhaseTwo.CoverTwist.Transport.symm
#check @PhaseTwo.CoverTwist.Transport.symm_points
#print axioms PhaseTwo.CoverTwist.Transport.symm_points
#check @PhaseTwo.CoverTwist.Transport.counit
#print axioms PhaseTwo.CoverTwist.Transport.counit
#check @PhaseTwo.CoverTwist.Transport.map_generic
#print axioms PhaseTwo.CoverTwist.Transport.map_generic
#check @PhaseTwo.CoverTwist.Turn.finite_type
#print axioms PhaseTwo.CoverTwist.Turn.finite_type
#check @PhaseTwo.CoverTwist.Turn.functor
#print axioms PhaseTwo.CoverTwist.Turn.functor
#check @PhaseTwo.CoverTwist.Turn.chart
#print axioms PhaseTwo.CoverTwist.Turn.chart
#check @PhaseTwo.CoverTwist.Turn.coordinates
#print axioms PhaseTwo.CoverTwist.Turn.coordinates
#check @PhaseTwo.CoverTwist.Turn.groupScheme
#print axioms PhaseTwo.CoverTwist.Turn.groupScheme
#check @PhaseTwo.CoverTwist.Turn.underlying
#print axioms PhaseTwo.CoverTwist.Turn.underlying
#check @PhaseTwo.CoverTwist.Turn.transport
#print axioms PhaseTwo.CoverTwist.Turn.transport
#check @PhaseTwo.CoverTwist.Transport.map_point_aux
#print axioms PhaseTwo.CoverTwist.Transport.map_point_aux
#check @PhaseTwo.CoverTwist.Transport.map
#print axioms PhaseTwo.CoverTwist.Transport.map
#check @PhaseTwo.CoverTwist.Transport.map_pull
#print axioms PhaseTwo.CoverTwist.Transport.map_pull
#check @PhaseTwo.CoverTwist.Transport.map_point
#print axioms PhaseTwo.CoverTwist.Transport.map_point
#check @PhaseTwo.CoverTwist.Transport.central
#print axioms PhaseTwo.CoverTwist.Transport.central
#check @PhaseTwo.CoverTwist.baseEquiv
#print axioms PhaseTwo.CoverTwist.baseEquiv
#check @PhaseTwo.CoverTwist.Transport.isogeny
#print axioms PhaseTwo.CoverTwist.Transport.isogeny
#check @PhaseTwo.CoverTwist.Transport.smooth
#print axioms PhaseTwo.CoverTwist.Transport.smooth
#check @PhaseTwo.CoverTwist.Transport.closed
#print axioms PhaseTwo.CoverTwist.Transport.closed
#check @PhaseTwo.CoverTwist.Transport.connected
#print axioms PhaseTwo.CoverTwist.Transport.connected
#check @PhaseTwo.CoverTwist.Transport.reductive
#print axioms PhaseTwo.CoverTwist.Transport.reductive
#check @PhaseTwo.CoverTwist.Transport.reflect_iso
#print axioms PhaseTwo.CoverTwist.Transport.reflect_iso
#check @PhaseTwo.CoverTwist.Transport.simply
#print axioms PhaseTwo.CoverTwist.Transport.simply
#check @PhaseTwo.CoverTwist.Transport.cover
#print axioms PhaseTwo.CoverTwist.Transport.cover
#check @PhaseTwo.CoverTwist.Semi.forget
#print axioms PhaseTwo.CoverTwist.Semi.forget
#check @PhaseTwo.CoverTwist.coefficients
#print axioms PhaseTwo.CoverTwist.coefficients
#check @PhaseTwo.CoverTwist.coefficients_apply
#print axioms PhaseTwo.CoverTwist.coefficients_apply
#check @PhaseTwo.CoverTwist.coefficients_base
#print axioms PhaseTwo.CoverTwist.coefficients_base
#check @PhaseTwo.CoverTwist.coefficients_semi
#print axioms PhaseTwo.CoverTwist.coefficients_semi
#check @PhaseTwo.CoverTwist.coefficients_points
#print axioms PhaseTwo.CoverTwist.coefficients_points
#check @PhaseTwo.CoverTwist.baseAction
#print axioms PhaseTwo.CoverTwist.baseAction
#check @PhaseTwo.CoverTwist.Transport.change_scalar
#print axioms PhaseTwo.CoverTwist.Transport.change_scalar
#check @PhaseTwo.CoverTwist.Transport.change
#print axioms PhaseTwo.CoverTwist.Transport.change
#check @PhaseTwo.CoverTwist.Transport.toLift
#print axioms PhaseTwo.CoverTwist.Transport.toLift
#check @PhaseTwo.CoverTwist.exists_transport
#print axioms PhaseTwo.CoverTwist.exists_transport
#check @PhaseTwo.CoverTwist.exists_lift
#print axioms PhaseTwo.CoverTwist.exists_lift
