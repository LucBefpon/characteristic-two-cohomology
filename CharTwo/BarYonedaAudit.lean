import CharTwo.BarYoneda
import CharTwo.BarHeightRational

open CharTwo.Bar.Yoneda CharTwo.Bar.Yoneda.Extension CharTwo.AffineGroup

#print axioms Seq.classification
#print axioms Seq.realize
#print axioms Seq.same_rep
#print axioms same_iff_value
#print axioms equiv
#print axioms equiv_multiply
#print axioms equiv_plus
#print axioms value_identity
#print axioms value_scalar_pushout
#print axioms Total.sum_incl
#print axioms Total.incl_coeff
#print axioms Total.incl_other
#print axioms Total.incl_splice
#print axioms Total.incl_baer
#print axioms Obj.rational
#print axioms Obj.morphism
#print axioms Short.rational_maps
#print axioms Short.rational_exact
#print axioms yonedaBar
#print axioms yonedaDegree
#print axioms yoneda_projection
#print axioms yoneda_multiply
#print axioms yoneda_splice
#print axioms yoneda_baer
#print axioms yoneda_derived_cycle
#print axioms Hom.pullYoneda_sequence
#print axioms Hom.pullYoneda_natural
#print axioms Flag.Data.HeightIso.rational
#check yonedaBar
#check yoneda_multiply
#check yoneda_splice
#check yoneda_baer
#check Hom.pullYoneda_sequence
