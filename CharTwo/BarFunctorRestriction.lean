import CharTwo.BarFunctorInvariants
import CharTwo.LocalScalarCone
import CharTwo.ScalarInvolution

/-!
# Extension of the invariant algebras by their fixed-function equations

For a smooth finite type group the only extra hypothesis is the
reducedness of the extended reduced locus in question. Neither
evaluation isomorphism enters the argument.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] [CharP L 2] (s : G.Smooth)

section
variable [IsReduced (L ⊗[K] G.Cone)]

def coneFirstMap : (G.coneAction s).firstInvariants →+*
    ((G.extendField L).coneAction (s.extendField L)).firstInvariants :=
  firstMap (G.scalarCone_extends L s) _ _ (fun _ _ _ _ _ => G.scalarCone_point L s)

theorem coneFirstMap_val (x : (G.coneAction s).firstInvariants) :
    (coneFirstMap G L s x).val = G.scalarCone L s x.val := rfl

theorem coneFirst_extends : Scalar.Extends K L (coneFirstMap G L s) :=
  first_extends (G.scalarCone_extends L s) _ _ (fun _ _ _ _ _ => G.scalarCone_point L s)

end

section
variable [IsReduced (L ⊗[K] G.Involutions)]

def involutionFirstMap : (G.involutionAction s).firstInvariants →+*
    ((G.extendField L).involutionAction (s.extendField L)).firstInvariants :=
  firstMap (G.scalarI_extends L) _ _ (G.scalarI_point L s)

theorem involutionFirstMap_val (x : (G.involutionAction s).firstInvariants) :
    (involutionFirstMap G L s x).val = G.scalarI L x.val := rfl

theorem involutionFirst_extends : Scalar.Extends K L (involutionFirstMap G L s) :=
  first_extends (G.scalarI_extends L) _ _ (G.scalarI_point L s)

end

end
end CharTwo.BarFunctor
