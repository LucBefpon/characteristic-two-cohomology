import CharTwo.StrongFamily
import CharTwo.BarFiber

/-!
# Singularities of all scheme fibers over the parameter line

The algebra in each fiber is the tensor product with the residue
field of a prime of k[t]. The generic fiber uses localization of the
family. The other fibers use the two calculated specializations.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Vertex
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

open FRegular
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)


open Family

include d red in
theorem fiber_singularities (P : PrimeSpectrum (Polynomial K)) :
    Singularities (fiberAt G.tateRees P) := by
  have hrs := d.family_singularities red
  let := hrs.2.domain
  exact all_fibers (parameter_injective red) Singularities
    (fun e h => Singularities.of_equiv e.symm h)
    (fun M hM => hrs.localize M hM)
    (d.rational_singularities red) P

end
end CharTwo.AffineGroup.Flag.Data

#print axioms CharTwo.AffineGroup.Flag.Data.fiber_singularities
