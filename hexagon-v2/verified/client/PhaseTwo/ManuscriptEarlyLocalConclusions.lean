import PhaseTwo.ManuscriptEarlyLocalModelAt
import PhaseTwo.ManuscriptEarlyLocalDimension

/-! # All three pointed étale models and the statement about the local cohomology ring -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Slice
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep Germ Stabilization CharTwo.Local.Pairs MvPolynomial

variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
  [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {y : G.lie}
  {hy : G.rsq y = 0} {P : Law K W J}

open PhaseTwo.Chart
variable [IsAlgClosed K] (m : Models hy P)

include m in
theorem scheme_etale :
    EtaleModelAt (zeroAt G.polyD (G.model.atVector y) (G.poly_zeroOf y hy).annihilates)
      (Multiplicity.origin (zeroAt P.D (O K J) P.quadratic.origin.annihilates) (rank y)) := by
  let : Algebra.FiniteType K (ZeroRing G.polyD) :=
    Algebra.FiniteType.of_surjective _ (proj_surj G.polyD)
  let : Algebra.FiniteType K (ZeroRing P.D) :=
    Algebra.FiniteType.of_surjective _ (proj_surj P.D)
  exact m.scheme.etale

include m in
theorem cone_etale :
    EtaleModelAt (mark hy) (Multiplicity.origin (base P) (rank y)) := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K P.D.Cone :=
    Algebra.FiniteType.of_surjective _ P.D.restrict_surjective
  exact m.cone.etale

include m in
theorem cohom_etale :
    EtaleModelAt (markH hy) (Multiplicity.origin (K := K) (R := P.D.H) (baseH P) (rank y)) := by
  let := G.H_finiteType
  let := P.D.cohomology_finiteType
  exact (barMap m).etale

include m in
theorem local_domain [IsDomain P.D.H] :
    IsDomain (RingAt (markH hy)) ∧
    ringKrullDim (RingAt (markH hy)) = ↑(rank y) + ringKrullDim P.D.H := by
  let := G.H_finiteType
  let := P.D.cohomology_finiteType
  exact ⟨(barMap m).domain,Arrow.product_dimension (barMap m)⟩

end Slice

end
end PhaseTwo.Manuscript.Local
