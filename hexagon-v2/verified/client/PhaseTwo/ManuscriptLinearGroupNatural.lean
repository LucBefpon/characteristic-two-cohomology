import PhaseTwo.ManuscriptLinearGroupReductive
import PhaseTwo.ManuscriptPicardCompoundComodule

/-! # The natural GLₙ representation and its tangent matrices -/
namespace PhaseTwo.ManuscriptLinearGroup
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Chart MvPolynomial
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable (K : Type) [Field K] (n : ℕ)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

open CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.Compound
open Algebra.TensorProduct
open scoped TensorProduct

theorem multiplicative : Multiplicative (group K n) (generic K n).val := by
  constructor
  · exact Matrix.ext (counit_entry K n)
  let T := Coord K n ⊗[K] Coord K n
  let x := chart K n T includeLeft * chart K n T includeRight
  exact congrArg Units.val ((chart K n T).apply_symm_apply x)

abbrev basis := Pi.basisFun K (Fin n)

def natural : (group K n).Representation (Fin n → K) := represent (basis K n) (multiplicative K n)

theorem natural_point (g : (group K n).Point R) :
    (natural K n).pointMatrix (basis K n) R g = (points K n R g).val :=
  represent_matrix (basis K n) (multiplicative K n) g

theorem natural_entry (i j : Fin n) :
    (natural K n).entry (basis K n) i j = entry K n i j :=
  congrArg (fun m => m i j) (natural_point K n (group K n).generic)

theorem faithful : (natural K n).FaithfulOnTests := by
  intro S _ _ g h he
  apply (points K n S).injective
  apply Units.ext
  rw [← natural_point,← natural_point,pointMatrix_onTest,pointMatrix_onTest,he]

theorem tangent (Y : Matrix (Fin n) (Fin n) R) :
    Y ∈ (natural K n).tangentImage (basis K n) R := by
  rw [(faithful K n).dual_criterion]
  let u : Mat n (Trunc R 2) := ⟨identityPlus Y,identityPlus (-Y),by
    rw [identityPlus_mul,add_neg_cancel,identityPlus_zero],by
    rw [identityPlus_mul,neg_add_cancel,identityPlus_zero]⟩
  refine ⟨(points K n _).symm u,?_⟩
  rw [natural_point,MulEquiv.apply_symm_apply]

theorem lie_bijective :
    Function.Bijective ((natural K n).lieMatrix (basis K n)) := by
  refine ⟨(faithful K n).lie_injective _,?_⟩
  intro Y
  obtain ⟨v,hv,he⟩ := ((natural K n).mem_tangentImage (basis K n) Y).mp (tangent K n Y)
  exact ⟨⟨Dual.ofLin _ v,hv⟩,he⟩

def lieEquiv : (group K n).lie ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
  LinearEquiv.ofBijective _ (lie_bijective K n)

theorem lie_apply (x : (group K n).lie) (i j : Fin n) :
    lieEquiv K n x i j = x.val.lin (entry K n i j) := by
  change x.val.lin ((natural K n).entry (basis K n) i j) = _
  rw [natural_entry]

theorem lie_square [CharP K 2] (x : (group K n).lie) :
    lieEquiv K n ((group K n).rsq x) = lieEquiv K n x * lieEquiv K n x := by
  rw [← sq]
  exact (natural K n).lieMatrix_rsq (basis K n) x

end
end PhaseTwo.ManuscriptLinearGroup
