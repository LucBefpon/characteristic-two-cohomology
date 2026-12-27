import PhaseTwo.ManuscriptEarlyLocalRing
import PhaseTwo.ManuscriptEarlyLocalModels

/-! # Evaluation maps the homology variables to the squares of the affine coordinates -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Stabilization
open CharTwo.Local.Pairs MvPolynomial
variable {I J : Type} [CharP K 2] (D : Differential K (Q J K))

local notation "R" => Q (Slots I J) K
local notation "E" => Polynomial.extension I D
local notation "T" => total I D

omit [CharP K 2] in
theorem map_double (p : A →ₐ[K] B) (f : MvPolynomial I A) :
    mapAlgHom p (double I A f) = double I B (mapAlgHom p f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [double_C,mapAlgHom_apply,map_C,double_C]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a i ha =>
    rw [map_mul,map_mul,ha,double_X,map_pow,map_mul,map_mul,mapAlgHom_apply p (X i),map_X,double_X]

theorem evaluation [Finite I] (p : MvPolynomial I D.H) :
    coneModel D ((T).eval (homology D p)) = double I D.Cone (mapAlgHom D.eval p) := by
  obtain ⟨x,rfl⟩ := (Polynomial.cohomEquiv I D).surjective p
  obtain ⟨q,rfl⟩ := (E).cls_surjective x
  rw [homology_cls,Differential.eval_cls,coneModel_restrict]
  change mapAlgHom D.restrict (restrict (embed q.val)) = _
  rw [restrict_embed,map_double]
  apply congrArg (double I D.Cone)
  apply MvPolynomial.ext
  intro a
  rw [mapAlgHom_apply,mapAlgHom_apply,coeff_map,coeff_map,Polynomial.cohomEquiv_coeff]
  rfl

end Stabilization

end
end PhaseTwo.Manuscript.Local
