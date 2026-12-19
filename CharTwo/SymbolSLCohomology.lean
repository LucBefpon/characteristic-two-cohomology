import CharTwo.SymbolSLGraded
import CharTwo.SymbolSLExample

/-!
# A polynomial presentation of the genuine first-kernel cohomology of SL₂

The algebra on the right is the distribution-module self-Ext with
multiplication by derived composition. The two variables correspond
to the initial forms of b and c. The same formulas hold for the
normalized bar cup algebra.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open MvPolynomial Symbol Local
variable (K : Type) [Field K] [CharP K 2]

def cohomology : P K ≃ₐ[K] (group K).FirstExt :=
  (graded K).trans (reductive K).maps.symbol

theorem cohomology_degree (n : ℕ) (p : P K) :
    cohomology K p ∈ (group K).FirstExtq n ↔ p.IsHomogeneous n :=
  ((theoremA K).properties (reductive K).maps).symbol_graded n (graded K p) |>.trans
    (graded_degree K n p)

theorem cohomology_initial {n : ℕ} {p : P K} (hp : p.IsHomogeneous n) :
    (group K).extComparison (cohomology K p) =
      (group K).polyD.cls ((group K).initialCycle (reductive K).smooth (fixedPoly K p)
        (bc_order K (homogeneous_origin hp))) := by
  rw [cohomology,AlgEquiv.trans_apply,graded_homogeneous K hp]
  exact (reductive K).maps.initial n _ (bc_order K (homogeneous_origin hp))

def cup : P K ≃ₐ[K] (group K).H :=
  (cohomology K).trans (group K).barExt.symm

theorem cup_degree (n : ℕ) (p : P K) :
    cup K p ∈ (group K).Hq n ↔ p.IsHomogeneous n := by
  have e : (group K).barExt (cup K p) = cohomology K p :=
    (group K).barExt.apply_symm_apply _
  exact ((group K).barExt_mem_iff n _).symm.trans
    ((show _ ↔ _ from iff_of_eq (congrArg (fun y => y ∈ (group K).FirstExtq n) e)).trans
      (cohomology_degree K n p))

theorem cup_initial {n : ℕ} {p : P K} (hp : p.IsHomogeneous n) :
    cup K p = (group K).initialClass (reductive K).smooth (fixedPoly K p)
      (bc_order K (homogeneous_origin hp)) := by
  apply (group K).comparison.injective
  exact (cohomology_initial K hp).trans ((group K).initialClass_poly (reductive K).smooth _
    (bc_order K (homogeneous_origin hp))).symm

/-- The two generators evaluated on the restricted nullcone, and all
their polynomial combinations, retain their prescribed symbols. -/
theorem cone_initial {n : ℕ} {p : P K} (hp : p.IsHomogeneous n) :
    ((reductive K).maps.cup (cohomology K p)).val =
      (group K).polyD.restrict ((group K).initial (reductive K).smooth (bc K p)
        (bc_order K (homogeneous_origin hp))) := by
  let z := (group K).initialCycle (reductive K).smooth (fixedPoly K p)
    (bc_order K (homogeneous_origin hp))
  have he : cohomology K p = (group K).extComparison.symm ((group K).polyD.cls z) :=
    (AlgEquiv.eq_symm_apply _).mpr (cohomology_initial K hp)
  rw [he]
  exact (reductive K).maps.cycle z

end
end CharTwo.SL2
