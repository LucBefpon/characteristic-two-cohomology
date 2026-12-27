import PhaseTwo.ManuscriptLinearGroupExt

/-! # Doubling the grading in the self-Ext presentation of GLₙ -/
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

open CharTwo.ExtensionA204.FaceAndDoubleRees
variable [CharP K 2]

private theorem square_component {ι : Type} (q : ℕ) (p : MvPolynomial ι K) :
    homogeneousComponent q (p^2) =
      if q = 2*(q/2) then (homogeneousComponent (q/2) p)^2 else 0 := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [AffineGroup.add_sq K,map_add,ha,hb,map_add,AffineGroup.add_sq K]
    split <;> simp
  | monomial m c =>
    have hm := isHomogeneous_monomial (d := m) c rfl
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hm.pow 2)),
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hm)]
    split_ifs <;> first | rfl | exact (zero_pow (by decide : 2 ≠ 0)).symm | omega

variable [IsAlgClosed K]

theorem square_project (q : ℕ) (c : (group K n).Cone) :
    coneProj (group K n) q (c^2) =
      if q = 2*(q/2) then (coneProj (group K n) (q/2) c)^2 else 0 := by
  obtain ⟨p,rfl⟩ := (group K n).polyD.restrict_surjective c
  rw [← map_pow,coneProj_restrict,square_component,coneProj_restrict]
  split
  · exact map_pow _ _ _
  exact map_zero _

theorem square_degree (d : ℕ) (c : (group K n).Cone) :
    square K n c ∈ Untwist.sub ((group K n).FirstExtq (2*d)) ↔
      c ∈ (group K n).coneDegree d := by
  rw [Untwist.mem_sub,← (reductive K n).extEvaluation_degree,square_eval]
  constructor
  · intro h
    have he := coneProj_on_coneDegree (group K n) (2*d) _ h
    rw [square_project,show 2*d/2 = d by omega,ite_eq_left rfl,ite_eq_left rfl] at he
    have hh : coneProj (group K n) d c = c := by
      apply CharTwo.PhaseTwo.AC.cone_ext
      intro x
      apply frobenius_inj K 2
      rw [frobenius_def,frobenius_def,← map_pow (coneEval x.val x.property),he,
        map_pow (coneEval x.val x.property)]
    exact hh ▸ coneProj_mem_coneDegree (group K n) d c
  intro h
  rw [two_mul,sq]
  exact Ground.degree_mul h h

set_option maxHeartbeats 2000000 in
theorem odd_zero (d : ℕ) : (group K n).FirstExtq (2*d+1) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have h := Set.ext_iff.mp (all_squares K n) ((reductive K n).extEvaluation x).val
  obtain ⟨c,hc⟩ := h.mp ⟨x,rfl⟩
  have hs := ((reductive K n).extEvaluation_degree (2*d+1) x).mpr hx
  rw [← hc] at hs
  have he := coneProj_on_coneDegree (group K n) (2*d+1) _ hs
  rw [square_project,ite_eq_right (by omega),ite_eq_left rfl] at he
  change x = 0
  apply (reductive K n).extEvaluation.injective
  rw [map_zero]
  apply Subtype.ext
  change ((reductive K n).extEvaluation x).val = 0
  exact hc.symm.trans he.symm

end
end PhaseTwo.ManuscriptLinearGroup
