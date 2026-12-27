import PhaseTwo.ManuscriptEarlySpecialTriangular
import PhaseTwo.ManuscriptEarlySpecialNull
import PhaseTwo.GroundGrade

/-! # The matrix coordinates on the reduced restricted nullcone -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice
variable (K) (n : ℕ) [CharP K 2]

abbrev N := (group K n).Cone

def z (i j : I n) : N K n :=
  (group K n).polyD.restrict ((group K n).linearJet (entry K n i j))

theorem z_degree (i j : I n) : z K n i j ∈ (group K n).coneDegree 1 :=
  ⟨_, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    ((group K n).model.linear_hom ((group K n).jetCovector (entry K n i j))), rfl⟩

theorem z_eval (v : (group K n).lie) (hv : (group K n).rsq v = 0) (i j : I n) :
    coneEval v hv (z K n i j) = tangent K n v i j := by
  rw [z,coneEval_poly,linearJet_apply,Restricted.atVector_linear]
  rfl

theorem z_null (Y : MatrixN n K) (h : Y*Y = 0) (i j : I n) :
    coneEval (nullVector h) (nullVector_square h) (z K n i j) = Y i j := by
  rw [z_eval,tangent_nullVector]

variable [IsAlgClosed K] [NeZero n]

abbrev onN := (group K n).coneAction (reductive K n).smooth

omit [IsAlgClosed K] in
theorem z_act (g : (group K n).Point K) (i j : I n) :
    (onN K n).act g (z K n i j) = ∑ r : I n, ∑ s : I n,
        (points K n K g⁻¹ i r * points K n K g s j) • z K n r s := by
  rw [z,(group K n).cone_act (reductive K n).smooth,actN,Hom.pullN_restrict,Hom.pullQ_linearJet,conjugate_pull_entry]
  simp only [map_sum,map_smul,z]

theorem z_torus (t : TorusPoints K n) (i j : I n) :
    (onN K n).act ((flag K n).T.τ t) (z K n i j) =
      (character (letter j - letter i) t : K) • z K n i j := by
  change (onN K n).act ((torus K n).τ t) _ = _
  rw [z_act,← map_inv,torus_matrix,torus_matrix]
  simp only [diagonal_apply,ite_mul,mul_ite,zero_mul,mul_zero,ite_smul,zero_smul,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [sub_eq_add_neg,character_add,character_neg,Units.val_mul,← character_letter,
    ← character_letter,character_inv,mul_comm]

end
end PhaseTwo.Manuscript.Special
