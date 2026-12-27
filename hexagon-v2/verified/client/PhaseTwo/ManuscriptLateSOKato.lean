import PhaseTwo.ManuscriptLateSORank

/-! # Corollary 12.4, Kato's matrix and the Pfaffian rank cuts -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}

def kato (P : Mat n R) (v : Letter n → R) : Mat n R := P + Matrix.vecMulVec v v

theorem kato_map (P : Mat n R) (v : Letter n → R) (φ : R →+* S) :
    (kato P v).map φ = kato (P.map φ) (fun i => φ (v i)) := by
  ext i j
  simp [kato,Matrix.vecMulVec_apply]

theorem kato_symm (ha : Alternating P) (v : Letter n → R) :
    (kato P v).transpose = kato P v := by
  ext i j
  simp only [kato,Matrix.transpose_apply,Matrix.add_apply,Matrix.vecMulVec_apply]
  rw [ha.symm j i,mul_comm]

theorem kato_diag (ha : Alternating P) (v : Letter n → R) :
    (kato P v).diag = fun i => v i ^ 2 := by
  funext i
  simp [kato,Matrix.vecMulVec_apply,ha.diag,pow_two]

variable [CharP R 2]

theorem kato_square (ha : Alternating P) (v : Letter n → R) :
    pointP (kato P v) = P.map (frobenius R 2) := by
  ext i j
  simp only [pointP,Matrix.of_apply,kato,Matrix.add_apply,Matrix.vecMulVec_apply,ha.diag,
    zero_add,Matrix.map_apply,frobenius_def,CharTwo.add_sq,add_assoc]
  rw [mul_pow,← pow_two,← pow_two,CharTwo.add_self_eq_zero,add_zero]

theorem kato_principal (ha : Alternating P) (v : Letter n → R) (I : Col n) :
    (Pf.extended P v).atSet I ^ 2 = minor (kato P v) I I := by
  rw [← frobenius_def,Pf.extended_map ha,← Pf.principal (kato_symm ha v),kato_square ha,kato_diag ha]
  rfl

theorem kato_frame (Z : Mat n R) : kato (pointP Z) Z.diag = Z.map (frobenius R 2) := by
  ext i j
  simp [kato,pointP,Matrix.vecMulVec_apply,add_assoc,CharTwo.add_self_eq_zero,frobenius_def]

omit [CharP R 2] in
theorem kato_eval [Algebra K R] (h : Alternating P) (v : Letter n → R) (I H : Col n) :
    Pf.evaluation K P v (minor (kato (spGenP K n) (spGenV K n)) I H) = minor (kato P v) I H := by
  have he := minor_map (kato (spGenP K n) (spGenV K n)) I H (Pf.evaluation K P v).toRingHom
  rw [kato_map] at he
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Pf.eval_p h,Pf.eval_v] at he
  exact he

omit [CharP R 2] in
theorem kato_frame_cut (K : Type) [Field K] [CharP K 2] (n r : ℕ) (alt : Bool) :
    Cut r (kato (pointP (witness K n r)) (Pf.pointV (witness K n r) alt)) := by
  cases alt
  · change Cut r (kato _ (witness K n r).diag)
    rw [kato_frame]
    intro I H hi
    rw [← minor_map,(witness_equations K n r).2.2 I H hi,map_zero]
  change Cut r (kato _ 0)
  have he : Matrix.vecMulVec (0 : Letter n → Family n K) (0 : Letter n → Family n K) = 0 := by
    ext; simp [Matrix.vecMulVec_apply]
  rw [kato,he,add_zero]
  exact Pf.witness_cut K n r

omit [CharP R 2] in
theorem kato_cut [CharP K 2] {P : Mat n K} {v : Letter n → K} (h : Cuts r alt P v) :
    Cut r (kato P v) := by
  intro I H hi
  have hker := (Pf.eval_test (K := K) h.alt v).mpr h
  rw [← Pf.frame_kernel] at hker
  rw [← kato_eval (K := K) h.alt]
  apply hker
  exact (kato_eval (K := K) (Pf.point_alt (witness_equations K n r).1)
    (Pf.pointV _ alt) I H).trans (kato_frame_cut K n r alt I H hi)

omit [CharP R 2] in
theorem cuts_iff [CharP K 2] {P : Mat n K} {v : Letter n → K} (ha : Alternating P) :
    Cuts r alt P v ↔ (alt = true → v = 0) ∧ (P * sympJ K n).mulVec v = 0 ∧
      P * sympJ K n * P = 0 ∧ (kato P v).rank ≤ r := by
  refine ⟨fun h => ⟨h.alternating,h.vec,h.mat,(cut_iff _).mp (kato_cut h)⟩,?_⟩
  rintro ⟨hv,hw,hp,hr⟩
  refine ⟨⟨ha,hw,hp,fun j hj _ => Pf.scalar_vanish ha hp j hj⟩,fun I hi => ?_,hv⟩
  exact eq_zero_of_pow_eq_zero ((kato_principal ha v I).trans ((cut_iff _).mpr hr I I hi))

end
end PhaseTwo.ManuscriptLate.SO
