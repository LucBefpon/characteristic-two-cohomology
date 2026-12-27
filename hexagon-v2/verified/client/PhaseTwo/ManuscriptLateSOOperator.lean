import PhaseTwo.ManuscriptLateSOMatrix

/-! # Corollary 12.4, the rank of the ordinary orthogonal operator -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
variable [CharP K 2]
open scoped Matrix

theorem null_pairing [CharP R 2] (ha : Alternating P) (x : Letter n → R) :
    x ⬝ᵥ P.mulVec x = 0 := by
  change (∑ i, x i * ∑ j, P i j * x j) = 0
  let f (i j : Letter n) := x i * (P i j * x j)
  have he (i j) : f i j = f j i := by
    unfold f
    rw [ha.symm i j]
    ring
  simp only [mul_sum]
  rw [Pf.sum_diag univ f he]
  exact sum_eq_zero fun i _ => by simp [f,ha.diag]

theorem kato_action (P : Mat n R) (v x : Letter n → R) :
    (kato P v).mulVec x = P.mulVec x + (v ⬝ᵥ x) • v := by
  rw [kato,Matrix.add_mulVec,Matrix.vecMulVec_mulVec]
  congr 1
  ext i
  exact mul_comm _ _

theorem kato_ker {P : Mat n K} (ha : Alternating P) (v x : Letter n → K) :
    (kato P v).mulVec x = 0 ↔ P.mulVec x = 0 ∧ v ⬝ᵥ x = 0 := by
  rw [kato_action]
  constructor
  · intro h
    have he := congrArg (fun y => x ⬝ᵥ y) h
    simp only [dotProduct_add,null_pairing ha,dotProduct_smul,smul_eq_mul,dotProduct_zero,
      zero_add] at he
    rw [dotProduct_comm x v,← pow_two] at he
    have hd := eq_zero_of_pow_eq_zero he
    rw [hd,zero_smul,add_zero] at h
    exact ⟨h,hd⟩
  rintro ⟨ha,hb⟩
  rw [ha,hb,zero_smul,zero_add]

theorem stack_ker (hv : alt = true → v = 0) (x : Letter n → R) :
    (stack alt P v).mulVec x = 0 ↔ P.mulVec x = 0 ∧ v ⬝ᵥ x = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => congrFun h (.inl i),?_⟩
    cases alt
    · exact congrFun h (.inr ⟨0,by decide⟩)
    rw [hv rfl,zero_dotProduct]
  rintro ⟨ha,hb⟩
  funext i
  cases i with
  | inl i => exact congrFun ha _
  | inr i => exact hb

theorem operator_rank {P : Mat n K} {v : Letter n → K}
    (ha : Alternating P) (hv : alt = true → v = 0) :
    (operator alt P v).rank = (kato P v).rank := by
  have h : (operator alt P v).rank = (stack alt P v).rank := by
    apply le_antisymm (Matrix.rank_mul_le_left _ _)
    have he := Matrix.rank_mul_le_left (operator alt P v) (stack alt (sympJ K n) 0)
    rw [operator,Matrix.mul_assoc,section_eq,Matrix.mul_one] at he
    exact he
  rw [h]
  have hk : LinearMap.ker (stack alt P v).mulVecLin = LinearMap.ker (kato P v).mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,stack_ker hv,kato_ker ha]
  have hs := (stack alt P v).mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at hs
  exact Nat.add_right_cancel (hs.trans (kato P v).mulVecLin.finrank_range_add_finrank_ker.symm)

def RankPoint (r : ℕ) (alt : Bool) (P : Mat n K) (v : Letter n → K) : Prop :=
  Alternating P ∧ (alt = true → v = 0) ∧ operator alt P v ^ 2 = 0 ∧ (operator alt P v).rank ≤ r

theorem rank_point_iff {P : Mat n K} {v : Letter n → K} :
    RankPoint r alt P v ↔ Cuts r alt P v := by
  constructor
  · rintro ⟨ha,hv,hs,hr⟩
    rw [square_test ha hv] at hs
    rw [operator_rank ha hv] at hr
    exact (cuts_iff ha).mpr ⟨hv,hs.1,hs.2,hr⟩
  intro h
  obtain ⟨hv,hw,hp,hr⟩ := (cuts_iff h.alt).mp h
  exact ⟨h.alt,hv,(square_test h.alt hv).mpr ⟨hw,hp⟩,(operator_rank h.alt hv).trans_le hr⟩

end
end PhaseTwo.ManuscriptLate.SO
