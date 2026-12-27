import PhaseTwo.ManuscriptLateSmallTop

/-! # Corollary 12.4, the rank-one equations -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

theorem rank_one [CharP K 2] (v : Vec n K) :
    SO.OnLocus 1 (operator false 0 v) := by
  have ha : Pf.Alternating (0 : M n K) := ⟨fun _ _ => rfl,fun _ => rfl⟩
  have hv : false = true → v = 0 := by simp
  refine (SO.locus_coordinates _).mpr ⟨_,_,⟨ha,hv,(SO.square_test ha hv).mpr (by simp),?_⟩,rfl⟩
  apply (Matrix.rank_mul_le_left _ _).trans
  let w : SO.Index n false → K := Sum.elim (fun _ => 0) (fun _ => 1)
  have he : SO.stack false 0 v = Matrix.vecMulVec w v := by
    ext i j
    cases i <;> simp [SO.stack,Matrix.vecMulVec,w] <;> rfl
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

theorem no_body [CharP K 2] {T : SO.End n false K} (h : SO.OnLocus 1 T) :
    SO.matrix T = 0 := by
  obtain ⟨P,v,hp,rfl⟩ := (SO.locus_coordinates _).mp h
  rw [(SO.recover_pair _ hp.2.1).1]
  have hc := SO.rank_point_iff.mp hp
  ext i j
  by_cases hij : i = j
  · rw [hij,hc.alt.diag,Matrix.zero_apply]
  rw [← Pf.two_extended hp.1 v hij,hc.rank _ (by rw [Finset.card_pair hij]; decide)]
  rfl

theorem matrix_eval [Algebra K R] (T : SO.End n false R) :
    (SO.matrix (variableMatrix (Index n false) K)).map (evalMatrix T) = SO.matrix T := by
  have h := SO.matrix_map (variableMatrix (Index n false) K) (evalMatrix T).toRingHom
  simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,variableMatrix_eval] using h

variable [CharP K 2] [Algebra.FiniteType K A]

theorem body_mem (P : M n G.Cone) (v : Vec n G.Cone) (i j : Letter n) :
    P i j ∈ preideal G 1 (operator false P v) := by
  let H := SO.matrix (variableMatrix (Index n false) K)
  have h : H i j ∈ SO.matrixIdeal K n 1 false := by
    simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker]
    intro T ht
    exact congrArg (fun m : M n K => m i j) ((matrix_eval (K := K) T).trans (no_body ht))
  let q := evalMatrix (K := K) (operator false P v)
  have he : H.map q = P :=
    (matrix_eval (K := K) _).trans (SO.recover_pair P (by simp : false = true → v = 0)).1
  exact (congrArg (fun m : M n G.Cone => m i j) he) ▸
    (show H.map q i j ∈ preideal G 1 (operator false P v) from Ideal.mem_map_of_mem q h)

theorem body_le (P : M n G.Cone) (v : Vec n G.Cone) (q : G.Cone →ₐ[K] K)
    (h : P.map q = 0) : preideal G 1 (operator false P v) ≤ RingHom.ker q := by
  rw [preideal,Ideal.map_le_iff_le_comap]
  intro f hf
  change q (evalMatrix (K := K) (operator false P v) f) = 0
  have he := SO.operator_map false P v q.toRingHom
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,h] at he
  rw [← AlgHom.comp_apply,evalMatrix_comp,he]
  simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker] at hf
  exact hf _ (rank_one _)

end
end PhaseTwo.ManuscriptLate.Small
