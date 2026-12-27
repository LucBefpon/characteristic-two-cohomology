import PhaseTwo.ManuscriptEarlyKoszulResolution

/-! # Specialization of a finite free matrix and its compositions -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

variable (ε : B →+* K) {J L M : Type} [Fintype J] [Fintype L]

def reduce (p : (J → B) →ₗ[B] (L → B)) : (J → K) →ₗ[K] (L → K) :=
  action (fun i j => ε (p (Pi.single i 1) j)) K

omit [Fintype L] in
theorem action_basis (h : J → L → B) (i : J) : action h B (Pi.single i 1) = h i := by
  funext j
  rw [action_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,smul_eq_mul,mul_one]
  · intro k _ hk;rw [Pi.single_eq_of_ne hk,smul_zero]

omit [Fintype L] in
theorem reduce_action (h : J → L → B) :
    reduce ε (action h B) = action (fun i j => ε (h i j)) K := by
  unfold reduce
  simp only [action_basis]

omit [Fintype L] in
theorem reduce_eval (p : (J → B) →ₗ[B] (L → B)) (x : J → B) :
    reduce ε p (ε ∘ x) = ε ∘ p x := by
  have hh (i) := congrFun (action_vec p x) i
  funext i
  rw [Function.comp_apply,← hh,reduce,action_apply,action_apply]
  simp only [Function.comp_apply,smul_eq_mul,map_sum,map_mul]

theorem reduce_comp (p : (J → B) →ₗ[B] (L → B)) (q : (L → B) →ₗ[B] (M → B)) :
    reduce ε (q.comp p) = (reduce ε q).comp (reduce ε p) := by
  apply LinearMap.ext;intro x;funext j
  change action (fun i j => ε (q (p (Pi.single i 1)) j)) K x j =
    action (fun i j => ε (q (Pi.single i 1) j)) K
      (action (fun i j => ε (p (Pi.single i 1) j)) K x) j
  rw [action_comp]
  have he (i : J) : action (fun i j => ε (q (Pi.single i 1) j)) K
      (fun j => ε (p (Pi.single i 1) j)) =
      (fun j => ε (q (p (Pi.single i 1)) j)) := reduce_eval ε q _
  simp only [he]

omit [Fintype L] in
theorem reduce_sub (p q : (J → B) →ₗ[B] (L → B)) :
    reduce ε (p-q) = reduce ε p - reduce ε q := by
  apply LinearMap.ext;intro x;funext j
  simp only [reduce,action_apply,LinearMap.sub_apply,Pi.sub_apply,map_sub,
    sub_smul,Finset.sum_sub_distrib]

theorem reduce_id (J : Type) [Fintype J] :
    reduce ε (LinearMap.id : (J → B) →ₗ[B] (J → B)) = LinearMap.id := by
  apply LinearMap.ext;intro x;funext j
  rw [reduce,action_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [LinearMap.id_apply,LinearMap.id_apply,Pi.single_eq_same,map_one,one_smul]
  · intro i _ hi
    rw [LinearMap.id_apply,Pi.single_eq_of_ne (Ne.symm hi),map_zero,zero_smul]

end
end PhaseTwo.Manuscript.Koszul
