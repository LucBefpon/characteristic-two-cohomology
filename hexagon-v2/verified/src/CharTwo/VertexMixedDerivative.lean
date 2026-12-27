import CharTwo.VertexTraceLower

/-!
# Mixed first derivatives and Cartier extraction

Differentiate once in each coordinate. In characteristic two this
gives the square of the odd-exponent extractor. We also compare a
single partial derivative with restriction to a translated axis.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open MvPolynomial
set_option autoImplicit false
variable {K ι : Type} [Field K] [DecidableEq ι]

theorem axis_derivative (p : Poly ι K) (z : ι → K) (i : ι) :
    ∃ q : Polynomial K, (∀ t, q.eval t = aeval (Function.update z i (z i+t)) p) ∧
      q.coeff 1 = aeval z (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C a,fun t => ?_,?_⟩
    · rw [Polynomial.eval_C,aeval_C,Algebra.algebraMap_self_apply]
    rw [Polynomial.coeff_C,ite_eq_right (by decide : 1 ≠ (0:ℕ)),pderiv_C,map_zero]
  | add p q hp hq =>
    obtain ⟨f,hf,hf₁⟩ := hp
    obtain ⟨g,hg,hg₁⟩ := hq
    exact ⟨f+g,fun t => by rw [Polynomial.eval_add,hf,hg,map_add],
      by rw [Polynomial.coeff_add,hf₁,hg₁,map_add,map_add]⟩
  | mul_X p j hp =>
    obtain ⟨f,hf,hf₁⟩ := hp
    by_cases he : j = i
    · subst j
      refine ⟨Polynomial.C (z i)*f+f*Polynomial.X,fun t => ?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,
          Polynomial.eval_X,hf,map_mul,aeval_X,Function.update_self,mul_add,mul_comm (z i)]
      have hz := hf 0
      rw [add_zero,Function.update_eq_self] at hz
      rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,hf₁,
        Polynomial.coeff_mul_X _ 0,Polynomial.coeff_zero_eq_eval_zero,hz,
        Derivation.leibniz,pderiv_X_self,smul_eq_mul,smul_eq_mul,mul_one,
        map_add,map_mul,aeval_X,add_comm]
    refine ⟨Polynomial.C (z j)*f,fun t => ?_,?_⟩
    · rw [Polynomial.eval_mul,Polynomial.eval_C,hf,map_mul,aeval_X,Function.update_of_ne he,
        mul_comm (z j)]
    rw [Polynomial.coeff_C_mul,hf₁,Derivation.leibniz,pderiv_X_of_ne he,
      smul_zero,zero_add,smul_eq_mul,map_mul,aeval_X]

def mixed (l : List ι) : Poly ι K →ₗ[K] Poly ι K :=
  (l.map fun i => (pderiv i : Derivation K (Poly ι K) (Poly ι K)).toLinearMap).prod

omit [DecidableEq ι] in
theorem mixed_cons (i : ι) (l : List ι) (p : Poly ι K) :
    mixed (i::l) p = pderiv i (mixed l p) := rfl

omit [DecidableEq ι] in
theorem mixed_snoc (l : List ι) (i : ι) (p : Poly ι K) :
    mixed (l++[i]) p = mixed l (pderiv i p) := by
  rw [mixed,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
  rfl

omit [DecidableEq ι] in
theorem squarefree_empty : squarefree K (∅ : Finset ι) = 1 := by
  rw [squarefree,block_empty]
  rfl

theorem squarefree_axis {T : Finset ι} {i : ι} (hi : i ∈ T) :
    pderiv i (squarefree K T) = squarefree K (T.erase i) := by
  rw [squarefree,pderiv_monomial,block_mem hi,Nat.cast_one,mul_one,squarefree]
  congr 2
  ext j
  rw [Finsupp.tsub_apply,Finsupp.single_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,block_mem hi,block_notMem (Finset.notMem_erase _ _),tsub_self]
  rw [ite_eq_right he,tsub_zero]
  by_cases hj : j ∈ T
  · rw [block_mem hj,block_mem (Finset.mem_erase.mpr ⟨Ne.symm he,hj⟩)]
  rw [block_notMem hj,block_notMem (fun h => hj (Finset.mem_erase.mp h).2)]

omit [DecidableEq ι] in
theorem squarefree_off {T : Finset ι} {i : ι} (hi : i ∉ T) :
    pderiv i (squarefree K T) = 0 := by
  rw [squarefree,pderiv_monomial,block_notMem hi,Nat.cast_zero,mul_zero,map_zero]

theorem mixed_squarefree {l : List ι} (hl : l.Nodup) (T : Finset ι) :
    mixed l (squarefree K T) =
      if l.toFinset ⊆ T then squarefree K (T \ l.toFinset) else 0 := by
  induction l with
  | nil => rw [List.toFinset_nil,Finset.sdiff_empty,ite_eq_left (Finset.empty_subset _)];rfl
  | cons i l ih =>
    obtain ⟨hn,hl'⟩ := List.nodup_cons.mp hl
    rw [mixed_cons,ih hl',List.toFinset_cons,Finset.sdiff_insert]
    simp only [Finset.insert_subset_iff]
    by_cases hs : l.toFinset ⊆ T
    · rw [ite_eq_left hs]
      by_cases hi : i ∈ T
      · rw [ite_eq_left ⟨hi,hs⟩,squarefree_axis (Finset.mem_sdiff.mpr
          ⟨hi,fun h => hn (List.mem_toFinset.mp h)⟩)]
      rw [ite_eq_right (fun h => hi h.1),squarefree_off (fun h => hi (Finset.mem_sdiff.mp h).1)]
    rw [ite_eq_right hs,ite_eq_right (fun h => hs h.2),map_zero]

variable [CharP K 2]

omit [DecidableEq ι] in
theorem mixed_square (l : List ι) (p q : Poly ι K) :
    mixed l (p^2*q) = p^2 * mixed l q := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : pderiv i (p^2) = 0 := by rw [pow_two,Derivation.leibniz,CharTwo.twice K]
    rw [mixed_cons,ih,Derivation.leibniz,h,smul_zero,add_zero,smul_eq_mul,mixed_cons]

variable [Fintype ι] [IsAlgClosed K]

theorem mixed_cartier {l : List ι} (hl : l.Nodup) (hu : l.toFinset = Finset.univ)
    (p : Poly ι K) : mixed l p = cartier K ι p ^ 2 := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    obtain ⟨x,T,he⟩ := squarefree_decomp a c
    have hc := complement_pair (K := K) Finset.univ T
    rw [Finset.sdiff_self,squarefree_empty,one_mul] at hc
    rw [he,mixed_square,mixed_squarefree hl,hu,cartier_mul,hc]
    simp only [Finset.univ_subset_iff]
    by_cases ht : T = Finset.univ
    · subst T
      rw [ite_eq_left rfl,ite_eq_left rfl,Finset.sdiff_self,squarefree_empty,mul_one,mul_one]
    rw [ite_eq_right ht,ite_eq_right (Ne.symm ht),mul_zero,mul_zero,zero_pow (by decide)]
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,add_sq]

end CharTwo.Vertex.FRegular
