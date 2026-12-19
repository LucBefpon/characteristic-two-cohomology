import CharTwo.SymbolPGLEven
import CharTwo.SymbolSLTate

/-!
# The even coordinate projection and inversion

The even projection commutes with the antipode, so it carries transfers
to transfers. On off-diagonal representatives it selects precisely the
even polynomials.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol
variable (K : Type) [Field K] [CharP K 2]

theorem odd_sigma (z : A K) : odd K ((S K).σ z) = (S K).σ (odd K z) := by
  induction z using x_induction K with
  | scalar r => rw [AlgHom.commutes,odd_scalar,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul a i ha =>
    rw [map_mul,odd_mul,ha,sigma_entry,odd_x,odd_mul,odd_x,map_add,map_mul,map_mul,
      sigma_entry]

theorem project_sigma (z : A K) :
    project K ((S K).σ z) = (group K).σ (project K z) := by
  apply incl_injective K
  change (S K).σ z - odd K ((S K).σ z) = (S K).σ (z - odd K z)
  rw [odd_sigma,map_sub]

omit [CharP K 2] in
theorem off_off (i j : Fin 2) : SL2.off K i * SL2.off K j ∈ even K := by
  fin_cases i <;> fin_cases j
  · exact q_mem K ib ib
  · exact q_mem K ib ic
  · exact q_mem K ic ib
  · exact q_mem K ic ic

omit [CharP K 2] in
theorem bc_even (p : P K) (hp : p ∈ E K) : SL2.bc K p ∈ even K := by
  have he : E K ≤ (even K).comap (SL2.bc K) := by
    apply Algebra.adjoin_le
    rintro z (rfl | rfl | h)
    · rw [SetLike.mem_coe,Subalgebra.mem_comap,U,pow_two,map_mul,SL2.bc_b]
      exact q_mem K ib ib
    · rw [SetLike.mem_coe,Subalgebra.mem_comap,U,V,map_mul,SL2.bc_b,SL2.bc_c]
      exact q_mem K ib ic
    · rw [Set.mem_singleton_iff.mp h,SetLike.mem_coe,Subalgebra.mem_comap,V,pow_two,
        map_mul,SL2.bc_c]
      exact q_mem K ic ic
  exact he hp

theorem bc_project (p : P K) :
    ∃ q : P K, q ∈ E K ∧ incl K (project K (SL2.bc K p)) = SL2.bc K q := by
  let Has (z : A K) : Prop := ∃ q : P K, q ∈ E K ∧ incl K (project K z) = SL2.bc K q
  have add (z w : A K) (hz : Has z) (hw : Has w) : Has (z+w) := by
    obtain ⟨a,ha,he⟩ := hz
    obtain ⟨b,hb,hf⟩ := hw
    exact ⟨a+b,(E K).add_mem ha hb,by rw [map_add,map_add,map_add,he,hf]⟩
  have mul (z : A K) (hz : Has z) (i j : Fin 2) :
      Has (z * SL2.off K i * SL2.off K j) := by
    obtain ⟨q,hq,he⟩ := hz
    let t : B K := ⟨_,off_off K i j⟩
    refine ⟨q * (X i * X j),(E K).mul_mem hq (XX K i j),?_⟩
    rw [mul_assoc,mul_comm z,show SL2.off K i * SL2.off K j * z = t • z from rfl,
      map_smul,smul_eq_mul,map_mul,map_mul,map_mul,SL2.bc_X,SL2.bc_X,he,mul_comm]
    rfl
  suffices Has (SL2.bc K p) ∧ ∀ i, Has (SL2.bc K p * SL2.off K i) from this.1
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [C_eq_algebraMap,AlgHom.commutes]
    constructor
    · refine ⟨algebraMap K (P K) r,(E K).algebraMap_mem r,?_⟩
      change algebraMap K (A K) r - odd K (algebraMap K (A K) r) = _
      rw [odd_scalar,sub_zero,AlgHom.commutes]
    intro i
    refine ⟨0,(E K).zero_mem,?_⟩
    have ho : odd K (SL2.off K i) = SL2.off K i := by
      fin_cases i
      · exact odd_x K ib
      · exact odd_x K ic
    change _ - odd K (algebraMap K (A K) r * SL2.off K i) = SL2.bc K 0
    rw [odd_mul,ho,odd_scalar,mul_zero,add_zero,sub_self,map_zero]
  | add p q hp hq =>
    rw [map_add]
    exact ⟨add _ _ hp.1 hq.1,fun i => by rw [add_mul];exact add _ _ (hp.2 i) (hq.2 i)⟩
  | mul_X p i hp =>
    rw [map_mul,SL2.bc_X]
    exact ⟨hp.2 i,mul _ hp.1 i⟩

end
end CharTwo.PGL2
