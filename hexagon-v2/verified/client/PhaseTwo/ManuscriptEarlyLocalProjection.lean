import PhaseTwo.ManuscriptEarlyLocalPairs

/-! # Contraction of a pair with the residual differential present -/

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
theorem partial_rename (i : I) (a : Q J K) :
    (pderiv (u i)) (rename (z (I := I)) a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [rename_C,C_eq_algebraMap,Derivation.map_algebraMap]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a j ha =>
    rw [map_mul,rename_X,Derivation.leibniz,ha,pderiv_X_of_ne (u_ne_z _ _).symm,
      smul_zero,smul_zero,add_zero]

omit [CharP K 2] in
theorem reset_rename (i : I) (a : Q J K) : reset i (rename z a) = rename z a := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [rename_C,reset_C]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul_X a j ha => rw [map_mul,rename_X,map_mul,ha,reset_other _ (z_ne_v _ _)]

omit [CharP K 2] in
theorem partial_commutes (i : I) (f : R) :
    pderiv (u i) (deriv I D f) = deriv I D (pderiv (u i) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,Derivation.map_algebraMap,Derivation.map_algebraMap,map_zero,map_zero]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    have hj : pderiv (u i) (deriv I D (X j)) = deriv I D (pderiv (u i) (X j)) := by
      have h : deriv I D (pderiv (u i) (X j)) = 0 := by
        by_cases he : j = u i
        · rw [he,pderiv_X_self,Derivation.map_one_eq_zero]
        · rw [pderiv_X_of_ne he,map_zero]
      rw [h]
      rcases j with j|j|j
      · rw [du,pderiv_X_of_ne (u_ne_v _ _).symm]
      · rw [dz,partial_rename]
      · rw [dv,map_zero]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,hp,hj]
    ring

omit [CharP K 2] in
theorem reset_deriv (i : I) (f : R) :
    deriv I D (reset i f) = reset i (deriv I D f) + X (v i) * reset i (pderiv (u i) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [reset_C,C_eq_algebraMap,Derivation.map_algebraMap,Derivation.map_algebraMap,
      map_zero,mul_zero,zero_add]
  | add p q hp hq =>
    simp only [map_add,hp,hq,mul_add]
    exact add_add_add_comm _ _ _ _
  | mul_X p s hp =>
    have hs : deriv I D (reset i (X s)) =
        reset i (deriv I D (X s)) + X (v i) * reset i (pderiv (u i) (X s)) := by
      rcases s with j|j|j
      · change deriv I D (reset i (X (u j))) = _ + _ * reset i (pderiv (u i) (X (u j)))
        rw [reset_other _ (u_ne_v _ _),du]
        by_cases he : j = i
        · rw [he,reset_v,pderiv_X_self,map_one,mul_one,zero_add]
        · rw [pderiv_X_of_ne (u_inj.ne he),map_zero,mul_zero,add_zero,reset_other _ (v_inj.ne he)]
      · change deriv I D (reset i (X (z j))) = _ + _ * reset i (pderiv (u i) (X (z j)))
        rw [reset_other _ (z_ne_v _ _),dz,reset_rename,pderiv_X_of_ne (u_ne_z _ _).symm,
          map_zero,mul_zero,add_zero]
      · change deriv I D (reset i (X (v j))) = _ + _ * reset i (pderiv (u i) (X (v j)))
        rw [dv,pderiv_X_of_ne (u_ne_v _ _).symm,map_zero,mul_zero,add_zero]
        by_cases he : j = i
        · rw [he,reset_v,map_zero]
        · rw [reset_other _ (v_inj.ne he),dv]
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hp,hs]
    ring

omit [CharP K 2] in
theorem even_deriv (i : I) {f : R} (hf : deriv I D f = 0) :
    deriv I D (evenPart i f) = X (v i) * pderiv (u i) f := by
  rw [evenPart_apply,map_add,Derivation.leibniz,← partial_commutes,hf,map_zero,du,
    smul_zero,zero_add,zero_add,smul_eq_mul,mul_comm]

theorem project_closed (i : I) {f : R} (hf : deriv I D f = 0) :
    deriv I D (project i f) = 0 := by
  rw [project_apply,reset_deriv,even_deriv _ i hf,partial_even,map_mul,reset_v,zero_mul,
    map_zero,mul_zero,add_zero]

theorem project_boundary (i : I) {f : R} (hf : deriv I D f = 0) :
    ∃ y, deriv I D y = f - project i f := by
  obtain ⟨g,hg⟩ := reset_div i (evenPart i f)
  change evenPart i f = project i f + X (v i) * g at hg
  have hd := congrArg (deriv I D) hg
  rw [even_deriv _ i hf,map_add,project_closed _ i hf,zero_add,Derivation.leibniz,dv,
    smul_zero,add_zero,smul_eq_mul] at hd
  have he := mul_left_cancel₀ (X_ne_zero _) hd
  refine ⟨X (u i) * g,?_⟩
  rw [Derivation.leibniz,du,smul_eq_mul,smul_eq_mul,← he,mul_comm g,eq_sub_iff_add_eq,
    add_assoc,add_comm (X (v i) * g),← hg,evenPart_apply,add_left_comm,twice K,add_zero]

end Stabilization

end
end PhaseTwo.Manuscript.Local
