import CharTwo.SymbolSLReductive
import CharTwo.GroupCohomology

/-!
# The fixed off-diagonal coordinates and the trace transfer

The symbols below use the augmentation at the actual identity, and
the Tate quotient uses the antipode reconstructed from matrices.
-/

namespace CharTwo.SL2
noncomputable section
open Frontier.Tate Symbol MvPolynomial
set_option autoImplicit false
variable (K : Type) [Field K]

abbrev P := MvPolynomial (Fin 2) K
abbrev Fixed := fixedRing (group K).σ.toRingHom
abbrev t := a K + e K
abbrev δ := a K - 1

def off (i : Fin 2) : Coord K := ![b K,c K] i

def bc : P K →ₐ[K] Coord K := aeval (off K)

theorem bc_X (i : Fin 2) : bc K (X i) = off K i := aeval_X _ _
theorem bc_b : bc K (X 0) = b K := bc_X K 0
theorem bc_c : bc K (X 1) = c K := bc_X K 1

theorem σ_a : (group K).σ (a K) = e K := by
  rw [a,inverse,Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

theorem σ_e : (group K).σ (e K) = a K := by
  rw [e,inverse,Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

theorem ε_a : (group K).ε (a K) = 1 := counit _ _ _
theorem ε_e : (group K).ε (e K) = 1 := counit _ _ _

theorem δ_mem : δ K ∈ (group K).m := by
  rw [δ,AffineGroup.mem_m,map_sub,ε_a,map_one,sub_self]

theorem off_mem (i : Fin 2) : off K i ∈ (group K).m := by
  rw [AffineGroup.mem_m]
  fin_cases i
  · exact counit K 0 1
  · exact counit K 1 0

theorem b_mem : b K ∈ (group K).m := off_mem K 0
theorem c_mem : c K ∈ (group K).m := off_mem K 1

theorem trace_ne_zero : t K ≠ 0 := by
  let m := matrix (1:K) 1 (-1) 0 (by simp)
  intro h
  have he := congrArg (evaluate K m) h
  rw [t,map_add,a,e,eval_entry,eval_entry,map_zero] at he
  exact one_ne_zero (α := K) ((add_zero _).symm.trans he)

variable [CharP K 2]

theorem coord_char : CharP (Coord K) 2 := by
  let := (group K).nontrivial_ring
  exact CharP.of_ringHom_of_ne_zero (algebraMap K (Coord K)) 2 (by decide)

attribute [local instance] coord_char

theorem σ_b : (group K).σ (b K) = b K := by
  rw [b,inverse,Matrix.SpecialLinearGroup.SL2_inv_expl]
  exact CharTwo.neg_eq (b K)

theorem σ_c : (group K).σ (c K) = c K := by
  rw [c,inverse,Matrix.SpecialLinearGroup.SL2_inv_expl]
  exact CharTwo.neg_eq (c K)

theorem σ_off (i : Fin 2) : (group K).σ (off K i) = off K i := by
  fin_cases i
  · exact σ_b K
  · exact σ_c K

theorem σ_bc (p : P K) : (group K).σ (bc K p) = bc K p := by
  have h : (group K).σ.comp (bc K) = bc K := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,bc_X,σ_off]
  exact DFunLike.congr_fun h p

def fixedPoly : P K →ₐ[K] Fixed K where
  toFun p := ⟨bc K p,σ_bc K p⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  commutes' _ := Subtype.ext ((bc K).commutes _)

def tateMap : P K →ₐ[K] (group K).T :=
  (clsAlg K (group K).σ.toRingHom).comp (fixedPoly K)

theorem tateMap_apply (p : P K) :
    tateMap K p = cls (group K).σ.toRingHom (fixedPoly K p) := rfl

omit [CharP K 2] in theorem trace_transfer : a K + (group K).σ (a K) = t K := by rw [σ_a]

theorem trace_relation : a K * t K = (a K + 1)^2 + b K * c K := by
  have he := sub_eq_iff_eq_add.mp (det_relation K)
  rw [t,mul_add,he,add_sq,one_pow,pow_two,add_assoc]

theorem δ_transfer : δ K + (group K).σ (δ K) = t K := by
  rw [δ,map_sub,map_one,σ_a,sub_add_sub_comm,twice K,sub_zero]

theorem a_square : a K * a K = 1 + b K * c K + a K * t K := by
  have he := sub_eq_iff_eq_add.mp (det_relation K)
  rw [t,mul_add,he,add_left_comm,twice K,add_zero]

end
end CharTwo.SL2
