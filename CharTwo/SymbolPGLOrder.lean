import CharTwo.SymbolPGLTate
import CharTwo.SymbolPGLNatural

/-! # Strictness of restriction and the genuine Tate order on the adjoint form -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol Local
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

theorem pullT_strict (n : ℕ) (z : (group K).T) :
    (projection K).pullT z ∈ (S K).F n ↔ z ∈ (group K).F n := by
  refine ⟨?_,(projection K).pullT_mem⟩
  induction n with
  | zero => exact fun _ => mem_zero _ _
  | succ n ih =>
    intro h
    have hz := ih (Filtration.down (W := (S K).F) (Nat.le_succ n) h)
    apply (term_eq_zero_iff _ hz).mp
    apply pullGrT_injective K
    rw [(projection K).pullGrT_term,map_zero]
    exact (term_eq_zero_iff _ _).mpr h

theorem order (n : ℕ) (z : (group K).T) :
    z ∈ (group K).F n ↔ (tate K z).val ∈ SL2.O K ^ n := by
  rw [←pullT_strict,pullT]
  exact SL2.tate_order K n _

theorem components (n : ℕ) (z : (group K).T) :
    z ∈ (group K).F n ↔ ∀ i < n, homogeneousComponent i (tate K z).val = 0 :=
  (order K n z).trans mem_origin_pow_iff

theorem order_exact {n : ℕ} (p : E K) (hp : p.val.IsHomogeneous n) (hn : p.val ≠ 0) :
    (tate K).symm p ∈ (group K).F n ∧ (tate K).symm p ∉ (group K).F (n+1) := by
  rw [←pullT_strict,←pullT_strict,pullT,AlgEquiv.apply_symm_apply]
  exact SL2.tate_exact K hp hn

theorem leading {n : ℕ} {z : (group K).T} (hz : z ∈ (group K).F n) :
    (graded K (Symbol.term (group K).F n z hz)).val = homogeneousComponent n (tate K z).val := by
  rw [←SL2.read_graded K (graded K _).val,←pullGrT,(projection K).pullGrT_term,
    SL2.read_term,pullT,AlgEquiv.symm_apply_apply]

theorem symbol_hom {n : ℕ} (p : E K) (hp : p.val.IsHomogeneous n)
    (hz : (tate K).symm p ∈ (group K).F n) :
    (maps K).symbol (Symbol.term (group K).F n ((tate K).symm p) hz) = (cohomology K).symm p := by
  apply (AlgEquiv.eq_symm_apply (cohomology K)).mpr
  apply Subtype.ext
  change (graded K _).val = _
  rw [leading K hz,AlgEquiv.apply_symm_apply,hom_component_self hp]

theorem no_odd_steps {n : ℕ} (hn : Odd n) : (group K).F (n+1) = (group K).F n := by
  apply le_antisymm (Filtration.down (Nat.le_succ _))
  intro z hz
  apply (term_eq_zero_iff _ hz).mp
  apply (graded K).injective
  rw [map_zero]
  apply Subtype.ext
  rw [leading K hz]
  have he := (graded K (Symbol.term (group K).F n z hz)).prop
  rw [leading K hz] at he
  exact odd_zero K hn (component_hom _ _) he

end
end CharTwo.PGL2
