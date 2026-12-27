import CharTwo.SymbolPGLQuadratics

/-!
# Quadratic representatives at the actual augmentation ideal

Although qᵢⱼ are among the chosen coordinate generators, both indices
being off diagonal forces order two. Multiplication by a², a unit at
the identity, identifies the initial forms without changing order.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

def away (i : Fin 2) : I := ![ib,ic] i

abbrev offPair (i j : Fin 2) := q K (away i) (away j)
abbrev offLinear (i : Fin 2) := q K ia (away i)

theorem off_fixed (i j : Fin 2) :
    (fixedPoly K (quadratic K i j)).val = offPair K i j := by
  apply incl_injective K
  change SL2.bc K (X i * X j) = x K (away i) * x K (away j)
  rw [map_mul,SL2.bc_X,SL2.bc_X]
  fin_cases i <;> fin_cases j <;> rfl

theorem offLinear_mem (i : Fin 2) : offLinear K i ∈ (group K).m^1 := by
  rw [pow_one,mem_m]
  fin_cases i
  · exact eps_ab K
  · exact eps_ac K

theorem offPair_mem (i j : Fin 2) : offPair K i j ∈ (group K).m^1 := by
  rw [pow_one,mem_m]
  fin_cases i
  · exact eps_b K _
  · exact eps_c K _

theorem correction (i j : Fin 2) {n : ℕ} (h : offPair K i j ∈ (group K).m^n) :
    offPair K i j - offLinear K i * offLinear K j ∈ (group K).m^(n+1) := by
  have ha : 1-aa K ∈ (group K).m^1 := by rw [pow_one,mem_m,map_sub,map_one,eps_aa,sub_self]
  have he : offLinear K i * offLinear K j = aa K * offPair K i j :=
    exchange K ia (away i) ia (away j)
  rw [he,←one_sub_mul,mul_comm]
  exact mul_pow_mem h ha

theorem offPair_two (i j : Fin 2) : offPair K i j ∈ (group K).m^2 := by
  have h := (Ideal.add_mem _ (correction K i j (offPair_mem K i j))
    (mul_pow_mem (offLinear_mem K i) (offLinear_mem K j)))
  rwa [sub_add_cancel] at h

theorem offPair_exact (i j : Fin 2) : offPair K i j ∉ (group K).m^3 := by
  intro h
  apply (quad_order K i j).2
  rw [quadTate,tate_polynomial]
  exact cls_mem_F (by rw [off_fixed];exact h)

theorem offLinear_initial (i : Fin 2) : (group K).initial (reductive K).smooth
    (offLinear K i) (offLinear_mem K i) = J K (offLinear K i) :=
  (congrArg ((group K).adicIso (reductive K).smooth)
    ((group K).linearSymbol_mem (offLinear_mem K i)).symm).trans
      ((group K).adicIso_linearSymbol _ _)

theorem offPair_initial (i j : Fin 2) :
    (group K).initial (reductive K).smooth (offPair K i j) (offPair_two K i j) =
      J K (offLinear K i) * J K (offLinear K j) := by
  let hi := offLinear_mem K i
  let hj := offLinear_mem K j
  have h := (term_eq_iff (adic (group K).m) (offPair_two K i j) (mul_pow_mem hi hj)).mpr
    (correction K i j (offPair_two K i j))
  exact (congrArg ((group K).adicIso (reductive K).smooth) h).trans
    (((group K).initial_mul (reductive K).smooth hi hj).trans
      (congrArg₂ (· * ·) (offLinear_initial K i) (offLinear_initial K j)))

theorem mixed_initial :
    (group K).initial (reductive K).smooth (bc K) (offPair_two K 0 1) = u K * v K :=
  offPair_initial K 0 1

end
end CharTwo.PGL2
