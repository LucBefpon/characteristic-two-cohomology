import CharTwo.SymbolPGLOrder

/-!
# The three degree-two generators, as Tate symbols and derived classes

In particular the mixed generator is represented by the fixed function
bc, and its restriction to SL₂ is the product of the two degree-one classes.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

def quadratic (i j : Fin 2) : E K := ⟨_,XX K i j⟩
def quadClass (i j : Fin 2) : (group K).FirstExt := (cohomology K).symm (quadratic K i j)
def quadTate (i j : Fin 2) : (group K).T := (tate K).symm (quadratic K i j)

omit [CharP K 2] in
theorem quad_hom (i j : Fin 2) : (quadratic K i j).val.IsHomogeneous 2 :=
  (isHomogeneous_X K i).mul (isHomogeneous_X K j)

theorem quad_degree (i j : Fin 2) : quadClass K i j ∈ (group K).FirstExtq 2 := by
  rw [degree,←cohomology_val,quadClass,AlgEquiv.apply_symm_apply]
  exact quad_hom K i j

theorem quad_value (i j : Fin 2) : value K (quadClass K i j) = X i * X j :=
  congrArg Subtype.val ((cohomology K).apply_symm_apply (quadratic K i j))

theorem quad_ne (i j : Fin 2) : quadClass K i j ≠ 0 := by
  intro h
  have he := quad_value K i j
  rw [h,map_zero] at he
  exact mul_ne_zero (X_ne_zero _) (X_ne_zero _) he.symm

theorem quad_pull (i j : Fin 2) :
    (projection K).pullExt (quadClass K i j) =
    SL2.cohomology K (X i) * SL2.cohomology K (X j) := by
  rw [pullExt,quad_value,map_mul]

theorem quad_order (i j : Fin 2) :
    quadTate K i j ∈ (group K).F 2 ∧ quadTate K i j ∉ (group K).F 3 :=
  order_exact K _ (quad_hom K i j) (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

theorem quad_symbol (i j : Fin 2) : (maps K).symbol
    (Symbol.term (group K).F 2 (quadTate K i j) (quad_order K i j).1) = quadClass K i j :=
  symbol_hom K _ (quad_hom K i j) _

theorem quad_relation : quadClass K 0 1 ^ 2 = quadClass K 0 0 * quadClass K 1 1 := by
  apply value_injective K
  rw [map_pow,map_mul,quad_value,quad_value,quad_value,mul_pow,pow_two,pow_two]

theorem mixed_fixed : (fixedPoly K (quadratic K 0 1)).val = bc K := by
  apply incl_injective K
  change SL2.bc K (X 0 * X 1) = SL2.b K * SL2.c K
  rw [map_mul,SL2.bc_b,SL2.bc_c]

theorem mixed_tate : quadTate K 0 1 =
    cls (group K).σ.toRingHom (fixedPoly K (quadratic K 0 1)) :=
  tate_polynomial K _

theorem mixed_tate_value : ((maps K).tate (quadTate K 0 1)).val =
    Inversion.restrict (group K).σ (bc K) := by
  rw [mixed_tate,(maps K).fixed,mixed_fixed]

theorem mixed_value : ((maps K).cup (quadClass K 0 1)).val = res K (u K) * res K (v K) := by
  have he : planeMap K (res K (u K) * res K (v K)) = U K * V K := by
    rw [map_mul,plane_u,plane_v]
  exact (plane K).injective ((quad_value K 0 1).trans he.symm)

theorem mixed_representative : (group K).extComparison (quadClass K 0 1) =
    (D K).cls ⟨u K * v K,uv_cycle K⟩ := by
  apply (AlgEquiv.eq_symm_apply (group K).extComparison).mp
  apply value_injective K
  rw [quad_value,value_cycle]
  change _ = readPlane K (u K * v K)
  rw [map_mul,off_u,off_v]

theorem mixed_nonsquare : ((maps K).cup (quadClass K 0 1)).val ∉ squares K (N K) := by
  rw [mixed_value]
  exact cone_uv_not_squares K

theorem mixed_square_on_SL : (projection K).pullN ((maps K).cup (quadClass K 0 1)).val =
    (S K).polyD.restrict (SL2.h K)^2 := by
  rw [mixed_value,map_mul,←from_U,←from_V,pullN_U,pullN_V]
  exact SL2.square_on_cone K

theorem squares_strict : squares K (N K) < invariants K := by
  apply lt_of_le_of_ne ((group K).coneAction (reductive K).smooth).squares_le
  intro h
  apply mixed_nonsquare K
  rw [h]
  exact ((maps K).cup (quadClass K 0 1)).prop

end
end CharTwo.PGL2
