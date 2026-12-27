import CharTwo.SymbolSLSymbols

/-!
# The correction b³ + a + e ↦ b³

The two displayed representatives have different exact orders in the
coordinate ring. The sharp order in the Tate quotient is three.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open Symbol MvPolynomial
variable (K : Type) [Field K] [CharP K 2]

def clean : Fixed K := ⟨b K ^ 3,by
  change (group K).σ (b K ^ 3) = b K ^ 3
  rw [map_pow,σ_b]⟩

def raw : Fixed K := ⟨b K ^ 3 + a K + e K,by
  change (group K).σ (b K ^ 3 + a K + e K) = b K ^ 3 + a K + e K
  rw [map_add,map_add,map_pow,σ_b,σ_a,σ_e,add_right_comm]⟩

theorem same_tate : cls (group K).σ.toRingHom (raw K) = cls (group K).σ.toRingHom (clean K) := by
  rw [cls_eq_iff]
  refine ⟨a K,?_⟩
  change a K + (group K).σ (a K) = b K^3 + a K + e K - b K^3
  rw [σ_a,add_assoc,add_sub_cancel_left]

theorem clean_tate : cls (group K).σ.toRingHom (clean K) = tate K (X 0 ^ 3) := by
  rw [tate_apply]
  apply congrArg (cls _)
  apply Subtype.ext
  change b K ^ 3 = bc K (X 0 ^ 3)
  rw [map_pow,bc_b]

theorem clean_order : (clean K).val ∈ (group K).m^3 := Ideal.pow_mem_pow (b_mem K) _

theorem clean_exact :
    cls (group K).σ.toRingHom (clean K) ∈ (group K).F 3 ∧
    cls (group K).σ.toRingHom (clean K) ∉ (group K).F 4 := by
  rw [clean_tate]
  have hd : (X 0 ^ 3 : P K).IsHomogeneous 3 := (isHomogeneous_X K _).pow 3
  exact tate_exact K hd (pow_ne_zero _ (X_ne_zero _))

theorem no_raise (w : Fixed K)
    (he : cls (group K).σ.toRingHom w = cls (group K).σ.toRingHom (raw K)) :
    w.val ∉ (group K).m^4 :=
  fun hw => (clean_exact K).2 ⟨w,hw,he.trans (same_tate K)⟩

theorem raw_order : (raw K).val ∈ (group K).m^2 := by
  change b K^3 + a K + e K ∈ _
  rw [add_assoc]
  exact add_mem (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) (clean_order K)) (trace_order K)

theorem raw_initial : init K (raw K).val (raw_order K) = h K^2 + u K*v K := by
  refine (init_mod K (y := t K) (hy := trace_order K) ?_).trans (trace_initial K)
  change b K^3 + a K + e K - (a K + e K) ∈ _
  rw [add_assoc,add_sub_cancel_right]
  exact clean_order K

theorem raw_exact : (raw K).val ∉ (group K).m^3 :=
  fun h₃ => quadratic_ne K ((raw_initial K).symm.trans ((init_zero K _).mpr h₃))

theorem raw_boundary : init K (raw K).val (raw_order K) = (group K).polyD.d (h K) :=
  (raw_initial K).trans (d_h K).symm

theorem clean_initial : init K (clean K).val (clean_order K) = u K^3 := by
  have hb := order_one K (b_mem K)
  refine (init_eq K (y := b K * b K * b K)
    (hy := mul_pow_mem (mul_pow_mem hb hb) hb) (pow_succ (b K) 2 |>.trans
      (congrArg (· * b K) (pow_two _)))).trans ?_
  rw [init_mul K (mul_pow_mem hb hb) hb,init_mul K hb hb,pow_succ,pow_two]
  have hu : init K (b K) hb = u K := jet_initial K hb
  rw [hu]

theorem clean_class :
    (group K).polyD.cls ((group K).initialCycle (reductive K).smooth (clean K) (clean_order K)) =
      (group K).polyD.cls (z K 0) ^ 3 := by
  rw [← map_pow]
  exact congrArg _ (Subtype.ext (clean_initial K))

theorem clean_class_nonzero : (group K).polyD.cls (z K 0) ^ 3 ≠ 0 := by
  rw [← representative K 0,← map_pow,← map_pow]
  exact (group K).extComparison.map_ne_zero_iff.mpr
    ((cohomology K).map_ne_zero_iff.mpr (pow_ne_zero _ (X_ne_zero _)))

end
end CharTwo.SL2
