import CharTwo.FamilyTwisted

/-!
# The initial differential of the relative comparison

The specialization homomorphism is a chain map. Specializing the
transfer before dividing by the parameter would instead give zero.
-/
namespace CharTwo.Symbol.Tangent
noncomputable section
open Family
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} (h : Tangent s m)


variable [CharP A 2]

theorem operator_one : h.operator K 1 = 0 :=
  (h.operator_zero_iff K 1).mpr (map_one _)

theorem operator_t (x : Rees K (adic m)) :
    h.operator K (t K (adic m) * x) = t K (adic m) * h.operator K x := by
  rw [← (filtration K (adic m)).polynomial_X,map_smul,Increasing.polynomial_X]

theorem operator_lift_fixed {q : ℕ} (a : Frontier.Tate.fixedRing s) (ha : a.val ∈ m ^ q) :
    h.operator K (liftTerm K (adic m) q a.val ha) = 0 := by
  rw [h.operator_lift K ha]
  apply Subtype.ext
  rw [liftTerm_val,transfer_apply,Frontier.Tate.fixedRing_eq,CharTwo.add_self_eq_zero,
    AddMonoidAlgebra.single_zero]
  rfl

theorem special_operator (x : Rees K (adic m)) :
    h.delta (special K (adic m) x) = special K (adic m) (h.operator K x) := by
  induction x using Family.induction K (adic m) with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | term i x hx =>
    by_cases hi : 0 < i
    · have hd : t K (adic m) ∣ mon K (adic m) i x hx := by
        rw [← (filtration K (adic m)).proj_zero_iff]
        apply ((filtration K (adic m)).term_zero_iff ⟨x,hx⟩).mpr
        change x ∈ adic m (-(i-1)).toNat
        rw [show (-(i-1)).toNat = 0 by omega]
        exact mem_zero (adic m) _
      obtain ⟨b,hb⟩ := hd
      rw [hb,h.operator_t K,(special_zero K _ _).mpr (dvd_mul_right _ _),
        (special_zero K _ _).mpr (dvd_mul_right _ _),map_zero]
    · have he : mon K (adic m) i x hx = liftTerm K (adic m) (-i).toNat x hx :=
        mon_congr K (adic m) (i := i) (j := -((-i).toNat : ℤ)) (by omega) rfl
      rw [he,special_lift,h.delta_term,h.operator_lift K hx,special_lift]

end
end CharTwo.Symbol.Tangent
