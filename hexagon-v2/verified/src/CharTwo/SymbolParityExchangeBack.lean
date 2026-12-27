import CharTwo.SymbolParityExchange

/-! # The exchange is involutive and preserves the two-direction contribution -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

namespace Parity
variable (h : Parity d) {I : Finset F.P}

theorem odd_axis (hp : d.parityProduct x a = 1 ∨ d.parityProduct x a = 3) :
    (d.parityPair a x : ZMod 2) = 1 := by
  have ht : (d.parityProduct x a : ZMod 2) = 1 := by
    rcases hp with he|he <;> rw [he] <;> decide
  rw [parityProduct,Int.cast_mul] at ht
  exact (binary _).resolve_left fun hz => zero_ne_one (by rw [hz,mul_zero] at ht; exact ht)

include h
variable [Infinite K]

theorem exchange_cross (hne : a ≠ b) (hx : x ∈ d.parityLayer {a,b})
    (ht : d.parityProduct x a = 3) (ho : d.parityProduct x b = 1) :
    d.parityCross a b (d.orient x a) = d.parityCross a b x := by
  obtain ⟨hu,hv⟩ := h.exchange hne hx ht ho
  have ha := (member hx (Finset.mem_insert_self a {b})).1
  have hb := (member hx (show b ∈ ({a,b} : Finset F.P) by simp)).1
  rw [parityCross,parityCross,odd_axis (Or.inl hu),odd_axis (Or.inr hv),odd_axis (Or.inr ht),
    odd_axis (Or.inl ho),paritySide,paritySide,left_three ha ht,h.left_other ha hb hne,
    mul_neg,neg_mul_neg,← mul_assoc,d.paritySign_sq,one_mul]
  have hp : 0 < d.parityPair x a * d.parityPair a x := (show 0 < (3:ℤ) by decide).trans_eq ht.symm
  have hi : 0 < d.parityPair a x * d.parityPair x b ↔ 0 < d.parityPair x a * d.parityPair x b := by
    rw [mul_pos_iff,mul_pos_iff]
    rw [mul_pos_iff] at hp
    omega
  simp only [hi]

theorem exchange_raw (hne : a ≠ b) (hx : x ∈ d.parityLayer {a,b})
    (ht : d.parityProduct x a = 3) (ho : d.parityProduct x b = 1) :
    d.rootReflection (d.orient x a) b = (-d.parityPair b x) • x := by
  have ha := (member hx (Finset.mem_insert_self a {b})).1
  have hb := (member hx (show b ∈ ({a,b} : Finset F.P) by simp)).1
  have he : b + (d.parityPair b x * d.parityPair x a) • a = d.parityPair b x • (x+x) := by
    rw [h.two_sum hne hx,smul_add,smul_smul,smul_smul,mul_comm _ (d.parityPair x b),
      ← parityProduct,ho,one_smul,add_comm]
  rw [d.reflection_apply]
  change b - d.parityPair b (d.orient x a) • d.orient x a = _
  rw [h.right_other ha hb hne (mem_parityLayer.mp hx).1,d.paritySign_orient,d.reflection_apply]
  change b - (d.paritySign x a * (-(d.parityPair b x * d.parityPair x a))) •
    d.paritySign x a • (a - d.parityPair a x • x) = _
  rw [smul_smul,mul_right_comm,d.paritySign_sq,one_mul,neg_smul,sub_neg_eq_add,
    smul_sub,smul_smul,mul_assoc,← parityProduct,ht,← add_sub_assoc,he,← two_smul ℤ,
    smul_smul,← sub_smul]
  congr 1
  ring

theorem exchange_back (hne : a ≠ b) (hx : x ∈ d.parityLayer {a,b})
    (ht : d.parityProduct x a = 3) (ho : d.parityProduct x b = 1) :
    d.orient (d.orient x a) b = x := by
  have hr := (mem_parityLayer.mp hx).1
  rw [orient]
  rw [h.exchange_raw hne hx ht ho]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (show d.parityPair x b * d.parityPair b x = 1
    from ho) with h₁|h₁
  · rw [h₁.2,neg_one_smul,ite_eq_right (h.signed.asymmetric hr),neg_neg]
  rw [h₁.2,neg_neg,one_smul,ite_eq_left hr]

end Parity
end CharTwo.AffineGroup.Flag.Data
