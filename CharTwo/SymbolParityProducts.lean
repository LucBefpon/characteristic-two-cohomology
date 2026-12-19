import CharTwo.SymbolParityCorrection

/-! # The two directions left by the parity count -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

def parityProduct (d : F.Data) (x a : F.P) : ℤ := d.parityPair x a * d.parityPair a x

namespace Parity
variable (h : Parity d) {I : Finset F.P}

theorem cross_comm (d : F.Data) (a b x : F.P) : d.parityCross a b x = d.parityCross b a x := by
  rw [parityCross,parityCross,paritySide,paritySide,mul_comm (d.parityPair x a),mul_right_comm]

theorem cross_ne (hx : d.parityCross a b x ≠ 0) :
    (d.parityPair a x : ZMod 2) ≠ 0 ∧ (d.parityPair b x : ZMod 2) ≠ 0 := by
  rw [parityCross,mul_ne_zero_iff,mul_ne_zero_iff] at hx
  exact ⟨hx.1.2,hx.2⟩

theorem axis_even (ha : d.parityProduct x a = 2) (hx : (d.parityPair a x : ZMod 2) ≠ 0) :
    ∃ n : ℤ, d.parityPair x a = 2*n ∧ n ≠ 0 := by
  have hz : (d.parityPair x a : ZMod 2) = 0 := by
    apply (mul_eq_zero.mp (show (d.parityPair x a : ZMod 2) * d.parityPair a x = 0 by
      rw [← Int.cast_mul,show d.parityPair x a * d.parityPair a x = 2 from ha]
      decide)).resolve_right hx
  obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  rw [Nat.cast_ofNat] at hn
  refine ⟨n,hn,?_⟩
  rintro rfl
  rw [parityProduct,hn,mul_zero,zero_mul] at ha
  omega

include h

theorem two_sum (hab : a ≠ b) (hx : x ∈ d.parityLayer {a,b}) :
    x + x = d.parityPair x a • a + d.parityPair x b • b := by
  obtain ⟨_,hg,_,hs⟩ := mem_parityLayer.mp hx
  rw [h.support_sum hg,hs,Finset.sum_pair hab]

theorem sum_products (hab : a ≠ b) (hx : x ∈ d.parityLayer {a,b}) :
    d.parityProduct x a + d.parityProduct x b = 4 := by
  have he := congrArg (fun z => Lattice.pair z (d.coroot x)) (h.two_sum hab hx)
  rw [add_pair,add_pair,smul_pair,smul_pair,(d.reflection x (mem_parityLayer.mp hx).1).1] at he
  exact he.symm

variable [Infinite K]

omit h in
theorem product_positive (hx : x ∈ d.parityLayer I) (ha : a ∈ I) :
    0 < d.parityProduct x a := by
  obtain ⟨ha',hn⟩ := member hx ha
  have hr := (mem_parityLayer.mp hx).1
  have hs := d.pair_positive_iff hr (d.recursion.subset ha')
  have hz := d.pair_zero_iff hr (d.recursion.subset ha')
  unfold parityProduct parityPair
  unfold parityPair at hn
  rcases lt_or_gt_of_ne hn with hl|hp
  · exact mul_pos_of_neg_of_neg hl (by omega)
  · exact mul_pos hp (hs.mp hp)

theorem no_even (hab : a ≠ b) (hx : x ∈ d.parityLayer {a,b}) (hc : d.parityCross a b x ≠ 0) :
    d.parityProduct x a ≠ 2 := by
  intro he
  have ht := h.sum_products hab hx
  obtain ⟨m,hm,hm'⟩ := axis_even he (cross_ne hc).1
  obtain ⟨n,hn,hn'⟩ := axis_even (by omega : d.parityProduct x b = 2) (cross_ne hc).2
  have hf := h.two_sum hab hx
  rw [hm,hn,mul_smul,mul_smul,← smul_add,← two_smul ℤ] at hf
  have hg := smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0) hf
  have ha := (member hx (Finset.mem_insert_self a {b})).1
  have hb := (member hx (show b ∈ ({a,b} : Finset F.P) by simp)).1
  exact h.signed.no_mix (Finset.Subset.refl _) d.recursion ha hb hab hm' hn'
    (hg ▸ (mem_parityLayer.mp hx).1)

theorem split_product (hab : a ≠ b) (hx : x ∈ d.parityLayer {a,b})
    (hc : d.parityCross a b x ≠ 0) :
    (d.parityProduct x a = 3 ∧ d.parityProduct x b = 1) ∨
      (d.parityProduct x b = 3 ∧ d.parityProduct x a = 1) := by
  have hp := product_positive hx (Finset.mem_insert_self a {b})
  have hq := product_positive hx (show b ∈ ({a,b} : Finset F.P) by simp)
  have ht := h.sum_products hab hx
  have hn := h.no_even hab hx hc
  omega

end Parity
end CharTwo.AffineGroup.Flag.Data
