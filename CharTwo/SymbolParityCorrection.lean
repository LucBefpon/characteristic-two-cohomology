import CharTwo.SymbolParityLayer

/-! # Reduction to a sign count for two cascade directions -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

def paritySide (d : F.Data) (a b x : F.P) : ZMod 2 :=
  if 0 < d.parityPair x a * d.parityPair x b then 1 else 0

def parityCross (d : F.Data) (a b x : F.P) : ZMod 2 :=
  d.paritySide a b x * d.parityPair a x * d.parityPair b x

namespace Parity
variable (h : Parity d) {I : Finset F.P}

theorem binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

include h

theorem side_flip (hx : x ∈ d.parityLayer I) (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) :
    d.paritySide a b (d.orient a x) = d.paritySide a b x + 1 := by
  obtain ⟨ha',ha₀⟩ := member hx ha
  obtain ⟨hb',hb₀⟩ := member hx hb
  rw [paritySide,paritySide,axis ha',h.across ha' hb' hne,mul_mul_mul_comm,
    d.paritySign_sq,one_mul,neg_mul]
  rcases lt_or_gt_of_ne (mul_ne_zero ha₀ hb₀) with hn|hp
  · rw [ite_eq_left (neg_pos.mpr hn),ite_eq_right (not_lt.mpr hn.le),zero_add]
  · rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr hp.le)),ite_eq_left hp,CharTwo.add_self_eq_zero]

variable [Infinite K]

theorem cross_flip (hx : x ∈ d.parityLayer I) (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) :
    d.parityCross a b (d.orient a x) =
      d.parityCross a b x + d.parityPair a x * (d.parityPair b x : ZMod 2) := by
  rw [parityCross,parityCross,h.side_flip hx ha hb hne,h.reflect_cast hx ha ha,
    h.reflect_cast hx ha hb,add_mul,one_mul,add_mul]

theorem cross_stable (hx : x ∈ d.parityLayer I) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (hac : a ≠ c) (hbc : b ≠ c) :
    d.parityCross a b (d.orient c x) = d.parityCross a b x := by
  obtain ⟨hc',_⟩ := member hx hc
  rw [parityCross,parityCross,h.reflect_cast hx hc ha,h.reflect_cast hx hc hb,
    paritySide,paritySide,h.across hc' (member hx ha).1 hac.symm,
    h.across hc' (member hx hb).1 hbc.symm,mul_mul_mul_comm,d.paritySign_sq,one_mul]

theorem select (hb : b ∈ I) (y : F.P) :
    ∑ x ∈ d.parityLayer I, (d.parityPair y x : ZMod 2) =
      ∑ x ∈ d.parityLayer I, (d.parityPair b x : ZMod 2) * d.parityPair y x := by
  have hz := h.reflect_sum hb (fun x => (d.parityPair y x : ZMod 2) -
      d.parityPair b x * (d.parityPair y x : ZMod 2)) (by
    intro x hx
    rw [h.mod_right (d.recursion.subset (member hx hb).1) (mem_parityLayer.mp hx).1 y,
      h.reflect_cast hx hb hb]
    rcases binary (d.parityPair b x) with he|he <;> simp [he])
  rw [Finset.sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

theorem correction (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) (y : F.P) :
    ∑ x ∈ d.parityLayer I, (d.parityPair y x : ZMod 2) =
      (∑ x ∈ d.parityLayer I, d.parityCross a b x) * d.parityPair y a := by
  have hz := h.reflect_sum ha (fun x => (d.parityPair b x : ZMod 2) * d.parityPair y x -
      d.parityCross a b x * d.parityPair y a) (by
    intro x hx
    rw [h.mod_right (d.recursion.subset (member hx ha).1) (mem_parityLayer.mp hx).1 y,
      h.reflect_cast hx ha hb,h.cross_flip hx ha hb hne]
    ring)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hz
  exact (h.select hb y).trans (sub_eq_zero.mp hz)

theorem three (hi : 2 < I.card) (y : F.P) :
    ∑ x ∈ d.parityLayer I, (d.parityPair y x : ZMod 2) = 0 := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hi
  rw [h.correction ha hb hab,h.reflect_sum hc _ (fun _ hx =>
    h.cross_stable hx ha hb hc hac hbc),zero_mul]

end Parity
end CharTwo.AffineGroup.Flag.Data
