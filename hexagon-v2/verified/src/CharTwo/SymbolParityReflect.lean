import CharTwo.SymbolCascadeInvolution
import CharTwo.SymbolCascadeMixed
import CharTwo.VertexRhoParity
import Mathlib.Algebra.Field.ZMod

/-! # Signed root reflections for the parity calculation -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

/-- Consequences of the positive system and cascade used for the congruence. -/
structure Parity (d : F.Data) : Prop where
  signed : d.Signed
  expansion : d.Expansion
  involutive : d.InvolutiveLongest
  reduced : d.NoDouble

def parityPair (d : F.Data) (x a : F.P) : ℤ := Lattice.pair x (d.coroot a)

def paritySign (d : F.Data) (a x : F.P) : ℤ :=
  if d.rootReflection a x ∈ d.roots then 1 else -1

theorem paritySign_sq (d : F.Data) (a x : F.P) :
    d.paritySign a x * d.paritySign a x = 1 := by
  unfold paritySign
  split <;> simp

theorem paritySign_ne (d : F.Data) (a x : F.P) : d.paritySign a x ≠ 0 := by
  unfold paritySign
  split <;> simp

theorem paritySign_cast (d : F.Data) (a x : F.P) : (d.paritySign a x : ZMod 2) = 1 := by
  unfold paritySign
  split <;> simp [CharTwo.neg_eq]

theorem paritySign_orient (d : F.Data) (a x : F.P) :
    d.orient a x = d.paritySign a x • d.rootReflection a x := by
  unfold paritySign orient
  split <;> simp

theorem parityPair_self (ha : a ∈ d.roots) : d.parityPair a a = 2 := (d.reflection _ ha).1

theorem parityPair_left (d : F.Data) (a x y : F.P) :
    d.parityPair (d.orient a x) y =
      d.paritySign a x * (d.parityPair x y - d.parityPair x a * d.parityPair a y) := by
  rw [paritySign_orient,d.reflection_apply]
  simp only [parityPair,smul_pair,sub_pair]

namespace Parity
variable (h : Parity d) {I : Finset F.P}

include h in
theorem orthogonal (ha : a ∈ d.cascade) (hb : b ∈ d.cascade) (hne : a ≠ b) : d.parityPair a b = 0 :=
  h.expansion.orthogonal h.involutive ha hb hne

variable [Infinite K]
include h

theorem right (ha : a ∈ d.roots) (hx : x ∈ d.roots) (y : F.P) :
    d.parityPair y (d.orient a x) =
      d.paritySign a x * (d.parityPair y x - d.parityPair y a * d.parityPair a x) := by
  have hh := h.signed.orient_mem ha hx
  have he := (d.reflectionSymmetry a ha).square y
  change d.rootReflection a (d.rootReflection a y) = y at he
  by_cases hs : d.rootReflection a x ∈ d.roots
  · have hp := (d.reflectionSymmetry a ha).pair hx hs rfl (d.rootReflection a y)
    change Lattice.pair (d.rootReflection a (d.rootReflection a y)) _ = _ at hp
    rw [he,d.reflection_apply a y,sub_pair,smul_pair] at hp
    rw [paritySign,orient,ite_eq_left hs,ite_eq_left hs,one_mul]
    exact hp
  · rw [orient,ite_eq_right hs] at hh
    have hp := (d.reflectionSymmetry a ha).neg.pair hx hh rfl (d.rootReflection a y)
    change Lattice.pair (-d.rootReflection a (d.rootReflection a y)) _ = _ at hp
    rw [he,neg_pair,d.reflection_apply a y,sub_pair,smul_pair] at hp
    rw [paritySign,orient,ite_eq_right hs,ite_eq_right hs,neg_one_mul]
    apply neg_injective
    rw [neg_neg]
    exact hp

theorem mod_right (ha : a ∈ d.roots) (hx : x ∈ d.roots) (y : F.P) :
    (d.parityPair y (d.orient a x) : ZMod 2) =
      d.parityPair y x + (d.parityPair y a : ZMod 2) * d.parityPair a x := by
  rw [h.right ha hx,Int.cast_mul,Int.cast_sub,Int.cast_mul,d.paritySign_cast,one_mul,
    sub_eq_add_neg,CharTwo.neg_eq]

end Parity
end CharTwo.AffineGroup.Flag.Data
