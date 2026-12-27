import CharTwo.SymbolParityProducts

/-! # Exchanging the two unequal Cartan products by reflection -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

namespace Parity
variable (h : Parity d) {I : Finset F.P}

theorem left_three (ha : a ∈ d.cascade) (ht : d.parityProduct x a = 3) :
    d.parityPair (d.orient x a) a = -d.paritySign x a := by
  rw [d.parityPair_left,parityPair_self (d.recursion.subset ha),mul_comm (d.parityPair a x),
    ← parityProduct,ht]
  omega

include h

theorem left_other (ha : a ∈ d.cascade) (hb : b ∈ d.cascade) (hne : a ≠ b) (x : F.P) :
    d.parityPair (d.orient x a) b =
      d.paritySign x a * (-(d.parityPair a x * d.parityPair x b)) := by
  rw [d.parityPair_left,h.orthogonal ha hb hne,zero_sub]

variable [Infinite K]

theorem right_three (ha : a ∈ d.cascade) (hx : x ∈ d.roots) (ht : d.parityProduct x a = 3) :
    d.parityPair a (d.orient x a) = -d.paritySign x a := by
  rw [h.right hx (d.recursion.subset ha),parityPair_self (d.recursion.subset ha),
    mul_comm (d.parityPair a x),← parityProduct,ht]
  omega

theorem right_other (ha : a ∈ d.cascade) (hb : b ∈ d.cascade) (hne : a ≠ b) (hx : x ∈ d.roots) :
    d.parityPair b (d.orient x a) =
      d.paritySign x a * (-(d.parityPair b x * d.parityPair x a)) := by
  rw [h.right hx (d.recursion.subset ha),h.orthogonal hb ha hne.symm,zero_sub]

theorem exchange (hne : a ≠ b) (hx : x ∈ d.parityLayer {a,b}) (ht : d.parityProduct x a = 3)
    (ho : d.parityProduct x b = 1) :
    d.parityProduct (d.orient x a) a = 1 ∧ d.parityProduct (d.orient x a) b = 3 := by
  have ha := (member hx (Finset.mem_insert_self a {b})).1
  have hb := (member hx (show b ∈ ({a,b} : Finset F.P) by simp)).1
  have hr := (mem_parityLayer.mp hx).1
  constructor
  · rw [parityProduct,left_three ha ht,h.right_three ha hr ht,neg_mul_neg,d.paritySign_sq]
  rw [parityProduct,h.left_other ha hb hne,h.right_other ha hb hne hr,
    mul_mul_mul_comm,d.paritySign_sq,one_mul,neg_mul_neg,← mul_one 3,← ht,← ho]
  unfold parityProduct
  ring

theorem exchange_mem (hne : a ≠ b) (hx : x ∈ d.parityLayer {a,b}) (ht : d.parityProduct x a = 3)
    (ho : d.parityProduct x b = 1) : d.orient x a ∈ d.parityLayer {a,b} := by
  have ha := (member hx (Finset.mem_insert_self a {b})).1
  have hb := (member hx (show b ∈ ({a,b} : Finset F.P) by simp)).1
  obtain ⟨hr,hg,_,hs⟩ := mem_parityLayer.mp hx
  obtain ⟨hu,hv⟩ := h.exchange hne hx ht ho
  refine h.in_layer (h.multiple hx) (h.signed.orient_mem hr (d.recursion.subset ha))
    (gamma hg (h.expansion.root_gamma h.involutive a ha)) ?_
  ext c
  rw [mem_paritySupport]
  constructor
  · rintro ⟨hc,hc'⟩
    by_contra hn
    have hz : d.parityPair x c = 0 := by
      by_contra hp
      exact hn (hs ▸ mem_paritySupport.mpr ⟨hc,hp⟩)
    have hn' : a ≠ c := fun he => hn (he ▸ Finset.mem_insert_self a {b})
    exact hc' (by rw [h.left_other ha hc hn',hz,mul_zero,neg_zero,mul_zero])
  intro hc
  rcases Finset.mem_insert.mp hc with rfl|he
  · exact ⟨ha,fun hz => by rw [parityProduct,hz,zero_mul] at hu; omega⟩
  have he' := Finset.mem_singleton.mp he
  subst c
  exact ⟨hb,fun hz => by rw [parityProduct,hz,zero_mul] at hv; omega⟩

end Parity
end CharTwo.AffineGroup.Flag.Data
