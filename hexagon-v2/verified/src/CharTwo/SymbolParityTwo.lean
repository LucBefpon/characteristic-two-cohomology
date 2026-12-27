import CharTwo.SymbolParityExchangeBack

/-! # Cancellation on two directions, including the unequal-length case -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

def paritySwap (d : F.Data) (a b x : F.P) : F.P :=
  if d.parityProduct x a = 3 then d.orient x a else d.orient x b

namespace Parity
variable (h : Parity d) {I : Finset F.P}
variable [Infinite K]
include h

theorem swap_pair (hne : a ≠ b) (hx : x ∈ d.parityLayer {a,b})
    (hc : d.parityCross a b x ≠ 0) :
    d.paritySwap a b x ∈ d.parityLayer {a,b} ∧
    d.paritySwap a b x ≠ x ∧
    d.parityCross a b (d.paritySwap a b x) = d.parityCross a b x ∧
    d.paritySwap a b (d.paritySwap a b x) = x := by
  rcases h.split_product hne hx hc with ⟨ht,ho⟩|⟨ht,ho⟩
  · have he := (h.exchange hne hx ht ho).1
    rw [paritySwap,ite_eq_left ht]
    exact ⟨h.exchange_mem hne hx ht ho,fun hz => by rw [hz,ht] at he; omega,
      h.exchange_cross hne hx ht ho,by
        rw [paritySwap,ite_eq_right (by omega : d.parityProduct (d.orient x a) a ≠ 3),
          h.exchange_back hne hx ht ho]⟩
  have hs : x ∈ d.parityLayer {b,a} := by rwa [Finset.pair_comm]
  have he := (h.exchange hne.symm hs ht ho).2
  rw [paritySwap,ite_eq_right (by omega : d.parityProduct x a ≠ 3)]
  refine ⟨?_,fun hz => by rw [hz,ho] at he; omega,?_,?_⟩
  · rw [Finset.pair_comm]
    exact h.exchange_mem hne.symm hs ht ho
  · rw [cross_comm d a b,cross_comm d a b x,h.exchange_cross hne.symm hs ht ho]
  rw [paritySwap,ite_eq_left he,h.exchange_back hne.symm hs ht ho]

theorem cross_zero (hne : a ≠ b) :
    ∑ x ∈ d.parityLayer {a,b}, d.parityCross a b x = 0 := by
  let g (x : F.P) := if d.parityCross a b x = 0 then x else d.paritySwap a b x
  apply Finset.sum_involution (fun x _ => g x)
  · intro x hx
    by_cases hc : d.parityCross a b x = 0
    · rw [show g x = x from ite_eq_left hc,CharTwo.add_self_eq_zero]
    rw [show g x = _ from ite_eq_right hc,(h.swap_pair hne hx hc).2.2.1,CharTwo.add_self_eq_zero]
  · intro x hx hc
    rw [show g x = _ from ite_eq_right hc]
    exact (h.swap_pair hne hx hc).2.1
  · intro x hx
    unfold g
    split
    · exact hx
    · exact (h.swap_pair hne hx (by assumption)).1
  intro x hx
  by_cases hc : d.parityCross a b x = 0
  · rw [show g x = x from ite_eq_left hc,show g x = x from ite_eq_left hc]
  obtain ⟨_,_,he,hg⟩ := h.swap_pair hne hx hc
  simp only [g,ite_eq_right hc,he,hg]

theorem layer_sum (I : Finset F.P) (y : F.P) :
    ∑ x ∈ d.parityLayer I, (d.parityPair y x : ZMod 2) = 0 := by
  by_cases hn : (d.parityLayer I).Nonempty
  · have hi := h.multiple hn.choose_spec
    by_cases ht : 2 < I.card
    · exact h.three ht y
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (show I.card = 2 by omega)
    rw [h.correction (Finset.mem_insert_self a {b}) (by simp : b ∈ ({a,b} : Finset F.P)) hab,
      h.cross_zero hab,zero_mul]
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]

end Parity
end CharTwo.AffineGroup.Flag.Data
