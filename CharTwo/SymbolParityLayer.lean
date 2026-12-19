import CharTwo.SymbolParitySupport

/-! # Reflections act without fixed points on each nontrivial support -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

namespace Parity
variable (h : Parity d) {I : Finset F.P}

theorem axis (ha : a ∈ d.cascade) (x : F.P) : d.parityPair (d.orient a x) a =
    d.paritySign a x * (-d.parityPair x a) := by
  rw [d.parityPair_left,parityPair_self (d.recursion.subset ha)]
  congr 1
  omega

theorem gamma (ha : a ∈ d.Γ) (hx : x ∈ d.Γ) : d.orient a x ∈ d.Γ := by
  rw [d.paritySign_orient,d.reflection_apply]
  exact d.Γ.smul_mem _ (d.Γ.sub_mem hx (d.Γ.smul_mem _ ha))

include h

theorem across (ha : a ∈ d.cascade) (hb : b ∈ d.cascade) (hne : a ≠ b) (x : F.P) :
    d.parityPair (d.orient a x) b = d.paritySign a x * d.parityPair x b := by
  rw [d.parityPair_left,h.orthogonal ha hb hne,mul_zero,sub_zero]

theorem same_support (ha : a ∈ d.cascade) (x : F.P) :
    d.paritySupport (d.orient a x) = d.paritySupport x := by
  ext b
  rw [mem_paritySupport,mem_paritySupport]
  apply and_congr_right
  intro hb
  by_cases he : a = b
  · subst b
    rw [axis ha]
    simp only [ne_eq,mul_eq_zero,d.paritySign_ne,false_or,neg_eq_zero]
  rw [h.across ha hb he]
  simp only [ne_eq,mul_eq_zero,d.paritySign_ne,false_or]

variable [Infinite K]

theorem reflect (hx : x ∈ d.parityLayer I) (ha : a ∈ I) : d.orient a x ∈ d.parityLayer I := by
  have ha' := (member hx ha).1
  obtain ⟨hr,hg,_,hs⟩ := mem_parityLayer.mp hx
  exact h.in_layer (h.multiple hx) (h.signed.orient_mem (d.recursion.subset ha') hr)
    (gamma (h.expansion.root_gamma h.involutive a ha') hg) ((h.same_support ha' x).trans hs)

theorem reflect_ne (hx : x ∈ d.parityLayer I) (ha : a ∈ I) : d.orient a x ≠ x := by
  obtain ⟨ha',hn⟩ := member hx ha
  obtain ⟨hr,_,hc,_⟩ := mem_parityLayer.mp hx
  intro he
  unfold orient at he
  split at he
  · have ht := congrArg (fun z => Lattice.pair z (d.coroot a)) he
    rw [d.reflection_apply,sub_pair,smul_pair,(d.reflection _ (d.recursion.subset ha')).1] at ht
    unfold parityPair at hn
    omega
  exact hc ((h.reduced.reflection_axis h.signed.positive (d.recursion.subset ha') hr he) ▸ ha')

omit [Infinite K] in
theorem reflect_twice (hx : x ∈ d.parityLayer I) (ha : a ∈ I) : d.orient a (d.orient a x) = x :=
  h.signed.orient_twice (d.recursion.subset (member hx ha).1) (mem_parityLayer.mp hx).1

theorem reflect_cast (hx : x ∈ d.parityLayer I) (ha : a ∈ I) (hb : b ∈ I) :
    (d.parityPair b (d.orient a x) : ZMod 2) = d.parityPair b x := by
  have ha' := (member hx ha).1
  rw [h.mod_right (d.recursion.subset ha') (mem_parityLayer.mp hx).1]
  by_cases he : b = a
  · subst b
    rw [parityPair_self (d.recursion.subset ha'),Int.cast_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul,add_zero]
  rw [h.orthogonal (member hx hb).1 ha' he,Int.cast_zero,zero_mul,add_zero]

theorem reflect_sum (ha : a ∈ I) (f : F.P → ZMod 2)
    (hf : ∀ x ∈ d.parityLayer I, f (d.orient a x) = f x) :
    ∑ x ∈ d.parityLayer I, f x = 0 :=
  Finset.sum_involution (fun x _ => d.orient a x)
    (fun x hx => by rw [hf x hx,CharTwo.add_self_eq_zero])
    (fun _ hx _ => h.reflect_ne hx ha)
    (fun _ hx => h.reflect hx ha) (fun _ hx => h.reflect_twice hx ha)

end Parity
end CharTwo.AffineGroup.Flag.Data
