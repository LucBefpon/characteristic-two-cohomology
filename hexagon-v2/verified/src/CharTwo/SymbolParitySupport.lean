import CharTwo.SymbolParityReflect

/-! # The support of a self-dual root on the cascade -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

def paritySupport (d : F.Data) (x : F.P) : Finset F.P :=
  d.cascade.filter fun a => d.parityPair x a ≠ 0

def parityFixed (d : F.Data) : Finset F.P :=
  d.roots.filter fun x => x = -d.w₀ x

def parityLayer (d : F.Data) (I : Finset F.P) : Finset F.P :=
  (d.parityFixed \ d.cascade).filter fun x => d.paritySupport x = I

theorem mem_paritySupport :
    a ∈ d.paritySupport x ↔ a ∈ d.cascade ∧ d.parityPair x a ≠ 0 := Finset.mem_filter

theorem mem_parityFixed : x ∈ d.parityFixed ↔ x ∈ d.roots ∧ x ∈ d.Γ := by
  rw [parityFixed,Finset.mem_filter,d.mem_Γ]

theorem mem_parityLayer {I : Finset F.P} : x ∈ d.parityLayer I ↔
    x ∈ d.roots ∧ x ∈ d.Γ ∧ x ∉ d.cascade ∧ d.paritySupport x = I := by
  rw [parityLayer,Finset.mem_filter,Finset.mem_sdiff,mem_parityFixed,and_assoc,and_assoc]

namespace Parity
variable (h : Parity d) {I : Finset F.P}

theorem member (hx : x ∈ d.parityLayer I) (ha : a ∈ I) :
    a ∈ d.cascade ∧ d.parityPair x a ≠ 0 := by
  rw [← (mem_parityLayer.mp hx).2.2.2] at ha
  exact mem_paritySupport.mp ha

include h

theorem support_sum (hx : x ∈ d.Γ) :
    x + x = ∑ a ∈ d.paritySupport x, d.parityPair x a • a := by
  rw [h.expansion.twice hx]
  exact (Finset.sum_subset (Finset.filter_subset _ _)
    (fun a ha hn => by
      have hz : d.parityPair x a = 0 := by
        by_contra he
        exact hn (mem_paritySupport.mpr ⟨ha,he⟩)
      change d.parityPair x a • a = 0
      rw [hz,zero_smul])).symm

theorem singleton (ha : a ∈ d.cascade) : d.paritySupport a = {a} := by
  ext b
  rw [mem_paritySupport,Finset.mem_singleton]
  constructor
  · rintro ⟨hb,hb'⟩
    exact Classical.byContradiction fun he => hb' (h.orthogonal ha hb (Ne.symm he))
  · rintro rfl
    exact ⟨ha,by rw [parityPair_self (d.recursion.subset ha)]; decide⟩

theorem in_layer (hi : 1 < I.card) (hx : x ∈ d.roots) (hg : x ∈ d.Γ)
    (hs : d.paritySupport x = I) : x ∈ d.parityLayer I := by
  refine mem_parityLayer.mpr ⟨hx,hg,?_,hs⟩
  intro hc
  rw [← hs,h.singleton hc,Finset.card_singleton] at hi
  exact (lt_irrefl _) hi

variable [Infinite K]

theorem multiple (hx : x ∈ d.parityLayer I) : 1 < I.card := by
  obtain ⟨hr,hg,hc,hs⟩ := mem_parityLayer.mp hx
  have he := h.support_sum hg
  rw [hs] at he
  obtain ⟨a,ha⟩ : I.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at he
    have hp := h.signed.positive _ hr
    have hn := congrArg (fun z => Lattice.pair z d.twiceRho) he
    rw [add_pair,zero_pair] at hn
    change d.height x + d.height x = 0 at hn
    omega
  by_contra! hn
  have hI : I = {a} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨ha,fun b hb => Finset.card_le_one.mp hn b hb a ha⟩
  rw [hI,Finset.sum_singleton] at he
  have ha' := (member hx ha).1
  have hax : -d.rootReflection a x = x := by
    rw [d.reflection_apply,neg_sub,sub_eq_iff_eq_add]
    exact he.symm
  exact hc ((h.reduced.reflection_axis h.signed.positive (d.recursion.subset ha') hr hax) ▸ ha')

end Parity
end CharTwo.AffineGroup.Flag.Data
