import CharTwo.SymbolParityTwo

/-! # Height and degree have equal parity on the whole self-dual character lattice -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

namespace Parity
variable (h : Parity d) {I : Finset F.P}
variable [Infinite K]
include h

theorem height_root (ha : a ∈ d.roots) : (d.height a : ZMod 2) = 0 := by
  rw [d.height_sum,Int.cast_sum]
  change ∑ b ∈ d.roots, (d.parityPair a b : ZMod 2) = 0
  apply Finset.sum_involution (fun b _ => d.orient a b) _ _
    (fun _ hb => h.signed.orient_mem ha hb) (fun _ hb => h.signed.orient_twice ha hb)
  · intro b hb
    rw [h.mod_right ha hb,parityPair_self ha,Int.cast_ofNat,show (2 : ZMod 2) = 0 by decide,
      zero_mul,add_zero,CharTwo.add_self_eq_zero]
  intro b hb hn he
  by_cases hp : d.rootReflection a b ∈ d.roots
  · rw [orient,ite_eq_left hp] at he
    have hz := congrArg (fun z => Lattice.pair z (d.coroot a)) he
    rw [d.reflection_apply,sub_pair,smul_pair,(d.reflection _ ha).1] at hz
    have hu : d.parityPair a b = 0 := (d.pair_zero_iff ha hb).mpr (by omega)
    exact hn (by rw [hu,Int.cast_zero])
  rw [orient,ite_eq_right hp] at he
  rw [← h.reduced.reflection_axis h.signed.positive ha hb he,parityPair_self ha] at hn
  exact hn (by decide)

theorem off_fixed (hy : y ∈ d.Γ) :
    ∑ x ∈ d.roots \ d.parityFixed, (d.parityPair y x : ZMod 2) = 0 := by
  have opp := h.signed.opposes h.expansion
  have ht (x : F.P) : -d.w₀ (-d.w₀ x) = x := by rw [map_neg,h.involutive,neg_neg]
  have hn {x : F.P} (hx : x ∈ d.roots \ d.parityFixed) : -d.w₀ x ≠ x := by
    obtain ⟨hr,hf⟩ := Finset.mem_sdiff.mp hx
    exact fun he => hf (mem_parityFixed.mpr ⟨hr,(d.mem_Γ _).mpr he.symm⟩)
  apply Finset.sum_involution (fun x _ => -d.w₀ x) _ (fun _ hx _ => hn hx) _ (fun x _ => ht x)
  · intro x hx
    have he := h.signed.cascade_coroot y (Finset.mem_sdiff.mp hx).1
    rw [d.expansion_iff.mp h.expansion] at he
    change Lattice.pair (-d.w₀ y) (d.coroot (-d.w₀ x)) = _ at he
    rw [← (d.mem_Γ _).mp hy] at he
    rw [show d.parityPair y (-d.w₀ x) = d.parityPair y x from he,CharTwo.add_self_eq_zero]
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨opp x (Finset.mem_sdiff.mp hx).1,fun hf => hn hx ?_⟩
  exact ((d.mem_Γ _).mp (mem_parityFixed.mp hf).2).trans (ht x)

theorem off_cascade (y : F.P) :
    ∑ x ∈ d.parityFixed \ d.cascade, (d.parityPair y x : ZMod 2) = 0 := by
  have he (x : F.P) (_ : x ∈ d.parityFixed \ d.cascade) :
      d.paritySupport x ∈ d.cascade.powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [← Finset.sum_fiberwise_of_maps_to he]
  exact Finset.sum_eq_zero fun I _ => h.layer_sum I y

theorem congruent_cast (hy : y ∈ d.Γ) : (d.degree y : ZMod 2) = d.height y := by
  have hC : d.cascade ⊆ d.parityFixed := fun a ha =>
    mem_parityFixed.mpr ⟨d.recursion.subset ha,h.expansion.root_gamma h.involutive a ha⟩
  have hS : d.parityFixed ⊆ d.roots := Finset.filter_subset _ _
  rw [d.degree_sum,d.height_sum,Int.cast_sum,Int.cast_sum]
  change ∑ x ∈ d.cascade, (d.parityPair y x : ZMod 2) =
    ∑ x ∈ d.roots, (d.parityPair y x : ZMod 2)
  rw [← Finset.sum_sdiff hS,h.off_fixed hy,zero_add,← Finset.sum_sdiff hC,h.off_cascade,zero_add]

theorem congruent (hy : y ∈ d.Γ) : d.degree y ≡ d.height y [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  simpa only [Nat.cast_ofNat] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp
    (h.congruent_cast hy)

end Parity
end CharTwo.AffineGroup.Flag.Data
