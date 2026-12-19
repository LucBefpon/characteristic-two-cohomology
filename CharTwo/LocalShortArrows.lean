import CharTwo.LocalStringCenter

/-!
# Arrows from grades two and three

The crucial nonzero commutator follows from Jacobi and the opposite
bracket for the source root. The reverse Cartan integer is one in both
grades. This also identifies exactly which degree-zero root spaces lie
in the image.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K] [CharP K 2]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b : F.P} {v w : G.lie}

namespace RootGroups

abbrev lowerMap (p : d.RootGroups) (a : F.P) : G.lie →ₗ[K] G.lie := G.model.ad (p.vectors a)

theorem lower_weight (p : d.RootGroups) (ha : a ∈ d.roots) (hv : F.T.Weight b v) :
    F.T.Weight (b-a) (p.lowerMap a v) := by
  rw [sub_eq_add_neg,add_comm]
  exact (p.vectors_weight ha).ad hv

namespace RootSpaces
variable (h : p.RootSpaces)
include h

omit [Algebra.FiniteType K A] in
theorem multiple (hb : b ≠ 0) (hv : F.T.Weight b v) (hn : v ≠ 0) (hw : F.T.Weight b w) :
    ∃ c : K, w = c • v := by
  have same (u : G.lie) (h₁ : ∃ c : K, v = c • u) (h₂ : ∃ c : K, w = c • u) :
      ∃ c : K, w = c • v := by
    obtain ⟨c,hc⟩ := h₁
    obtain ⟨e,he⟩ := h₂
    have hc' : c ≠ 0 := fun hz => hn (by rw [hc,hz,zero_smul])
    exact ⟨e/c,by rw [hc,smul_smul,div_mul_cancel₀ _ hc',he]⟩
  rcases h.support _ hb _ hn hv with h' | h'
  · exact same _ (h.plus _ h' _ hv) (h.plus _ h' _ hw)
  exact same _ (h.minus _ h' _ (by rw [neg_neg];exact hv))
    (h.minus _ h' _ (by rw [neg_neg];exact hw))

omit [Algebra.FiniteType K A] in
theorem hit (u : G.lie →ₗ[K] G.lie) (hb : b ≠ 0)
    (hv : F.T.Weight b (u v)) (hn : u v ≠ 0) (hw : F.T.Weight b w) : w ∈ u.range := by
  obtain ⟨c,hc⟩ := h.multiple hb hv hn hw
  exact ⟨c • v,by rw [map_smul,hc]⟩

end RootSpaces
end RootGroups

namespace DominantRoot
variable (g : d.DominantRoot a) (h : p.RootSpaces)
include g h

theorem high_arrow (hb : b ∈ d.roots) (hn : b ≠ a)
    (hp : 2 ≤ Lattice.pair b (d.coroot a)) :
    p.lowerMap a (p.root _ hb).plus.vector ≠ 0 := by
  let r := p.root _ hb
  have hz : G.model.ad (p.vectors a) r.minus.vector = 0 :=
    g.outside ((p.vectors_weight g.root).ad r.minus.vector_weight)
      (by rw [add_pair,neg_pair,neg_pair,g.two];omega)
  intro he
  have hh : G.model.ad (p.vectors a) (G.model.ad r.minus.vector r.plus.vector) = 0 := by
    rw [G.model.ad_ad,hz,G.model.ad_symm 0,map_zero,show G.model.ad (p.vectors a)
      r.plus.vector = 0 from he,map_zero,add_zero]
  rw [r.coroot_bracket hb,G.model.ad_symm,r.coroot_action (p.vectors_weight g.root),
    neg_pair,g.reciprocal hb hn hp,Int.cast_neg,Int.cast_one,neg_smul,one_smul,
    neg_eq_zero] at hh
  exact h.vector_ne g.root hh

theorem high_injective (hb : b ∈ d.roots) (hn : b ≠ a)
    (hp : 2 ≤ Lattice.pair b (d.coroot a))
    (hv : F.T.Weight b v) (h₀ : p.lowerMap a v = 0) : v = 0 := by
  obtain ⟨c,rfl⟩ := h.plus _ hb _ hv
  rw [map_smul] at h₀
  rw [(smul_eq_zero.mp h₀).resolve_right (g.high_arrow h hb hn hp),zero_smul]

theorem high_hit (hb : b ∈ d.roots) (hn : b ≠ a)
    (hp : 2 ≤ Lattice.pair b (d.coroot a)) (hw : F.T.Weight (b-a) w) :
    w ∈ (p.lowerMap a).range :=
  h.hit _ (sub_ne_zero.mpr hn) (p.lower_weight g.root (p.root _ hb).plus.vector_weight)
    (g.high_arrow h hb hn hp) hw

theorem center_hit (hc : d.StringCenter a b) (hw : F.T.Weight b w) :
    w ∈ (p.lowerMap a).range :=
  g.high_hit h hc.top (fun e => hc.ne (add_eq_left.mp e)) (hc.degree g.root).ge
    (by rw [add_sub_cancel_left];exact hw)

theorem center_zero (hc : d.StringCenter a b) (hw : F.T.Weight b w) :
    p.lowerMap a w = 0 := (p.operatorAt g.root).image_le (g.center_hit h hc hw)

theorem perp_zero (hp : Lattice.pair b (d.coroot a) = 0) (hb : b ≠ 0)
    (hw : F.T.Weight b w) : p.lowerMap a w = 0 := by
  by_contra hn
  have hh := p.lower_weight g.root hw
  have hz : b-a ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz,g.two] at hp
    contradiction
  have hs := signed_neg ((d.mem_signedRoots _).mpr (h.support _ hz _ hn hh))
  have h₁ := g.from_signed hs (by rw [neg_sub,sub_pair,g.two,hp];decide)
  rw [neg_sub] at h₁
  have hc : d.StringCenter a (-b) := ⟨neg_ne_zero.mpr hb,by rw [neg_pair,hp,neg_zero],h₁⟩
  have hc' := hc.negative g
  rw [neg_neg] at hc'
  exact hn (g.center_zero h hc' hw)

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
