import CharTwo.LocalShortSlice

/-!
# The bracket under the replacement of string centers

The bracket of two replaced vectors vanishes by grading, and the
original bracket is a boundary. A mixed bracket is transported exactly
because the unreplaced vector is fixed by the Weyl representative.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b c : F.P} {x y : G.lie}

theorem flat_le (M : Submodule K G.lie) (hs : ∀ {b v}, d.Slice a b v → v ∈ M) :
    d.flatSpace a ≤ M :=
  fun _ hv => flat_induction hv hs M.zero_mem (fun _ _ => M.add_mem) (fun u _ => M.smul_mem u)

namespace DominantRoot
variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]
    (g : d.DominantRoot a) (h : p.RootSpaces)
include g h

theorem mixed_top (s : d.Slice a b x) (t : d.Slice a c y)
    (hb : ¬d.StringCenter a b) (hc : d.StringCenter a c) :
    g.shifted h (p.lowerMap a (G.model.ad x (g.up h y))) =
      localAd (p.root _ g.root).n (G.model.ad x (g.up h y)) := by
  by_cases hz : G.model.ad x (g.up h y) = 0
  · rw [hz,map_zero,map_zero,map_zero]
  have hw := s.weight.ad (g.up_weight h hc t.weight)
  rw [add_left_comm] at hw
  have he : d.StringCenter a (b+c) := by
    refine ⟨fun e => hb ?_,by rw [add_pair,s.perp,t.perp,add_zero],g.pos_weight hw hz ?_⟩
    · rw [eq_neg_of_add_eq_zero_left e]
      exact hc.negative g
    rw [add_pair,add_pair,g.two,s.perp,t.perp]
    decide
  have hu := p.lower_weight g.root hw
  rw [add_sub_cancel_left] at hu
  rw [g.shifted_at h he hu,g.up_lower h he hw]

theorem mixed_bracket (s : d.Slice a b x) (t : d.Slice a c y)
    (hb : ¬d.StringCenter a b) (hc : d.StringCenter a c) :
    G.model.ad (g.shifted h x) (g.shifted h y) = g.shifted h (G.model.ad x y) := by
  have he := g.mixed_top h s t hb hc
  have hz := g.slice_zero h s
  have hu := g.lower_up h hc t.weight
  unfold RootGroups.lowerMap at he hz hu
  rw [G.model.ad_ad,hz,G.model.ad_symm 0,map_zero,zero_add,hu,← localAd_ad,g.slice_fixed h s hb] at he
  rw [g.unchanged h hb s.weight,g.shifted_at h hc t.weight,he]

theorem center_bracket (s : d.Slice a b x) (t : d.Slice a c y)
    (hb : d.StringCenter a b) (hc : d.StringCenter a c) :
    G.model.ad (g.shifted h x) (g.shifted h y) - g.shifted h (G.model.ad x y) ∈
      (p.lowerMap a).range := by
  have hn : ¬d.StringCenter a (b+c) := by
    intro he
    rcases he.components g (hb.signed g) (hc.signed g) s.perp t.perp with h'|h'
    · exact h'.2 hc
    exact h'.1 hb
  have he := g.outside ((g.shifted_weight h hb s.weight).ad (g.shifted_weight h hc t.weight))
    (by rw [add_pair,sub_pair,sub_pair,s.perp,t.perp,g.two];decide)
  rw [he,g.unchanged h hn (s.weight.ad t.weight),zero_sub]
  apply Submodule.neg_mem
  have hz := g.slice_zero h t
  have hu := g.lower_up h hb s.weight
  refine ⟨G.model.ad (g.up h x) y,?_⟩
  unfold RootGroups.lowerMap at hz hu ⊢
  rw [G.model.ad_ad,hz,hu,map_zero,add_zero]

theorem slice_bracket (s : d.Slice a b x) (t : d.Slice a c y) :
    G.model.ad (g.shifted h x) (g.shifted h y) - g.shifted h (G.model.ad x y) ∈
      (p.lowerMap a).range := by
  by_cases hb : d.StringCenter a b
  · by_cases hc : d.StringCenter a c
    · exact g.center_bracket h s t hb hc
    rw [G.model.ad_symm,G.model.ad_symm x y,g.mixed_bracket h t s hc hb,sub_self]
    exact Submodule.zero_mem _
  by_cases hc : d.StringCenter a c
  · rw [g.mixed_bracket h s t hb hc,sub_self]
    exact Submodule.zero_mem _
  have hn : ¬d.StringCenter a (b+c) := by
    intro he
    rcases s.source with hs|⟨rfl,_⟩
    · rcases t.source with ht|⟨rfl,_⟩
      · rcases he.components g hs ht s.perp t.perp with h'|h'
        · exact hb h'.1
        exact hc h'.2
      exact hb (by rwa [add_zero] at he)
    exact hc (by rwa [zero_add] at he)
  rw [g.unchanged h hb s.weight,g.unchanged h hc t.weight,
    g.unchanged h hn (s.weight.ad t.weight),sub_self]
  exact Submodule.zero_mem _

theorem extend_bracket
    (hs : ∀ {c y}, d.Slice a c y → G.model.ad (g.shifted h x) (g.shifted h y) -
      g.shifted h (G.model.ad x y) ∈ (p.lowerMap a).range) (hy : y ∈ d.flatSpace a) :
    G.model.ad (g.shifted h x) (g.shifted h y) - g.shifted h (G.model.ad x y) ∈
      (p.lowerMap a).range := by
  apply flat_induction hy (fun s => hs s)
  · rw [map_zero,map_zero,map_zero,map_zero,sub_self]
    exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hu hv
  intro t u hu
  rw [map_smul,map_smul,map_smul,map_smul,← smul_sub]
  exact Submodule.smul_mem _ _ hu

theorem flat_bracket (hx : x ∈ d.flatSpace a) (hy : y ∈ d.flatSpace a) :
    G.model.ad (g.shifted h x) (g.shifted h y) - g.shifted h (G.model.ad x y) ∈
      (p.lowerMap a).range := by
  refine g.extend_bracket h ?_ hy
  intro c v t
  rw [G.model.ad_symm,G.model.ad_symm x v]
  exact g.extend_bracket h (fun s => g.slice_bracket h t s) hx

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
