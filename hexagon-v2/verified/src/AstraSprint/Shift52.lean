import CharTwo.PerpBound

/-!
# Gauge correction for a single reflection, first obstruction

The existing residual computation identifies the defect of restricted square
under the downward shift only modulo the adjoint image. Here we localize the
entire defect to the single coroot line. This is an equality in the ambient
Lie algebra and works for both root lengths and for a vanishing coroot.
-/

namespace CharTwo.Hexagon.Shift52
noncomputable section
open CharTwo.Lattice CharTwo.Local AffineGroup AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b c : F.P} {x y : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces)

local notation "θ" => g.shifted h
local notation "H" => Root.corootTangent (p.root a g.root)

include g h

/-- The bracket of two *unshifted* middle vectors is toral, already before
taking the centralizer quotient. -/
theorem middle_bracket (s : d.Slice a b x) (t : d.Slice a c y)
    (hb : d.StringCenter a b) (hc : d.StringCenter a c) :
    G.model.ad x y ∈ K ∙ H := by
  have he := g.outside ((g.shifted_weight h hb s.weight).ad (g.shifted_weight h hc t.weight))
    (by rw [add_pair, sub_pair, sub_pair, s.perp, t.perp, g.two]; decide)
  have hn : ¬ d.StringCenter a (b+c) := by
    intro hw
    rcases hw.components g (hb.signed g) (hc.signed g) s.perp t.perp with hw' | hw'
    · exact hw'.2 hc
    exact hw'.1 hb
  have hw := s.weight.ad t.weight
  have hi := g.center_bracket h s t hb hc
  rw [he, zero_sub] at hi
  have hu := Submodule.neg_mem _ hi
  rw [neg_neg] at hu
  by_cases hz : b+c = 0
  · rw [hz] at hw
    rw [g.unchanged h hn (s.weight.ad t.weight)] at hu
    have ht := g.toral_image h hu
    rwa [d.weightProj_same hw] at ht
  by_cases he' : G.model.ad x y = 0
  · rw [he']
    exact Submodule.zero_mem _
  have hs := (d.mem_signedRoots _).mpr (h.support _ hz _ he' hw)
  exact g.shifted_image h
    (Submodule.mem_sup_right (perpSpace_mem hs (by rw [add_pair, s.perp, t.perp, add_zero]) hw)) hu

theorem slice_defect (s : d.Slice a b x) (t : d.Slice a c y) :
    G.model.ad (θ x) (θ y) - θ (G.model.ad x y) ∈ K ∙ H := by
  by_cases hb : d.StringCenter a b
  · by_cases hc : d.StringCenter a c
    · obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp (middle_bracket g h s t hb hc)
      have he := g.outside ((g.shifted_weight h hb s.weight).ad (g.shifted_weight h hc t.weight))
        (by rw [add_pair, sub_pair, sub_pair, s.perp, t.perp, g.two]; decide)
      rw [he, zero_sub, ← hu, map_smul, g.shifted_coroot h]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    rw [G.model.ad_symm, G.model.ad_symm x y, g.mixed_bracket h t s hc hb, sub_self]
    exact Submodule.zero_mem _
  by_cases hc : d.StringCenter a c
  · rw [g.mixed_bracket h s t hb hc, sub_self]
    exact Submodule.zero_mem _
  have hn : ¬ d.StringCenter a (b+c) := by
    intro he
    rcases s.source with hs | ⟨rfl,_⟩
    · rcases t.source with ht | ⟨rfl,_⟩
      · rcases he.components g hs ht s.perp t.perp with h' | h'
        · exact hb h'.1
        exact hc h'.2
      exact hb (by rwa [add_zero] at he)
    exact hc (by rwa [zero_add] at he)
  rw [g.unchanged h hb s.weight, g.unchanged h hc t.weight,
    g.unchanged h hn (s.weight.ad t.weight), sub_self]
  exact Submodule.zero_mem _

private theorem extend
    (hs : ∀ {c y}, d.Slice a c y → G.model.ad (θ x) (θ y) - θ (G.model.ad x y) ∈ K ∙ H)
    (hy : y ∈ d.flatSpace a) :
    G.model.ad (θ x) (θ y) - θ (G.model.ad x y) ∈ K ∙ H := by
  apply flat_induction hy (fun s => hs s)
  · rw [map_zero, map_zero, map_zero, map_zero, sub_self]
    exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hu hv
  intro u v hv
  rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ hv

theorem bracket_defect (hx : x ∈ d.flatSpace a) (hy : y ∈ d.flatSpace a) :
    G.model.ad (θ x) (θ y) - θ (G.model.ad x y) ∈ K ∙ H := by
  refine extend g h ?_ hy
  intro c v t
  rw [G.model.ad_symm, G.model.ad_symm x v]
  exact extend g h (fun s => slice_defect g h t s) hx

/-- The shifted square differs in the ambient Lie algebra by a multiple of h. -/
theorem square_defect (hx : x ∈ d.flatSpace a) :
    G.rsq (θ x) - θ (G.rsq x) ∈ K ∙ H := by
  let P (v : G.lie) := v ∈ d.flatSpace a ∧ G.rsq (θ v) - θ (G.rsq v) ∈ K ∙ H
  suffices P x from this.2
  apply flat_induction hx
  · intro b v s
    refine ⟨s.mem, ?_⟩
    rw [g.slice_square h s, sub_self]
    exact Submodule.zero_mem _
  · refine ⟨Submodule.zero_mem _, ?_⟩
    rw [map_zero, show G.rsq 0 = 0 from Subtype.ext (show (0 : G.Dual)*0 = 0 from mul_zero _),
      map_zero, sub_self]
    exact Submodule.zero_mem _
  · intro v w hv hw
    refine ⟨Submodule.add_mem _ hv.1 hw.1, ?_⟩
    rw [map_add, ← G.model_rsq, G.model.squareMap_add, ← G.model_rsq (v+w), G.model.squareMap_add,
      map_add, map_add, add_sub_add_comm, add_sub_add_comm, G.model_rsq, G.model_rsq,
      G.model_rsq, G.model_rsq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hv.2 hw.2) (bracket_defect g h hv.1 hw.1)
  intro c v hv
  refine ⟨Submodule.smul_mem _ _ hv.1, ?_⟩
  rw [map_smul, ← G.model_rsq, G.model.squareMap_smul, ← G.model_rsq (c • v), G.model.squareMap_smul,
    map_smul, ← smul_sub, G.model_rsq, G.model_rsq]
  exact Submodule.smul_mem _ _ hv.2

end
end CharTwo.Hexagon.Shift52

#print axioms CharTwo.Hexagon.Shift52.middle_bracket
#print axioms CharTwo.Hexagon.Shift52.bracket_defect
#print axioms CharTwo.Hexagon.Shift52.square_defect
