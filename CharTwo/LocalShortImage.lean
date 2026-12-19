import CharTwo.LocalShortSquare

/-!
# Detecting the kernel of the replacement in the centralizer quotient

The weight projections at the new positions recover all original
nonzero weights, since the differential cannot reach these positions.
At weight zero the image is exactly the coroot line.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b c : F.P} {x : G.lie}

open Classical in
def landing (d : F.Data) (a b : F.P) : F.P := if d.StringCenter a b then b-a else b

theorem landing_zero (d : F.Data) (a : F.P) : d.landing a 0 = 0 :=
  ite_eq_right (fun hc : d.StringCenter a 0 => hc.ne rfl)

theorem landing_ne (ha : a ∈ d.roots) (hb : Lattice.pair b (d.coroot a) = 0)
    (hc : Lattice.pair c (d.coroot a) = 0) (hn : b ≠ c) :
    d.landing a b ≠ d.landing a c := by
  unfold landing
  split <;> split
  · exact fun he => hn (sub_left_injective he)
  · intro he
    rw [← he,sub_pair,hb,(d.reflection _ ha).1] at hc
    contradiction
  · intro he
    rw [he,sub_pair,hc,(d.reflection _ ha).1] at hb
    contradiction
  exact hn

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

theorem flat_middle (d : F.Data) (a : F.P) : d.flatSpace a ≤ d.middle a :=
  sup_le (inf_le_left.trans (CorootBasis.toral_middle d a)) (d.perpSpace_middle a)

namespace DominantRoot
variable (g : d.DominantRoot a) (h : p.RootSpaces)
include g h

theorem landing_weight (hx : F.T.Weight b x) : F.T.Weight (d.landing a b) (g.shifted h x) := by
  unfold landing
  split
  · next hc => exact g.shifted_weight h hc hx
  next hc => rwa [g.unchanged h hc hx]

theorem landing_proj (hp : Lattice.pair b (d.coroot a) = 0) (hx : x ∈ d.flatSpace a) :
    d.weightProj (d.landing a b) (g.shifted h x) = g.shifted h (d.weightProj b x) := by
  apply flat_induction hx
  · intro c v s
    by_cases he : b = c
    · subst c
      rw [d.weightProj_same (g.landing_weight h s.weight),d.weightProj_same s.weight]
    rw [d.weightProj_other he s.weight,map_zero,
      d.weightProj_other (landing_ne g.root hp s.perp he) (g.landing_weight h s.weight)]
  · simp only [map_zero]
  · intro u v hu hv
    rw [map_add,map_add,map_add,map_add,hu,hv]
  intro t u hu
  rw [map_smul,map_smul,map_smul,map_smul,hu]

theorem landing_missed (hp : Lattice.pair b (d.coroot a) = 0) (hb : b ≠ 0)
    (hx : x ∈ (p.lowerMap a).range) : d.weightProj (d.landing a b) x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  have he := d.weightProj_ad (p.vectors_weight g.root) (a+d.landing a b) y
  rw [neg_add_cancel_left] at he
  rw [RootGroups.lowerMap,he]
  unfold landing
  split
  · rw [add_sub_cancel]
    exact g.perp_zero h hp hb (d.weightProj_weight b y)
  next hc =>
    have hz : d.weightProj (a+b) y = 0 := by
      by_contra hn
      exact hc ⟨hb,hp,g.pos_weight (d.weightProj_weight _ _) hn (by rw [add_pair,g.two,hp];decide)⟩
    rw [hz,map_zero]

theorem toral_image (hx : x ∈ (p.lowerMap a).range) :
    d.weightProj 0 x ∈ K ∙ (p.root _ g.root).corootTangent := by
  obtain ⟨y,rfl⟩ := hx
  have he := d.weightProj_ad (p.vectors_weight g.root) a y
  rw [neg_add_cancel] at he
  obtain ⟨c,hc⟩ := h.plus _ g.root _ (d.weightProj_weight a y)
  rw [RootGroups.lowerMap,he,hc,map_smul,p.vectors_eq g.root,Root.coroot_bracket _ g.root]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem shifted_image (hx : x ∈ d.flatSpace a) (he : g.shifted h x ∈ (p.lowerMap a).range) :
    x ∈ K ∙ (p.root _ g.root).corootTangent := by
  apply d.weightProj_induction
  intro b
  by_cases hp : Lattice.pair b (d.coroot a) = 0
  · have hh := g.landing_proj h hp hx
    have hw := d.weightProj_weight b x
    by_cases hb : b = 0
    · subst b
      rw [landing_zero,g.shifted_zero h hw] at hh
      rw [← hh]
      exact g.toral_image h he
    rw [g.landing_missed h hp hb he] at hh
    have hz : d.weightProj b x = 0 := by
      by_cases hc : d.StringCenter a b
      · exact g.shifted_inj h hc hw hh.symm
      rwa [g.unchanged h hc hw,eq_comm] at hh
    rw [hz]
    exact Submodule.zero_mem _
  rw [d.flat_middle a hx b hp]
  exact Submodule.zero_mem _

theorem shifted_coroot :
    g.shifted h (p.root _ g.root).corootTangent = (p.root _ g.root).corootTangent :=
  g.shifted_zero h (F.T.tangent_weight_zero (Root.coroot_mem _))

theorem shifted_image_iff (hx : x ∈ d.flatSpace a) :
    g.shifted h x ∈ (p.lowerMap a).range ↔ x ∈ K ∙ (p.root _ g.root).corootTangent := by
  refine ⟨g.shifted_image h hx,fun hx' => ?_⟩
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx'
  rw [map_smul,g.shifted_coroot h]
  exact Submodule.smul_mem _ _ (p.coroot_in g.root)

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
