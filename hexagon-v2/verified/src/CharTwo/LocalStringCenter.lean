import CharTwo.LocalRootLayers
import CharTwo.SymbolRootDimension

/-!
# The perpendicular roots in three-term strings

For a dominant root a, a perpendicular string center b is characterized
by the root a+b. Reflection in a+b interchanges a and -b. A sum of two
perpendicular roots can be a string center only if exactly one of them
is a string center. This controls the brackets needed for the short-root
calculation uniformly.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c : F.P}

theorem signed_neg (hb : b ∈ d.signedRoots) : -b ∈ d.signedRoots := by
  rw [mem_signedRoots,neg_neg,or_comm]
  exact (d.mem_signedRoots _).mp hb

theorem Signed.reflect (s : d.Signed) (ha : a ∈ d.roots) (hb : b ∈ d.signedRoots) :
    d.rootReflection a b ∈ d.signedRoots := by
  rcases (d.mem_signedRoots _).mp hb with h|h
  · exact (d.mem_signedRoots _).mpr (s a ha b h)
  have he := s _ ha _ h
  rw [map_neg,neg_neg,or_comm] at he
  exact (d.mem_signedRoots _).mpr he

structure StringCenter (d : F.Data) (a b : F.P) : Prop where
  ne : b ≠ 0
  perp : Lattice.pair b (d.coroot a) = 0
  top : a+b ∈ d.roots

variable [Infinite K]

namespace DominantRoot
variable (g : d.DominantRoot a)
include g

theorem signed_bounds (hb : b ∈ d.signedRoots) :
    -3 ≤ Lattice.pair b (d.coroot a) ∧ Lattice.pair b (d.coroot a) ≤ 3 := by
  obtain ⟨v,hv,hw⟩ := d.signedRoot_exists ⟨b,hb⟩
  exact g.bounds hw hv

theorem from_signed (hb : b ∈ d.signedRoots) (hp : 0 < Lattice.pair b (d.coroot a)) :
    b ∈ d.roots := g.pos_signed ((d.mem_signedRoots _).mp hb) hp

end DominantRoot

namespace StringCenter
variable (g : d.DominantRoot a)

omit [Infinite K] in
theorem degree (h : d.StringCenter a b) (ha : a ∈ d.roots) :
    Lattice.pair (a+b) (d.coroot a) = 2 := by
  rw [add_pair,(d.reflection _ ha).1,h.perp,add_zero]

include g

theorem negative (h : d.StringCenter a b) : d.StringCenter a (-b) := by
  refine ⟨neg_ne_zero.mpr h.ne,by rw [neg_pair,h.perp,neg_zero],?_⟩
  have he := g.reflect_positive h.top (by rw [h.degree g.root];decide)
  rw [reflection_apply,h.degree g.root,neg_sub,show (2:ℤ) = 1+1 from rfl,
    add_smul,one_smul,add_sub_add_left_eq_sub] at he
  exact he

theorem pair_left (h : d.StringCenter a b) : Lattice.pair a (d.coroot (a+b)) = 1 :=
  g.reciprocal h.top (fun he => h.ne (add_eq_left.mp he)) (h.degree g.root).ge

theorem swap (h : d.StringCenter a b) : d.rootReflection (a+b) a = -b := by
  rw [reflection_apply,h.pair_left g,one_smul,sub_add_eq_sub_sub,sub_self,zero_sub]

theorem signed (h : d.StringCenter a b) : b ∈ d.signedRoots := by
  have he := g.support.signed _ h.top _ g.root
  rw [h.swap g,neg_neg,or_comm] at he
  exact (d.mem_signedRoots _).mpr he

theorem norm (h : d.StringCenter a b) : d.metric b b = d.metric a a := by
  have he := d.metric_invariant h.top a a
  rw [h.swap g,metric_neg,d.metric_symm,metric_neg,neg_neg] at he
  exact he

theorem norm_top (h : d.StringCenter a b) : d.metric (a+b) (a+b) = 2 * d.metric a a := by
  have h₁ := d.metric_pair h.top a
  have h₂ := d.metric_pair g.root (a+b)
  rw [h.pair_left g,one_mul,d.metric_symm a (a+b)] at h₁
  rw [h.degree g.root] at h₂
  exact h₁.trans h₂.symm

theorem small (h : d.StringCenter a b) {u : F.P}
    (hu : u ∈ d.signedRoots) (hp : Lattice.pair u (d.coroot a) = 0) :
    -1 ≤ Lattice.pair u (d.coroot (a+b)) ∧ Lattice.pair u (d.coroot (a+b)) ≤ 1 := by
  have hh := g.signed_bounds (g.support.signed.reflect h.top hu)
  rw [reflection_apply,sub_pair,smul_pair,h.degree g.root,hp] at hh
  omega

theorem components (h : d.StringCenter a (b+c))
    (hb : b ∈ d.signedRoots) (hc : c ∈ d.signedRoots)
    (hb' : Lattice.pair b (d.coroot a) = 0) (hc' : Lattice.pair c (d.coroot a) = 0) :
    (d.StringCenter a b ∧ ¬d.StringCenter a c) ∨
      (¬d.StringCenter a b ∧ d.StringCenter a c) := by
  have he := (d.reflection _ h.top).1
  rw [add_pair,h.pair_left g,add_pair] at he
  have hb₁ := h.small g hb hb'
  have hc₁ := h.small g hc hc'
  have step {u v : F.P} (hs : d.StringCenter a (u+v)) (hu : u ∈ d.signedRoots)
      (hv : v ∈ d.signedRoots) (hu' : Lattice.pair u (d.coroot a) = 0)
      (hv' : Lattice.pair v (d.coroot (a+(u+v))) = 1) :
      d.StringCenter a u ∧ ¬d.StringCenter a v := by
    have hh := g.support.signed.reflect hs.top hv
    have hf : d.rootReflection (a+(u+v)) v = -(a+u) := by
      rw [reflection_apply,hv',one_smul,← add_assoc,add_comm (a+u) v,sub_add_eq_sub_sub,sub_self,zero_sub]
    rw [hf] at hh
    have h₀ : d.StringCenter a u := ⟨d.signedRoot_ne ⟨_,hu⟩,hu',
      g.from_signed (by simpa only [neg_neg] using signed_neg hh)
        (by rw [add_pair,g.two,hu'];decide)⟩
    refine ⟨h₀,fun h₁ => ?_⟩
    have hm := d.metric_invariant hs.top v v
    rw [hf,metric_neg,d.metric_symm,metric_neg,neg_neg,h₀.norm_top g,h₁.norm g] at hm
    have := d.metric_pos g.ne
    omega
  by_cases h₀ : Lattice.pair c (d.coroot (a+(b+c))) = 1
  · exact Or.inl (step h hb hc hb' h₀)
  have hh : Lattice.pair b (d.coroot (a+(c+b))) = 1 := by rw [add_comm c b];omega
  exact Or.inr (step (by rw [add_comm c b];exact h) hc hb hc' hh).symm

end StringCenter
end
end CharTwo.AffineGroup.Flag.Data
