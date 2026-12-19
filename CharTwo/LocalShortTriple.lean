import CharTwo.LocalShortArrows

/-!
# The arrows at the ends of a four-term string

In a string of length four the middle arrow vanishes. The two end
arrows are nonzero. For the lower end, Jacobi equates two multiples
of coroot tangents if the arrow vanishes. Evaluation at the fixed
dominant root distinguishes those tangents in characteristic two.
-/

namespace CharTwo.AffineGroup.Flag.Data.DominantRoot
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b : F.P} {v : G.lie}
    (g : d.DominantRoot a)
include g

theorem triple_pair (hb : b ∈ d.roots) (hp : Lattice.pair b (d.coroot a) = 1)
    (ht : a+b ∈ d.roots) : Lattice.pair a (d.coroot b) = 1 := by
  have hn := ((d.positive _).mp hb).1
  have he := g.reciprocal ht (fun e => hn (add_eq_left.mp e)) (by rw [add_pair,g.two,hp];decide)
  have hm := d.metric_invariant ht a a
  have hr : d.rootReflection (a+b) a = -b := by
    rw [reflection_apply,he,one_smul,sub_add_eq_sub_sub,sub_self,zero_sub]
  rw [hr,metric_neg,d.metric_symm,metric_neg,neg_neg] at hm
  have hh := d.metric_pair g.root b
  rw [hp,one_mul,d.metric_symm b a,← d.metric_pair hb,hm] at hh
  exact mul_right_cancel₀ (d.metric_pos g.ne).ne' (hh.symm.trans (one_mul _).symm)

variable [CharP K 2] [Algebra.FiniteType K A] (h : p.RootSpaces)
include h

theorem triple_end (hb : b ∈ d.roots) (hp : Lattice.pair b (d.coroot a) = 1)
    (ht : a+b ∈ d.roots) : p.lowerMap a (p.root _ hb).minus.vector ≠ 0 := by
  let r := p.root _ hb
  let s := p.root _ g.root
  let w := (p.root _ ht).plus.vector
  have hw : F.T.Weight (a+b) w := (p.root _ ht).plus.vector_weight
  have hn : p.lowerMap a w ≠ 0 := g.high_arrow h ht
    (fun e => ((d.positive _).mp hb).1 (add_eq_left.mp e)) (by rw [add_pair,g.two,hp];decide)
  obtain ⟨c,hc⟩ := h.plus _ hb (p.lowerMap a w) (by
    have := p.lower_weight g.root hw
    rwa [add_sub_cancel_left] at this)
  have hc' : c ≠ 0 := fun hz => hn (by rw [hc,hz,zero_smul])
  obtain ⟨u,hu⟩ := h.plus _ g.root (G.model.ad w r.minus.vector) (by
    have := hw.ad r.minus.vector_weight
    rwa [add_neg_cancel_right] at this)
  intro hm
  have he := G.model.ad_ad (p.vectors a) w r.minus.vector
  change G.model.ad (p.vectors a) _ =
      G.model.ad (p.lowerMap a w) r.minus.vector + G.model.ad w (p.lowerMap a r.minus.vector) at he
  rw [hm,map_zero,add_zero,hc,hu,map_smul,p.vectors_eq g.root,s.coroot_bracket g.root,
    G.model.ad_symm _ r.minus.vector,map_smul,r.coroot_bracket hb] at he
  have hf := congrArg (F.T.dChar a) he
  rw [map_smul,map_smul,s.coroot_pair,r.coroot_pair,g.two,g.triple_pair hb hp ht,Int.cast_ofNat,
    CharTwo.two_eq_zero,Int.cast_one,smul_zero,smul_eq_mul,mul_one] at hf
  exact hc' hf.symm

theorem triple_injective (hb : b ∈ d.roots) (hp : Lattice.pair b (d.coroot a) = 1)
    (ht : a+b ∈ d.roots) (hv : F.T.Weight (-b) v) (hz : p.lowerMap a v = 0) : v = 0 := by
  obtain ⟨c,rfl⟩ := h.minus _ hb _ hv
  rw [map_smul] at hz
  rw [(smul_eq_zero.mp hz).resolve_right (g.triple_end h hb hp ht),zero_smul]

theorem triple_hit (hb : b ∈ d.roots) (hp : Lattice.pair b (d.coroot a) = 3)
    (hv : F.T.Weight (-b) v) : v ∈ (p.lowerMap a).range := by
  have hn : b ≠ a := fun e => by rw [e,g.two] at hp;contradiction
  have hc : b-a ∈ d.roots :=
    g.pos_weight (p.lower_weight g.root (p.root _ hb).plus.vector_weight)
      (g.high_arrow h hb hn (by omega)) (by rw [sub_pair,hp,g.two];decide)
  have he := g.triple_end h hc (by rw [sub_pair,hp,g.two];decide)
    (by rw [add_sub_cancel];exact hb)
  have hw := p.lower_weight g.root (p.root _ hc).minus.vector_weight
  rw [show -(b-a)-a = -b by rw [neg_sub,sub_right_comm,sub_self,zero_sub]] at hw
  exact h.hit _ (neg_ne_zero.mpr ((d.positive _).mp hb).1) hw he hv

end
end CharTwo.AffineGroup.Flag.Data.DominantRoot
