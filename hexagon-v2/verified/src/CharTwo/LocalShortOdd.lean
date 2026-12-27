import CharTwo.LocalShortTriple

/-!
# Exactness in the odd grades of a dominant root

Each weight line lies in a string of two or four terms. When the
uppermost term has degree one, a kernel vector would be fixed by the
Weyl representative. For four terms, use the arrows at the two ends.
-/

namespace CharTwo.AffineGroup.Flag.Data.DominantRoot
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b : F.P} {v : G.lie} (g : d.DominantRoot a)
include g

theorem no_upper_opposite (hp : Lattice.pair b (d.coroot a) = 1)
    (ht : a+b ∉ d.roots) : a+(a-b) ∉ d.roots := by
  intro he
  have hh := g.reflect_positive he (by rw [add_pair,sub_pair,g.two,hp];decide)
  have hu : -d.rootReflection a (a+(a-b)) = a+b := by
    rw [map_add,map_sub,d.reflection_neg _ g.root,reflection_apply,hp,one_smul,neg_add,
      neg_sub,neg_neg,sub_neg_eq_add,sub_add_cancel]
  exact ht (hu ▸ hh)

variable [CharP K 2] [Algebra.FiniteType K A]

theorem single_injective (hp : Lattice.pair b (d.coroot a) = 1)
    (ht : a+b ∉ d.roots) (hv : F.T.Weight b v) (hz : p.lowerMap a v = 0) : v = 0 := by
  let r := p.root _ g.root
  have hf : localAd (r.plus.u 1) v = v := by
    apply r.plus.fixed_of_terms
    intro n hn
    have hw := r.plus.term_weight hv n
    by_cases he : n = 1
    · subst n
      rw [Nat.cast_one,one_smul,add_comm] at hw
      by_contra he
      exact ht (g.pos_weight hw he (by rw [add_pair,g.two,hp];decide))
    exact g.outside hw (by rw [add_pair,smul_pair,g.two,hp];omega)
  have hm : localAd (r.minus.u 1) v = v := by
    apply r.minus.fixed_of_terms
    intro n hn
    by_cases he : n = 1
    · subst n
      rw [r.minus.term_one,G.model.ad_symm]
      rwa [RootGroups.lowerMap,p.vectors_eq g.root] at hz
    have hw := r.minus.term_weight hv n
    by_cases he' : n = 2
    · subst n
      have hh := r.implements.adjoint hw
      rw [map_add,map_zsmul,map_neg,d.reflection_neg _ g.root,neg_neg,reflection_apply,hp,
        one_smul,show ((2:ℕ):ℤ) = 1+1 from rfl,add_smul,one_smul,← add_assoc,sub_add_cancel,
        add_comm] at hh
      by_contra hx
      exact ht (g.pos_weight hh ((localAdEquiv r.n).map_ne_zero_iff.mpr hx)
        (by rw [add_pair,g.two,hp];decide))
    exact g.outside hw (by rw [add_pair,smul_pair,neg_pair,g.two,hp];omega)
  have hn : localAd r.n v = v := by
    rw [r.representative,localAd_mul,localAd_mul,hf,hm,hf]
  have hw := r.implements.adjoint hv
  rw [hn] at hw
  by_contra hne
  have hw' := hw.unique hv hne
  rw [reflection_apply,hp,one_smul] at hw'
  exact g.ne (sub_eq_self.mp hw')

variable (h : p.RootSpaces)
include h

theorem single_hit (hb : b ∈ d.roots) (hp : Lattice.pair b (d.coroot a) = 1)
    (ht : a+b ∉ d.roots) (hv : F.T.Weight (-b) v) :
    v ∈ (p.lowerMap a).range := by
  have hc := g.opposite hb hp
  have hw := (p.root _ hc).plus.vector_weight
  have hn : p.lowerMap a (p.root _ hc).plus.vector ≠ 0 := fun e =>
    h.plus_nonzero hc (g.single_injective (by rw [sub_pair,g.two,hp];decide)
      (g.no_upper_opposite hp ht) hw e)
  exact h.hit _ (sub_ne_zero.mpr (by
    intro e
    exact ((d.positive _).mp hb).1 (sub_eq_self.mp e))) (p.lower_weight g.root hw) hn
    (by rw [sub_right_comm,sub_self,zero_sub];exact hv)

theorem odd_pos (hb : b ∈ d.roots) (hp : Lattice.pair b (d.coroot a) = 1 ∨
    Lattice.pair b (d.coroot a) = 3) (hv : F.T.Weight b v) (hz : p.lowerMap a v = 0) :
    v ∈ (p.lowerMap a).range := by
  rcases hp with h₁|h₃
  · by_cases he : a+b ∈ d.roots
    · exact g.high_hit h he (fun e => ((d.positive _).mp hb).1 (add_eq_left.mp e))
        (by rw [add_pair,g.two,h₁];decide) (by rw [add_sub_cancel_left];exact hv)
    rw [g.single_injective h₁ he hv hz]
    exact Submodule.zero_mem _
  rw [g.high_injective h hb (fun e => by rw [e,g.two] at h₃;contradiction) (by omega) hv hz]
  exact Submodule.zero_mem _

theorem odd_neg (hb : b ∈ d.roots) (hp : Lattice.pair b (d.coroot a) = 1 ∨
    Lattice.pair b (d.coroot a) = 3) (hv : F.T.Weight (-b) v) (hz : p.lowerMap a v = 0) :
    v ∈ (p.lowerMap a).range := by
  rcases hp with h₁|h₃
  · by_cases he : a+b ∈ d.roots
    · rw [g.triple_injective h hb h₁ he hv hz]
      exact Submodule.zero_mem _
    exact g.single_hit h hb h₁ he hv
  exact g.triple_hit h hb h₃ hv

theorem odd_exact (hv : F.T.Weight b v) (hz : p.lowerMap a v = 0)
    (hp : Lattice.pair b (d.coroot a) ≠ 0)
    (h₁ : Lattice.pair b (d.coroot a) ≠ 2) (h₂ : Lattice.pair b (d.coroot a) ≠ -2) :
    v ∈ (p.lowerMap a).range := by
  by_cases hn : v = 0
  · rw [hn]
    exact Submodule.zero_mem _
  have hh := g.bounds hv hn
  by_cases h' : 0 < Lattice.pair b (d.coroot a)
  · exact g.odd_pos h (g.pos_weight hv hn h') (by omega) hv hz
  have he : -b ∈ d.roots := by
    have hb : b ≠ 0 := fun e => hp (by rw [e,zero_pair])
    exact (h.support _ hb _ hn hv).resolve_left (fun he => by have := g.nonneg he;omega)
  exact g.odd_neg h he (by rw [neg_pair];omega) (by rw [neg_neg];exact hv) hz

end
end CharTwo.AffineGroup.Flag.Data.DominantRoot
