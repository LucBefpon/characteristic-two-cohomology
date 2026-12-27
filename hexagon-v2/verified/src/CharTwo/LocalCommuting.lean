import CharTwo.LocalSeparate

/-!
# A commuting translate for every root line

A highest negative root vector commutes with every negative root
space. The rank-one reflection moves a positive weight to a negative
one. This argument requires no transitivity or root-length hypothesis.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} (p : d.RootGroups) {a b : F.P}

theorem RootGroups.commute_negative (hs : d.RootSupport) (ha : Highest d.roots a)
    (hb : b ∈ d.roots) {v : G.lie} (hv : F.T.Weight (-b) v) :
    G.model.ad (p.vectors a) v = 0 := by
  let r := p.root _ ha.1
  have hw := r.minus.term_weight hv 1
  rw [Nat.cast_one,one_smul,← neg_add,Parameter.term_one] at hw
  rw [p.vectors_eq ha.1,G.model.ad_symm]
  have hp := add_pos (hs.positive b hb) (hs.positive a ha.1)
  rw [← d.height_add] at hp
  have hn : -(b + a) ≠ 0 := neg_ne_zero.mpr (fun e => by rw [e,d.height_zero] at hp;omega)
  by_contra hv'
  rcases hs _ hn _ hv' hw with h | h
  · have he := hs.positive _ h
    have hz : d.height (-(b + a)) = -d.height (b + a) := neg_pair _ _
    omega
  rw [neg_neg] at h
  have he := ha.2 _ h (by rw [add_sub_cancel_right];exact AddSubmonoid.subset_closure hb)
  exact ((d.positive _).mp hb).1 ((add_eq_right.mp he))

theorem RootGroups.commuting (hs : d.RootSupport) (ha : Highest d.roots a) :
    CommutingPositions F (p.vectors a) := by
  rintro y ⟨hy,b,hb,hw⟩
  rcases hs _ hb _ hy hw with h | h
  · let r := p.root _ h
    have hv := r.implements.adjoint hw
    rw [d.reflection_neg b h] at hv
    exact ⟨r.n,p.commute_negative hs ha h hv⟩
  refine ⟨1,?_⟩
  rw [localAd_one]
  exact p.commute_negative hs ha h (by rw [neg_neg];exact hw)

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem highest_in_cascade {r : ℕ} {f : Lattice r → Lattice r} {S C : Finset (Lattice r)}
    (hc : Cascade f S C) (hn : S.Nonempty) : ∃ a ∈ C, Highest S a := by
  cases hc with
  | empty => exact (Finset.not_nonempty_empty hn).elim
  | @step S C a ha _ => exact ⟨a,Finset.mem_insert_self _ _,ha⟩

theorem RootGroups.commuting_cascade (hs : d.RootSupport) (hn : d.roots.Nonempty) :
    ∃ a ∈ d.cascade, CommutingPositions F (p.vectors a) := by
  obtain ⟨a,ha,hh⟩ := highest_in_cascade d.recursion hn
  exact ⟨a,ha,p.commuting hs hh⟩

end
end CharTwo.AffineGroup.Flag.Data
