import AstraSprint.Levi

/-!
# Generation by the torus and the signed simple root groups

An arbitrary choice of the rank-one parameters in the library suffices.
Simple reflections reduce positive height. The actual representatives in the
rank-one subgroups transport both signs of every parameter, up to rescaling.
Generation on points then follows from the connected-group velocity theorem.
-/

noncomputable section
namespace LeviCheck.Position

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {L : AffineGroup K A} {FL : L.Flag} {d : FL.Data}

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Every nonsimple positive root can be shortened by a simple reflection,
with the new root still positive. -/
theorem shorter (hs : d.RootSupport) (hd : d.NoDouble)
    {x : FL.P} (hx : x ∈ d.roots) (hns : x ∉ simpleRoots d.roots) :
    ∃ a ∈ simpleRoots d.roots, d.rootReflection a x ∈ d.roots ∧
      d.height (d.rootReflection a x) < d.height x := by
  have hpos : ∃ a ∈ simpleRoots d.roots, 0 < Lattice.pair x (d.coroot a) := by
    by_contra! h
    have hneg := (hs.positive.dominant_simple (-x)).mpr fun a ha => by
      rw [neg_pair]
      exact neg_nonneg.mpr (h a ha)
    have hbad := hneg x hx
    rw [neg_pair, (d.reflection x hx).1] at hbad
    omega
  obtain ⟨a,ha,hp⟩ := hpos
  refine ⟨a,ha,hs.simple_reflects hd ha hx (fun he => hns (he ▸ ha)),?_⟩
  rw [reflection_apply, height, sub_pair, smul_pair]
  exact sub_lt_self _ (mul_pos hp (hs.positive _ (mem_simpleRoots.mp ha).1))

private theorem of_conjugate_parameter (rank : d.RootRank) (hd : d.NoDouble)
    (H : Subgroup (L.Point K)) {x y : FL.P} (hy : y ∈ d.signedRoots)
    (u : FL.Parameter x) (v : FL.Parameter y) (hv : v.vector ≠ 0)
    {g : L.Point K} {w : Module.End ℤ FL.P} (hw : FL.Implements g w)
    (hg : g * g = 1) (hxy : w x = y) (hH : g ∈ H) (hm : ∀ t, v.u t ∈ H) (t : K) :
    u.u t ∈ H := by
  let u' := Parameter.conjBy u g w hw hg hxy
  obtain ⟨c,hc⟩ := Parameter.unique_up_to_scale rank.support hd rank hy u' v hv
  have hmem : g * u.u t * g ∈ H := by
    change u'.u t ∈ H
    rw [hc]
    exact hm _
  exact (H.mul_mem_cancel_left hH).mp ((H.mul_mem_cancel_right hH).mp hmem)

/-- Containing the two parameter groups for each simple root implies the
same for every positive root and its negative. -/
theorem all_roots_of_simple (red : L.Reductive) (d : FL.Data) (p : d.RootGroups)
    (H : Subgroup (L.Point K))
    (hs : ∀ a (ha : a ∈ d.roots), a ∈ simpleRoots d.roots → ∀ t,
      (p.root a ha).plus.u t ∈ H ∧ (p.root a ha).minus.u t ∈ H) :
    ∀ a (ha : a ∈ d.roots), ∀ t,
      (p.root a ha).plus.u t ∈ H ∧ (p.root a ha).minus.u t ∈ H := by
  obtain ⟨rank,hd⟩ := root_structure K L red FL d
  have step (n : ℕ) (x : FL.P) (hx : x ∈ d.roots) (hn : d.height x ≤ n) :
      ∀ t, (p.root x hx).plus.u t ∈ H ∧ (p.root x hx).minus.u t ∈ H := by
    induction n generalizing x with
    | zero => have := rank.support.positive _ hx; omega
    | succ n ih =>
      by_cases hsimple : x ∈ simpleRoots d.roots
      · exact hs x hx hsimple
      obtain ⟨a,ha,hy,hlt⟩ := shorter rank.support hd hx hsimple
      have har := (mem_simpleRoots.mp ha).1
      let r := p.root a har
      let s := p.root (d.rootReflection a x) hy
      have hnn : r.n * r.n = 1 := (congrArg (· * r.n) r.inv.symm).trans (inv_mul_cancel _)
      have hnH : r.n ∈ H := by
        obtain ⟨hp,hm⟩ := hs _ har ha 1
        rw [r.representative]
        exact H.mul_mem (H.mul_mem hp hm) hp
      have hsmall := ih _ hy (by omega)
      intro t
      exact ⟨of_conjugate_parameter rank hd H (positive_signed hy) (p.root x hx).plus
        s.plus (s.plus_vector rank.support hd hy) r.implements hnn rfl hnH
        (fun z => (hsmall z).1) t,
        of_conjugate_parameter rank hd H (negative_signed hy) (p.root x hx).minus
        s.minus (s.minus_vector rank.support hd hy) r.implements hnn (map_neg _ _) hnH
        (fun z => (hsmall z).2) t⟩
  exact fun a ha => step (d.height a).toNat a ha (by omega)

/-- This is abstract subgroup generation on all geometric points. -/
theorem simple_generate (red : L.Reductive) (d : FL.Data) (p : d.RootGroups)
    (H : Subgroup (L.Point K)) (ht : FL.T.τ.range ≤ H)
    (hs : ∀ a (ha : a ∈ d.roots), a ∈ simpleRoots d.roots → ∀ t,
      (p.root a ha).plus.u t ∈ H ∧ (p.root a ha).minus.u t ∈ H) : H = ⊤ := by
  obtain ⟨rank,hd⟩ := root_structure K L red FL d
  have hm := all_roots_of_simple red d p H hs
  apply top_unique
  apply FL.T.generate (red.connected K) (le_inf le_top ht) rank.central
  intro a ha v _ hv hw
  rcases rank.support _ ha _ hv hw with hp | hn
  · let r := p.root a hp
    obtain ⟨c,rfl⟩ := rank.spans ha r.plus.vector_weight (r.plus_vector rank.support hd hp) hw
    exact r.plus.velocity (B := ⊤ ⊓ H) (fun t => ⟨Subgroup.mem_top _,(hm _ hp t).1⟩) c
  · let r := p.root (-a) hn
    have hw' : FL.T.Weight a r.minus.vector := by simpa only [neg_neg] using r.minus.vector_weight
    obtain ⟨c,rfl⟩ := rank.spans ha hw' (r.minus_vector rank.support hd hn) hw
    exact r.minus.velocity (B := ⊤ ⊓ H) (fun t => ⟨Subgroup.mem_top _,(hm _ hn t).2⟩) c

-- Private declarations are audited here while in scope.
#check @of_conjugate_parameter
#print axioms of_conjugate_parameter

end LeviCheck.Position
end
