import CharTwo.LocalShortPrimitive

/-!
# The replacement map for perpendicular root spaces

The map fixes every weight except the centers of three-term strings.
There it raises to the top and applies the actual Weyl representative.
It sends the middle to the bottom and spans all bottom weights except
the original root line.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice CharTwo.Local
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a b : F.P} {v : G.lie}

omit [Infinite K] [CharP K 2] [Algebra.FiniteType K A] in
theorem perpSpace_mem (hs : b ∈ d.signedRoots) (hp : Lattice.pair b (d.coroot a) = 0)
    (hv : F.T.Weight b v) : v ∈ d.perpSpace a := by
  apply Submodule.subset_span
  rcases (d.mem_signedRoots _).mp hs with he|he
  · exact ⟨b,Finset.mem_filter.mpr ⟨he,hp⟩,Or.inl hv⟩
  exact ⟨-b,Finset.mem_filter.mpr ⟨he,by rw [neg_pair,hp,neg_zero]⟩,
    Or.inr (by rw [neg_neg];exact hv)⟩

namespace DominantRoot
variable (g : d.DominantRoot a) (h : p.RootSpaces)

def shifted : G.lie →ₗ[K] G.lie :=
  LinearMap.id - (p.lowerMap a).comp (g.up h) +
    (localAd (p.root _ g.root).n).comp (g.up h)

include g h

theorem unchanged (hc : ¬d.StringCenter a b) (hv : F.T.Weight b v) : g.shifted h v = v := by
  change v - p.lowerMap a (g.up h v) + localAd _ (g.up h v) = v
  rw [g.up_zero h hc hv,map_zero,map_zero,sub_zero,add_zero]

theorem shifted_zero (hv : F.T.Weight 0 v) : g.shifted h v = v :=
  g.unchanged h (fun hc => hc.ne rfl) hv

theorem shifted_at (hc : d.StringCenter a b) (hv : F.T.Weight b v) :
    g.shifted h v = localAd (p.root _ g.root).n (g.up h v) := by
  change v - p.lowerMap a (g.up h v) + localAd _ (g.up h v) = _
  rw [g.lower_up h hc hv,sub_self,zero_add]

theorem shifted_weight (hc : d.StringCenter a b) (hv : F.T.Weight b v) :
    F.T.Weight (b-a) (g.shifted h v) := by
  rw [g.shifted_at h hc hv]
  have hw := (p.root _ g.root).implements.adjoint (g.up_weight h hc hv)
  rw [map_add,d.reflection_neg _ g.root,d.reflection_apply,hc.perp,zero_smul,
    sub_zero,add_comm,← sub_eq_add_neg] at hw
  exact hw

theorem shifted_inj (hc : d.StringCenter a b) (hv : F.T.Weight b v)
    (he : g.shifted h v = 0) : v = 0 := by
  rw [g.shifted_at h hc hv] at he
  have hz := (localAdEquiv (p.root _ g.root).n).map_eq_zero_iff.mp he
  rw [← g.lower_up h hc hv,hz,map_zero]

theorem shifted_kernel (hc : d.StringCenter a b) (hv : F.T.Weight b v) :
    p.lowerMap a (g.shifted h v) = 0 :=
  g.outside (p.lower_weight g.root (g.shifted_weight h hc hv))
    (by rw [sub_pair,sub_pair,hc.perp,g.two];decide)

theorem bottom_preimage (hb : b ≠ -a) (hp : Lattice.pair b (d.coroot a) = -2)
    (hv : F.T.Weight b v) (hn : v ≠ 0) : v ∈ (d.perpSpace a).map (g.shifted h) := by
  let r := p.root _ g.root
  have he : d.rootReflection a b = a+(b+a) := by
    rw [reflection_apply,hp,neg_smul,sub_neg_eq_add,show (2:ℤ) = 1+1 from rfl,
      add_smul,one_smul,add_left_comm]
  have hw := r.implements.adjoint hv
  rw [he] at hw
  have hc : d.StringCenter a (b+a) := ⟨fun e => hb (eq_neg_of_add_eq_zero_left e),
    by rw [add_pair,hp,g.two];decide,g.pos_weight hw ((localAdEquiv r.n).map_ne_zero_iff.mpr hn)
      (by rw [add_pair,add_pair,g.two,hp];decide)⟩
  have hz := p.lower_weight g.root hw
  rw [add_sub_cancel_left] at hz
  refine ⟨_,perpSpace_mem (hc.signed g) hc.perp hz,?_⟩
  rw [g.shifted_at h hc hz,g.up_lower h hc hw,← localAd_mul,
    show (p.root _ g.root).n * r.n = 1 by nth_rw 1 [← r.inv];exact inv_mul_cancel _,
    localAd_one]

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
