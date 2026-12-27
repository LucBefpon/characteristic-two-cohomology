import PhaseTwo.RepRootCenters

/-!
# The degree-two action of the positive root on grades zero and minus two
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h


def secondRoot (r : d.Root a) : G.lie →ₗ[K] G.lie :=
  localAd (r.plus.u 1) - (LinearMap.id + G.model.ad r.plus.vector)

include g

theorem root_path_weight (r : d.Root a) (hu : F.T.Weight b u)
    (hb : -2 ≤ Lattice.pair b (d.coroot a)) (z : K) :
    localAd (r.plus.u z) u = u + z • G.model.ad r.plus.vector u + z^2 • secondRoot r u ∧
      secondRoot r u = r.plus.term u 2 := by
  have hf (z : K) : localAd (r.plus.u z) u =
      u + z • G.model.ad r.plus.vector u + z^2 • r.plus.term u 2 := by
    obtain ⟨N,hN,he⟩ := r.plus.expansion_large u 3
    rw [he,← Finset.sum_subset (Finset.range_mono hN) (fun i _ hi => ?_)]
    · simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_smul,
        r.plus.term_zero,pow_one,r.plus.term_one,G.model.ad_symm u]
    have hi' := Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)
    have h₀ := g.outside (r.plus.term_weight hu i) (by rw [add_pair,smul_pair,g.two];omega)
    rw [h₀,smul_zero]
  have h₂ : secondRoot r u = r.plus.term u 2 := by
    change localAd (r.plus.u 1) u - (u + G.model.ad r.plus.vector u) = _
    rw [hf,one_pow,one_smul,one_smul,add_sub_cancel_left]
  exact ⟨by rw [h₂,hf],h₂⟩

theorem secondRoot_H (r : d.Root a) : secondRoot r r.corootTangent = 0 := by
  have hw := F.T.tangent_weight_zero r.coroot_mem
  rw [(root_path_weight g r hw (by rw [zero_pair];decide) 0).2]
  exact g.outside (r.plus.term_weight hw 2) (by rw [add_pair,smul_pair,g.two,zero_pair];decide)

theorem secondRoot_F : secondRoot (αr) Fₐ = Eₐ := by
  let r := αr
  have hh := F.T.tangent_weight_zero r.coroot_mem
  have hn := r.implements.adjoint r.plus.vector_weight
  rw [d.reflection_neg _ g.root] at hn
  have hf := r.minus.vector_weight
  have hs := root_path_weight g r hf (by rw [neg_pair,g.two]) 1
  have hu : F.T.Weight a (secondRoot r r.minus.vector) := by
    rw [hs.2]
    exact Grade.top_weight r hf
  have h₀ := ((d.positive _).mp g.root).1
  have h₁ : a ≠ -a := by
    intro e
    have h := congrArg (fun x => Lattice.pair x (d.coroot a)) e
    rw [neg_pair,g.two] at h
    contradiction
  have he := d.weightProj_other h₀ hh
  have hmul := hs.1
  rw [G.model.ad_symm,r.coroot_bracket g.root,one_smul,one_pow,one_smul] at hmul
  change d.weightProj a (localAd r.n r.plus.vector + localAd (r.plus.u 1) r.minus.vector +
    r.plus.vector) = 0 at he
  rw [hmul,map_add,map_add,map_add,map_add,d.weightProj_other h₁ hn,
    d.weightProj_other h₁ hf,d.weightProj_other h₀ hh,d.weightProj_same hu,
    d.weightProj_same r.plus.vector_weight,zero_add,zero_add,zero_add] at he
  rw [p.vectors_eq g.root]
  exact add_right_cancel (he.trans (twice K r.plus.vector).symm)

include h in
theorem root_path_shift (hu : u ∈ d.flatSpace a) (z : K) :
    localAd ((αr).plus.u z) (Sh u) =
      Sh u + z • G.model.ad Eₐ (Sh u) + z^2 • secondRoot (αr) (Sh u) := by
  apply flat_induction hu
  · intro b w s
    by_cases hc : d.StringCenter a b
    · exact (root_path_weight g (αr) (g.shifted_weight h hc s.weight)
        (by rw [sub_pair,s.perp,g.two];decide) z).1
    rw [g.unchanged h hc s.weight]
    exact (root_path_weight g (αr) s.weight (by rw [s.perp];decide) z).1
  · simp only [map_zero,smul_zero,zero_add]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy,smul_add,smul_add]
    abel
  intro c w hw
  rw [map_smul,map_smul,map_smul,map_smul,hw,smul_add,smul_add,
    smul_comm z c,smul_comm (z^2) c]


end PhaseTwo.Rep
