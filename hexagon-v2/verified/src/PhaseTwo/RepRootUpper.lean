import PhaseTwo.RepRootTop
import PhaseTwo.RepFixedRoot

/-!
# Action of singleton parameters on the shifted representatives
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

local notation "Top" => secondRoot (αr)
local notation "Up" => g.up h
variable (q : F.Parameter c) (hc : c ∈ d.roots)
    (hq : Lattice.pair c (d.coroot a) = 0) (hs : ¬d.StringCenter a c)

include g hc hq hs

theorem single_param_E (z : K) : localAd (q.u z) Eₐ = Eₐ := by
  apply q.fixed_of_terms
  intro n hn
  by_contra hne
  apply center_multiple g hc hs n
  have hp : Lattice.pair ((n:ℤ) • c) (d.coroot a) = 0 := by rw [smul_pair,hq,mul_zero]
  exact ⟨smul_ne_zero (by omega : (n:ℤ) ≠ 0) ((d.positive _).mp hc).1,hp,
    g.pos_weight (q.term_weight (αr).plus.vector_weight _) hne (by rw [add_pair,g.two,hp];decide)⟩

theorem single_param_F (z : K) : localAd (q.u z) Fₐ = Fₐ := by
  apply q.fixed_of_terms
  intro n hn
  by_contra hne
  apply center_multiple g hc hs n
  have hp : Lattice.pair ((n:ℤ) • c) (d.coroot a) = 0 := by rw [smul_pair,hq,mul_zero]
  have hv := q.term_weight (p.vectors_weight g.root) n
  have hr : -(-a+(n:ℤ) • c) ∈ d.roots := by
    have hd : Lattice.pair (-a+(n:ℤ) • c) (d.coroot a) < 0 := by
      rw [add_pair,neg_pair,g.two,hp];decide
    have hm : -a+(n:ℤ) • c ≠ 0 := fun he => by rw [he,zero_pair] at hd; exact lt_irrefl _ hd
    exact (g.support _ hm _ hne hv).resolve_left (fun h => (g.nonneg h).not_gt hd)
  rw [neg_add,neg_neg] at hr
  have hm : d.StringCenter a (-((n:ℤ) • c)) :=
    ⟨neg_ne_zero.mpr (smul_ne_zero (by omega : (n:ℤ) ≠ 0) ((d.positive _).mp hc).1),
      by rw [neg_pair,hp,neg_zero],hr⟩
  simpa only [neg_neg] using hm.negative g

theorem single_param_lower (z : K) (x : G.lie) :
    p.lowerMap a (localAd (q.u z) x) = localAd (q.u z) (p.lowerMap a x) := by
  unfold RootGroups.lowerMap
  rw [← localAd_ad,single_param_F (p := p) g q hc hq hs]

include h

theorem single_param_up_center (hb : d.StringCenter a b) (hu : F.T.Weight b u) (z : K) :
    Up (localAd (q.u z) u) = localAd (q.u z) (Up u) := by
  have hz : Up (p.lowerMap a (localAd (q.u z) (Up u))) = localAd (q.u z) (Up u) := by
    obtain ⟨N,_,he⟩ := q.expansion (Up u)
    rw [he,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_smul,map_smul]
    by_cases ht : q.term (Up u) n = 0
    · rw [ht,map_zero,map_zero]
    have hw := q.term_weight (g.up_weight h hb hu) n
    rw [add_assoc] at hw
    have hm : d.StringCenter a (b+(n:ℤ) • c) := by
      have hp : Lattice.pair (b+(n:ℤ) • c) (d.coroot a) = 0 := by
        rw [add_pair,smul_pair,hq,hb.perp,mul_zero,add_zero]
      refine ⟨fun hh => ?_,hp,g.pos_weight hw ht (by rw [add_pair,g.two,hp];decide)⟩
      apply center_multiple g hc hs n
      rw [eq_neg_of_add_eq_zero_right hh]
      exact hb.negative g
    rw [g.up_lower h hm hw]
  rwa [single_param_lower g q hc hq hs,g.lower_up h hb hu] at hz

theorem single_param_up_slice (hu : d.Slice a b u) (z : K) :
    Up (localAd (q.u z) u) = localAd (q.u z) (Up u) := by
  by_cases hb : d.StringCenter a b
  · exact single_param_up_center g h q hc hq hs hb hu.weight z
  rw [g.up_zero h hb hu.weight,map_zero]
  obtain ⟨N,_,he⟩ := q.expansion u
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro n _
  have hm : ¬d.StringCenter a (b+(n:ℤ) • c) := by
    rcases hu.source with hh|⟨rfl,_⟩
    · exact single_string g hh hc hu.perp hq hb hs n
    rw [zero_add]
    exact center_multiple g hc hs n
  rw [map_smul,g.up_zero h hm (q.term_weight hu.weight n),smul_zero]

theorem single_param_up (hu : u ∈ d.flatSpace a) (z : K) :
    Up (localAd (q.u z) u) = localAd (q.u z) (Up u) := by
  apply flat_induction hu
  · exact fun s => single_param_up_slice g h q hc hq hs s z
  · simp only [map_zero]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]
  intro k x hx
  rw [map_smul,map_smul,map_smul,map_smul,hx]

theorem single_param_shift (hu : u ∈ d.flatSpace a) (z : K) :
    Sh (localAd (q.u z) u) = localAd (q.u z) (Sh u) := by
  have he : (αr).n * q.u z = q.u z * (αr).n := by
    apply mul_inv_eq_iff_eq_mul.mp
    apply fixed_parameter_commutes (w := reflEquiv d a g.root) h g.reduced (αr).implements
    · rw [sq]
      exact (inv_eq_iff_mul_eq_one.mp (αr).inv)
    exact Finset.mem_filter.mpr ⟨(d.mem_signedRoots _).mpr (Or.inl hc),
      by rw [refl_apply,hq,zero_smul,sub_zero]⟩
  change localAd _ u - p.lowerMap a (Up (localAd _ u)) + localAd _ (Up (localAd _ u)) =
    localAd _ (u - p.lowerMap a (Up u) + localAd _ (Up u))
  rw [single_param_up g h q hc hq hs hu,single_param_lower g q hc hq hs,
    map_add,map_sub,← localAd_mul,he,localAd_mul]


end PhaseTwo.Rep
