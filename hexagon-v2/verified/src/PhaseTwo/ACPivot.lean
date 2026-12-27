import PhaseTwo.ACParity

/-!
# An odd pivot at every stage of the cascade

For the highest root of any remaining component, sum its pairings with
the simple coroots of its support. The result is the corresponding sum
of row deficits weighted by root coefficients. It cannot be one by the
parity identity, so it is two. Hence at each positive pairing the coroot
coefficient is one, and that coordinate vanishes on the remaining coroots.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {S : Finset F.P} (L : HighestCoords d S)

def HighestCoords.back (L : HighestCoords d S) (i : Node d) :=
  Lattice.pair L.a (d.coroot i.val)

omit [CharP K 2] [Algebra.FiniteType K A]

theorem HighestCoords.back_nonneg (s : Supported d S) {i : Node d} (hi : i ∈ L.nodes) :
    0 ≤ L.back i := by
  have g : d.Grade S L.a := ⟨s.sub,L.high⟩
  have hp := g.nonneg (L.active s hi)
  rcases hp.eq_or_lt with h|h
  · exact ((d.pair_zero_iff (node_root i) (s.sub.sub L.high.1)).mp h.symm).ge
  · exact ((d.pair_positive_iff (node_root i) (s.sub.sub L.high.1)).mp h).le

omit [IsAlgClosed K] in
theorem HighestCoords.self_sum (s : Supported d S) : ∑ i ∈ L.nodes, L.v i * L.back i = 2 := by
  rw [Finset.sum_subset (Finset.subset_univ L.nodes) (by
    intro i _ hi
    have h := (L.comem i).not.mp hi
    have := L.copos i
    rw [show L.v i = 0 by omega,zero_mul])]
  unfold HighestCoords.back
  rw [← pair_coSum,L.coroots]
  exact (d.reflection _ (s.sub.sub L.high.1)).1

omit [IsAlgClosed K] in
theorem HighestCoords.back_eq (j : Node d) :
    L.back j = ∑ i ∈ L.nodes, L.u i * cartan d i j := by
  rw [Finset.sum_subset (Finset.subset_univ L.nodes) (by
    intro i _ hi
    have h := (L.mem i).not.mp hi
    have := L.pos i
    rw [show L.u i = 0 by omega,zero_mul])]
  rw [HighestCoords.back,← L.roots,rootSum,sum_pair]
  exact Finset.sum_congr rfl fun i _ => smul_pair _ _ _

omit [IsAlgClosed K] in
theorem HighestCoords.sum_deficit :
    ∑ i ∈ L.nodes, L.back i = ∑ j ∈ L.nodes, L.u j * deficit d L.nodes j := by
  simp only [L.back_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum]
  simp only [off_entry,Finset.sum_sub_distrib,Finset.sum_ite_eq,hi,ite_true,deficit]

theorem HighestCoords.sum_ne_one (s : Supported d S) (hs : d.RootSupport)
    (h : RowBound d) (μ : OddWeights d) : ∑ i ∈ L.nodes, L.back i ≠ 1 := by
  rw [L.sum_deficit]
  intro he
  have hp := even_deficit hs h L.nodes (d.metric L.a L.a) (fun _ hi => L.longest s hs hi)
  have heq : (∑ i ∈ L.nodes, if d.metric i.val i.val = d.metric L.a L.a
      then deficit d L.nodes i else 0) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i hi
    have hd := deficit_nonneg hs h L.nodes i
    have hl := Finset.single_le_sum (f := fun j => L.u j * deficit d L.nodes j)
      (fun j _ => mul_nonneg (L.pos j) (deficit_nonneg hs h L.nodes j)) hi
    rw [he] at hl
    rcases hd.eq_or_lt with hz|hz
    · rw [← hz,mul_zero,ite_self]
    have hu := (L.mem i).mp hi
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ deficit d L.nodes i by omega) hu.le
    have hu' : L.u i = 1 := by omega
    rw [ite_eq_left (L.one_longest s hs μ hu'),hu',one_mul]
  rw [heq,Int.even_iff] at hp
  omega

theorem HighestCoords.pivot (s : Supported d S) (hs : d.RootSupport)
    (h : RowBound d) (μ : OddWeights d) :
    ∃ i ∈ L.nodes, 0 < L.back i ∧ L.v i = 1 := by
  have hp : 0 < ∑ i ∈ L.nodes, L.back i := by
    by_contra! hn
    have hz (i : Node d) (hi : i ∈ L.nodes) : L.back i = 0 := by
      have hl := Finset.single_le_sum (f := L.back) (fun _ hk => L.back_nonneg s hk) hi
      exact le_antisymm (hl.trans hn) (L.back_nonneg s hi)
    have ht := L.self_sum s
    rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi,mul_zero])] at ht
    omega
  by_contra! hn
  have hle : 2 * ∑ i ∈ L.nodes, L.back i ≤ 2 := by
    rw [Finset.mul_sum]
    refine le_trans (b := ∑ i ∈ L.nodes, L.v i * L.back i) ?_ (L.self_sum s).le
    apply Finset.sum_le_sum
    intro i hi
    rcases (L.back_nonneg s hi).eq_or_lt with he|he
    · rw [← he,mul_zero,mul_zero]
    have hv := hn i hi he
    have hg := (L.comem i).mp hi
    exact mul_le_mul_of_nonneg_right (by omega) he.le
  have := L.sum_ne_one s hs h μ
  omega

theorem odd_pivot (s : Supported d S) (hs : d.RootSupport) (hd : d.NoDouble)
    (h : RowBound d) (μ : OddWeights d) (ha : Lattice.Highest S a) :
    ∃ x : F.P, Odd (Lattice.pair x (d.coroot a)) ∧
      ∀ b ∈ d.perp S a, Lattice.pair x (d.coroot b) = 0 := by
  obtain ⟨u,v,hu,hv,hup,hvp,he⟩ := root_coords hs hd (s.sub.sub ha.1)
  let c : HighestCoords d S := ⟨a,ha,u,v,hu,hv,hup,hvp,he⟩
  obtain ⟨i,_,hp,hi⟩ := c.pivot s hs h μ
  change 0 < Lattice.pair a (d.coroot i.val) at hp
  change v i = 1 at hi
  refine ⟨μ.weight i,?_,?_⟩
  · rw [← hv,μ.pair_coSum,hi,one_mul,Int.odd_iff]
    omega
  intro b hb
  have t := s.perp hs hd ha
  obtain ⟨q,r,hq,hr,_,_,he'⟩ := root_coords hs hd (t.sub.sub hb)
  have hz : q i = 0 := by
    by_contra hn
    have he := (Finset.mem_filter.mp (t.support b hb q hq i hn)).2
    exact hp.ne' ((d.pair_zero_iff (node_root i) (s.sub.sub ha.1)).mp he)
  rw [← hr,μ.pair_coSum,(he' i).mp hz,zero_mul]

end
end CharTwo.PhaseTwo.AC
