import PhaseTwo.ManuscriptLateOrthogonalAssembly

/-! # Theorem 12.6, the two possible last simple roots

In B the last root is short. The metric calculation identifies it
as the unique short simple root. In D the two arms of the fork
commute, so the two constructions of the shared section agree.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}
open CharTwo.PhaseTwo.AC
open CharTwo.Symbol CharTwo.Highest CharTwo.AstraSprint.Lines
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
variable {lam α : F.P} {p : d.RootGroups}

namespace Chain
variable (c : Chain d n)

structure EndB : Prop where
  endRoot : (c.s (last c.size)).val = c.u (last c.size)
  endPair : ∀ l, Lattice.pair (c.u l) (d.coroot (c.s (last c.size)).val) =
    if l = last c.size then 2 else 0

structure EndD : Prop where
  endRoot : (c.s (last c.size)).val = c.u (prev c.size) + c.u (last c.size)
  endPair : ∀ l, Lattice.pair (c.u l) (d.coroot (c.s (last c.size)).val) =
    (if l = prev c.size then 1 else 0) + (if l = last c.size then 1 else 0)

variable [IsAlgClosed K]

theorem lengths (h : c.EndB) (a : Node d) (ha : a ≠ c.s (last c.size)) :
    d.metric (c.s (last c.size)).val (c.s (last c.size)).val < d.metric a.val a.val := by
  let L (i : Fin n) := d.metric (c.s i).val (c.s i).val
  have hh : ∀ i, i ≠ last c.size → L (last c.size) < L i := by
    refine down_all (P := fun i => i ≠ last c.size → L (last c.size) < L i)
      c.size (fun hne => (hne rfl).elim) ?_
    intro i j hij ih hi
    have he : Lattice.pair (c.s j).val (d.coroot (c.s i).val) * L i =
        Lattice.pair (c.s i).val (d.coroot (c.s j).val) * L j := by
      unfold L
      rw [d.metric_pair (node_root _),d.metric_pair (node_root _),d.metric_symm]
    by_cases hj : j = last c.size
    · subst j
      have h1 : Lattice.pair (c.s (last c.size)).val (d.coroot (c.s i).val) = -1 := by
        rw [h.endRoot,c.pair_next hij]
      have h2 : Lattice.pair (c.s i).val (d.coroot (c.s (last c.size)).val) = -2 := by
        rw [c.root _ _ hij,sub_pair,h.endPair,h.endPair,ite_eq_right hi,ite_eq_left rfl,zero_sub]
      rw [h1,h2] at he
      have hp : 0 < L (last c.size) :=
        d.metric_pos ((d.positive _).mp (node_root (c.s (last c.size)))).1
      omega
    obtain ⟨k,hjk⟩ : ∃ k : Fin n, j.val+1 = k.val := by
      have ne : j.val ≠ n-1 := fun hh => hj (Fin.ext hh)
      exact ⟨⟨j.val+1,by omega⟩,rfl⟩
    have h1 : Lattice.pair (c.s j).val (d.coroot (c.s i).val) = -1 := by
      rw [c.root _ _ hjk,sub_pair,c.pair_next hij,c.eval _ _ hij,ite_eq_right (by omega : k ≠ i),
        ite_eq_right (by omega : k ≠ j),sub_zero,sub_zero]
    have h2 : Lattice.pair (c.s i).val (d.coroot (c.s j).val) = -1 := by
      rw [c.root _ _ hij,sub_pair,c.pair_first hjk,c.eval _ _ hjk,
        ite_eq_right (by omega : i ≠ j),ite_eq_right (by omega : i ≠ k),sub_zero,zero_sub]
    rw [h1,h2] at he
    have := ih hj
    omega
  obtain ⟨i,rfl⟩ := c.s.surjective a
  exact hh i (fun hi => ha (congrArg c.s hi))

variable [CharP K 2] [Algebra.FiniteType K A]

theorem B (red : G.Reductive) (p : d.RootGroups) (hd : Metric.Detected d) (h : c.EndB) :
    ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  obtain ⟨x,hx⟩ := c.upper red p
  have he := hx.extreme (last c.size)
  rw [← h.endRoot] at he
  obtain ⟨w,hw,ht⟩ := quadratic_last red p (c.nonzero _) (c.lengths h) he
  rw [h.endRoot] at hw
  obtain ⟨y,hy',hy⟩ := c.lower red p hw (edge_ne ht (hx.ne _))
  apply c.conclude red hd hx hy
  rw [← hy'] at ht
  apply short (a := f (last c.size)) ht
  intro a hf he
  exact c.fixed red hx hy a (by rw [h.endPair,ite_eq_right (outside_pair hf he)])

theorem D (red : G.Reductive) (p : d.RootGroups) (hd : Metric.Detected d) (h : c.EndD) :
    ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  let i := prev c.size
  let j := last c.size
  have hij : i.val+1 = j.val := prev_last c.size
  have hn : i ≠ j := by omega
  let r := rootAt p (c.s i)
  let q := rootAt p (c.s j)
  have hi : Lattice.pair (c.u i) (d.coroot (c.s j).val) = 1 := by
    rw [h.endPair,ite_eq_left rfl,ite_eq_right hn,add_zero]
  have hj : Lattice.pair (c.u j) (d.coroot (c.s j).val) = 1 := by
    rw [h.endPair,ite_eq_right hn.symm,ite_eq_left rfl,zero_add]
  obtain ⟨x,hx⟩ := c.upper red p
  obtain ⟨hw,ht⟩ := (hx.extreme i).step red q (node_root _) hi
  rw [show c.u i - (c.s j).val = -c.u j by rw [h.endRoot]; change c.u i - (c.u i+c.u j) = _; abel] at hw
  obtain ⟨y,hy',hy⟩ := c.lower red p hw (edge_ne ht (hx.ne _))
  have hz : Lattice.pair (c.s j).val (d.coroot (c.s i).val) = 0 := by
    rw [h.endRoot,add_pair,c.pair_first hij,c.pair_next hij,add_neg_cancel]
  have hc : y i = G.regularL q.n (x j) := by
    rw [hy.step i j hij,hx.step i j hij,hy']
    exact corner red r q (node_root _) hz (x i)
  have ht' := ((hx.extreme j).step red q (node_root _) hj).2
  rw [← hc] at ht'
  rw [← hy'] at ht
  apply c.conclude red hd hx hy
  apply long (a := f i) (b := e j) (by simp [e,f])
    (fun he => hn (congrArg Prod.fst he)) ht ht'
  intro a hf he hg hh
  exact c.fixed red hx hy a (by rw [h.endPair,ite_eq_right (outside_pair hf hg),
    ite_eq_right (outside_pair hh he),add_zero])

end Chain
end
end PhaseTwo.ManuscriptLate.Orthogonal
