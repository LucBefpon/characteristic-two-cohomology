import PhaseTwo.ACCrown

/-!
# Nodes pairing positively with the highest coroot

The coefficient at such a node must be one. Otherwise it is two, and this
is the unique node pairing positively. Opposition then fixes it. The integral
anti-fixed lattice would force its coroot to pair evenly with the highest
root, contradicting the value one.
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


omit [CharP K 2] [Algebra.FiniteType K A]

omit [IsAlgClosed K] in
theorem anti_even (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (ha : AntiFixedCocharEqCascadeSpan d) (hb : b ∈ d.cascade)
    {y : F.Y} (hy : dualW0 d y = -y) : Even (Lattice.pair b y) := by
  have hh := ha _ hy
  clear hy
  induction hh using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,rfl⟩ := h
    by_cases hea : b = a
    · subst a
      rw [(d.reflection _ (d.recursion.subset hb)).1]
      exact ⟨1,rfl⟩
    rw [hex.orthogonal hw hb ha hea]
    exact Even.zero
  | zero => rw [pair_zero]; exact Even.zero
  | add _ _ _ _ hx hy => rw [pair_add]; exact hx.add hy
  | smul n _ _ hx => rw [pair_smul]; exact hx.mul_left _

theorem Crown.opp_back (c : Crown d) (hs : d.RootSupport) (hex : d.Expansion)
    (w : d.Representative) (i : Node d) :
    c.back (opp (hs.opposes hex) w.involutive i) = c.back i := by
  have hh : -d.w₀ c.root = c.root :=
    ((d.mem_Γ _).mp (hex.root_gamma w.involutive _ (c.mem hs))).symm
  have h := (hs.opposes hex).pair w c.root i.val (node_root i)
  rw [hh] at h
  exact h

theorem Crown.mark_one (c : Crown d) (hs : d.RootSupport) (hex : d.Expansion)
    (w : d.Representative) (ha : AntiFixedCocharEqCascadeSpan d)
    {i : Node d} (hi : 0 < c.out i) : c.v i = 1 := by
  let o := hs.opposes hex
  let j := opp o w.involutive i
  have hb := (c.back_pos i).mpr hi
  have hv := c.marked hs hi
  have hn (k : Node d) : 0 ≤ c.v k * c.back k := mul_nonneg (c.nonneg k) (c.back_nonneg hs k)
  have hs' := Finset.sum_erase_add (Finset.univ : Finset (Node d))
    (fun k => c.v k * c.back k) (Finset.mem_univ i)
  rw [c.back_sum] at hs'
  have hp := Finset.sum_nonneg (s := Finset.univ.erase i) (f := fun k => c.v k * c.back k)
    (fun k _ => hn k)
  by_contra hne
  have hm : 2 ≤ c.v i := by omega
  have hvb := mul_le_mul_of_nonneg_right hm hb.le
  have hg : c.back i = 1 := by omega
  have he : j = i := by
    by_contra hji
    have hbj : c.back j = c.back i := c.opp_back hs hex w i
    have hb' : 0 < c.back j := by omega
    have hv' := c.marked hs ((c.back_pos j).mp hb')
    have hle := Finset.single_le_sum (f := fun k => c.v k * c.back k)
      (fun k _ => hn k) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have := mul_pos hv' hb'
    omega
  have hd := dual_node o w i
  change opp o w.involutive i = i at he
  rw [he] at hd
  have heven : Even (c.back i) := anti_even hex w.involutive ha (c.mem hs) hd
  obtain ⟨n,hn⟩ := heven
  omega

theorem Crown.no_other (c : Crown d) (hs : d.RootSupport) (hd : d.NoDouble)
    (hex : d.Expansion) (hw : d.InvolutiveLongest)
    {i : Node d} (hi : 0 < c.out i) (hb : b ∈ d.cascade) (hne : b ≠ c.root)
    (μ : OddWeights d) : Lattice.pair (μ.weight i) (d.coroot b) = 0 := by
  obtain ⟨u,v,hu,hv,hup,_,he⟩ := root_coords hs hd (d.recursion.subset hb)
  have h := hex.orthogonal hw hb (c.mem hs) hne
  rw [← hu,rootSum,sum_pair] at h
  simp only [smul_pair] at h
  change (∑ j, u j * c.out j) = 0 at h
  have hle := Finset.single_le_sum (f := fun j => u j * c.out j)
    (fun j _ => mul_nonneg (hup j) (c.out_nonneg hs j)) (Finset.mem_univ i)
  rw [h] at hle
  have hui := le_antisymm (nonpos_of_mul_nonpos_left hle hi) (hup i)
  rw [← hv,μ.pair_coSum,(he i).mp hui,zero_mul]

theorem Crown.natural (c : Crown d) (hs : d.RootSupport) (hd : d.NoDouble)
    (hex : d.Expansion) (w : d.Representative) (ha : AntiFixedCocharEqCascadeSpan d)
    {i : Node d} (hi : 0 < c.out i) (μ : OddWeights d) :
    Natural d (μ.weight i) μ.r := by
  refine ⟨?_,?_,?_⟩
  · rw [hs.positive.dominant_simple]
    intro a h
    have hp := μ.pair i ⟨a,h⟩
    change Lattice.pair (μ.weight i) (d.coroot (⟨a,h⟩ : Node d).val) ≥ 0
    rw [hp]
    split <;> omega
  · intro a h
    change Lattice.pair (μ.weight i) (d.coroot (⟨a,h⟩ : Node d).val) = 0 ∨ _
    have hp := μ.pair i ⟨a,h⟩
    by_cases he : i = (⟨a,h⟩ : Node d)
    · exact Or.inr (hp.trans (ite_eq_left he))
    exact Or.inl (hp.trans (ite_eq_right he))
  · rw [degree_sum,Finset.sum_eq_single c.root]
    · rw [← c.expansion,μ.pair_coSum,c.mark_one hs hex w ha hi,one_mul]
    · exact fun b hb hne => c.no_other hs hd hex w.involutive hi hb hne μ
    · exact fun h => (h (c.mem hs)).elim

end
end CharTwo.PhaseTwo.AC
