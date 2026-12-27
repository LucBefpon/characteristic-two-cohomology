import PhaseTwo.ACHighest

/-!
# A parity identity for the long simple roots

Restrict to any subset of the diagram and count row deficits relative to two.
The sum over the longest vertices is even. Internal edges are counted twice
and an edge from a longer vertex to a shorter one has multiplicity two.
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

theorem even_symmetric_sum {ι : Type} (S : Finset ι) (f : ι → ι → ℤ)
    (hd : ∀ i, f i i = 0) (he : ∀ i ∈ S, ∀ j ∈ S, Even (f i j + f j i)) :
    Even (∑ i ∈ S, ∑ j ∈ S, f i j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hp : Even (∑ j ∈ S, (f i j + f j i)) :=
      Finset.even_sum _ fun j hj => he i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
    have ht := ih (fun j hj k hk => he j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hi,hd,zero_add,Finset.sum_add_distrib] at hp ⊢
    rw [← add_assoc]
    exact hp.add ht

def deficit (d : F.Data) (T : Finset (Node d)) (i : Node d) : ℤ :=
  2 - ∑ j ∈ T, off d i j

theorem deficit_nonneg (hs : d.RootSupport) (h : RowBound d) (T : Finset (Node d))
    (i : Node d) : 0 ≤ deficit d T i :=
  sub_nonneg.mpr (le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun j _ _ => off_nonneg hs i j)) (h i))

theorem entry_bound (hs : d.RootSupport) (h : RowBound d) (i j : Node d) :
    off d i j ≤ 2 :=
  (Finset.single_le_sum (f := off d i) (fun k _ => off_nonneg hs i k)
    (Finset.mem_univ j)).trans (h i)

theorem off_length (i j : Node d) :
    off d i j * d.metric j.val j.val = off d j i * d.metric i.val i.val := by
  by_cases he : i = j
  · subst j
    rfl
  rw [off,off,ite_eq_right he,ite_eq_right (Ne.symm he),neg_mul,neg_mul,
    cartan,cartan,d.metric_pair (node_root j),d.metric_pair (node_root i),d.metric_symm]

theorem off_equal (i j : Node d) (he : d.metric i.val i.val = d.metric j.val j.val) :
    off d i j = off d j i := by
  have h := off_length i j
  rw [he] at h
  exact mul_right_cancel₀ (d.metric_pos ((d.positive _).mp (node_root j)).1).ne' h

theorem off_even (hs : d.RootSupport) (h : RowBound d) (i j : Node d)
    (hlt : d.metric j.val j.val < d.metric i.val i.val) : Even (off d i j) := by
  have hn := off_nonneg hs i j
  have hu := entry_bound hs h i j
  have he : off d i j ≠ 1 := by
    intro he
    have hij : 0 < off d j i := (off_pos hs).mp (by omega)
    have hl := off_length i j
    rw [he,one_mul] at hl
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ off d j i by omega) (d.metric_nonneg i.val)
    omega
  rw [Int.even_iff]
  omega

theorem even_deficit (hs : d.RootSupport) (h : RowBound d) (T : Finset (Node d))
    (m : ℤ) (hm : ∀ i ∈ T, d.metric i.val i.val ≤ m) :
    Even (∑ i ∈ T, if d.metric i.val i.val = m then deficit d T i else 0) := by
  let f := fun i j : Node d => if d.metric i.val i.val = m then off d i j else 0
  have he : ∀ i ∈ T, ∀ j ∈ T, Even (f i j + f j i) := by
    intro i hi j hj
    have h₁ := hm i hi
    have h₂ := hm j hj
    unfold f
    split <;> split
    · exact ⟨off d i j,by rw [off_equal i j (by omega)]⟩
    · rw [add_zero]; exact off_even hs h i j (by omega)
    · rw [zero_add]; exact off_even hs h j i (by omega)
    · exact ⟨0,rfl⟩
  have hh := even_symmetric_sum T f (by intro i; simp [f,off_diag]) he
  have ht : Even (∑ i ∈ T, if d.metric i.val i.val = m then (2:ℤ) else 0) := by
    apply Finset.even_sum
    intro i _
    split
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  have heq : (∑ i ∈ T, if d.metric i.val i.val = m then deficit d T i else 0) =
      (∑ i ∈ T, if d.metric i.val i.val = m then (2:ℤ) else 0) -
      (∑ i ∈ T, ∑ j ∈ T, f i j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : d.metric i.val i.val = m <;> simp [e,f,deficit]
  rw [heq]
  exact ht.sub hh

variable {S : Finset F.P} (L : HighestCoords d S)

theorem HighestCoords.length_coeff (s : Supported d S) (μ : OddWeights d) (i : Node d) :
    L.v i * d.metric L.a L.a = L.u i * d.metric i.val i.val := by
  let m := (↑(2*μ.r+1 : ℕ) : ℤ)
  have hm : m ≠ 0 := by unfold m; omega
  apply mul_left_cancel₀ hm
  have hsum : d.metric L.a (μ.weight i) =
      ∑ j, d.metric (L.u j • j.val) (μ.weight i) := by
    conv_lhs => rw [← L.roots]
    exact metric_sum_left _ (fun j : Node d => L.u j • j.val) _
  have hx (j : Node d) : 2 * d.metric (L.u j • j.val) (μ.weight i) =
      L.u j * ((if i = j then m else 0) * d.metric j.val j.val) := by
    rw [metric_smul,d.metric_symm j.val,mul_left_comm,← d.metric_pair (node_root j),μ.pair]
  calc
    m * (L.v i * d.metric L.a L.a) =
        Lattice.pair (μ.weight i) (d.coroot L.a) * d.metric L.a L.a := by
      rw [← L.coroots,μ.pair_coSum]
      unfold m
      ring
    _ = 2 * d.metric L.a (μ.weight i) := by
      rw [d.metric_pair (s.sub.sub L.high.1),d.metric_symm]
    _ = _ := by
      rw [hsum,Finset.mul_sum,Finset.sum_eq_single i]
      · rw [hx,ite_eq_left rfl,mul_left_comm]
      · intro j _ hj
        rw [hx,ite_eq_right (Ne.symm hj),zero_mul,mul_zero]
      · exact fun hh => (hh (Finset.mem_univ _)).elim

theorem HighestCoords.one_longest (s : Supported d S) (hs : d.RootSupport)
    (μ : OddWeights d) {i : Node d} (hi : L.u i = 1) :
    d.metric i.val i.val = d.metric L.a L.a := by
  have hmem := (L.mem i).mpr (show 0 < L.u i by omega)
  have hpos := (L.comem i).mp hmem
  have hl := L.longest s hs hmem
  have hm := mul_le_mul_of_nonneg_right (show 1 ≤ L.v i by omega) (d.metric_nonneg L.a)
  rw [L.length_coeff s μ,hi,one_mul,one_mul] at hm
  exact le_antisymm hl hm

end
end CharTwo.PhaseTwo.AC
