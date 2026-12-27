import PhaseTwo.ACWeights

/-!
# The highest coroot of each component

Its support is closed under adjacency. At a node with coefficient one,
the sum of the weighted off-diagonal entries is at most two, and at most
one when the node pairs positively with the highest coroot.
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


structure Crown (d : F.Data) where
  root : F.P
  high : Lattice.Highest d.roots root
  v : Node d → ℤ
  nonneg : ∀ i, 0 ≤ v i
  expansion : coSum d v = d.coroot root

def Crown.out (c : Crown d) (i : Node d) := Lattice.pair i.val (d.coroot c.root)
def Crown.back (c : Crown d) (i : Node d) := Lattice.pair c.root (d.coroot i.val)
def off (d : F.Data) (i j : Node d) : ℤ := if i = j then 0 else -cartan d i j

omit [CharP K 2] [Algebra.FiniteType K A]

theorem rootSum_injective (hs : d.RootSupport) : Function.Injective (rootSum d) := by
  intro u v he
  have hz : rootSum d (u-v) = 0 := by
    simp only [rootSum, Pi.sub_apply,sub_smul,Finset.sum_sub_distrib] at he ⊢
    rw [he,sub_self]
  funext i
  exact sub_eq_zero.mp (rootSum_eq_zero hs hz i)

theorem closure_coords (hs : d.RootSupport) (hd : d.NoDouble)
    (ha : a ∈ AddSubmonoid.closure (d.roots : Set F.P)) :
    ∃ u : Node d → ℤ, rootSum d u = a ∧ ∀ i, 0 ≤ u i := by
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨u,_,hu,_,hup,_⟩ := root_coords hs hd hx
    exact ⟨u,hu,hup⟩
  | zero => exact ⟨0,by simp [rootSum],fun _ => le_rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl,hup⟩ := hx
    obtain ⟨v,rfl,hvp⟩ := hy
    exact ⟨u+v,by simp only [rootSum,Pi.add_apply,add_smul,Finset.sum_add_distrib],
      fun i => add_nonneg (hup i) (hvp i)⟩

theorem crown_cover (hs : d.RootSupport) (hd : d.NoDouble) (i : Node d) :
    ∃ c : Crown d, 0 < c.v i := by
  obtain ⟨a,ha,h⟩ := hs.positive.above (Finset.Subset.refl _) (node_root i)
  obtain ⟨u,v,hu,hv,_,hvp,he⟩ := root_coords hs hd ha.1
  obtain ⟨t,ht,htp⟩ := closure_coords hs hd h
  have hc : u = t + Pi.single i 1 := by
    apply rootSum_injective hs
    have hadd (u v : Node d → ℤ) : rootSum d (u+v) = rootSum d u + rootSum d v := by
      simp only [rootSum,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    rw [hu,hadd,ht,rootSum_single,one_smul,sub_add_cancel]
  have hp : u i ≠ 0 := by
    rw [hc,Pi.add_apply,Pi.single_eq_same]
    have := htp i
    omega
  exact ⟨⟨a,ha,v,hvp,hv⟩,lt_of_le_of_ne (hvp i) (Ne.symm (mt (he i).mpr hp))⟩

theorem Crown.mem (c : Crown d) (hs : d.RootSupport) : c.root ∈ d.cascade := by
  obtain ⟨D,_,he⟩ := hs.subsystem.extract d.recursion c.high
  rw [he]
  exact Finset.mem_insert_self _ _

omit [IsAlgClosed K] in
theorem Crown.out_nonneg (c : Crown d) (hs : d.RootSupport) (i : Node d) :
    0 ≤ c.out i :=
  Grade.nonneg ⟨hs.subsystem,c.high⟩ (node_root i)

theorem Crown.back_pos (c : Crown d) (i : Node d) :
    0 < c.back i ↔ 0 < c.out i := d.pair_positive_iff c.high.1 (node_root i)

theorem Crown.back_nonneg (c : Crown d) (hs : d.RootSupport) (i : Node d) :
    0 ≤ c.back i := by
  rcases (c.out_nonneg hs i).eq_or_lt with h|h
  · exact ((d.pair_zero_iff (node_root i) c.high.1).mp h.symm).ge
  · exact ((c.back_pos i).mpr h).le

omit [IsAlgClosed K] in
theorem Crown.back_sum (c : Crown d) : ∑ i, c.v i * c.back i = 2 := by
  unfold Crown.back
  rw [← pair_coSum,c.expansion]
  exact (d.reflection _ c.high.1).1

omit [IsAlgClosed K] in
theorem off_diag (i : Node d) : off d i i = 0 := ite_eq_left rfl

theorem off_nonneg (hs : d.RootSupport) (i j : Node d) : 0 ≤ off d i j := by
  unfold off
  split
  · exact le_rfl
  · exact neg_nonneg.mpr (cartan_other hs (by assumption))

theorem off_zero (i j : Node d) : off d i j = 0 ↔ off d j i = 0 := by
  by_cases he : i = j
  · subst j
    exact Iff.rfl
  rw [off,off,ite_eq_right he,ite_eq_right (Ne.symm he),neg_eq_zero,neg_eq_zero,cartan_zero i j]

theorem off_pos (hs : d.RootSupport) {i j : Node d} :
    0 < off d i j ↔ 0 < off d j i :=
  ⟨fun h => lt_of_le_of_ne (off_nonneg hs j i) (Ne.symm (mt (off_zero j i).mp h.ne')),
   fun h => lt_of_le_of_ne (off_nonneg hs i j) (Ne.symm (mt (off_zero i j).mp h.ne'))⟩

omit [IsAlgClosed K] in
theorem off_entry (i j : Node d) :
    cartan d i j = (if i = j then 2 else 0) - off d i j := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,cartan_diag,off_diag,sub_zero]
  rw [ite_eq_right h,off,ite_eq_right h,zero_sub,neg_neg]

omit [IsAlgClosed K] in
theorem row_pair (i : Node d) (u : Node d → ℤ) :
    Lattice.pair i.val (coSum d u) = 2 * u i - ∑ j, off d i j * u j := by
  rw [pair_coSum]
  change ∑ j, u j * cartan d i j = _
  simp only [off_entry,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [mul_comm (u i) 2]
  exact congrArg (fun z => 2 * u i - z) (Finset.sum_congr rfl fun j _ => mul_comm _ _)

omit [IsAlgClosed K] in
theorem Crown.row (c : Crown d) (i : Node d) :
    ∑ j, off d i j * c.v j = 2 * c.v i - c.out i := by
  have he := row_pair i c.v
  rw [c.expansion] at he
  unfold Crown.out
  omega

theorem Crown.entry_le (c : Crown d) (hs : d.RootSupport) (i j : Node d) :
    off d i j * c.v j ≤ 2 * c.v i - c.out i := by
  rw [← c.row]
  exact Finset.single_le_sum (f := fun k => off d i k * c.v k)
    (fun k _ => mul_nonneg (off_nonneg hs i k) (c.nonneg k)) (Finset.mem_univ j)

theorem Crown.closed (c : Crown d) (hs : d.RootSupport) {i j : Node d}
    (hi : 0 < c.v i) (hij : 0 < off d i j) : 0 < c.v j := by
  have h := lt_of_lt_of_le (mul_pos ((off_pos hs).mp hij) hi) (c.entry_le hs j i)
  have := c.out_nonneg hs j
  omega

theorem Crown.marked (c : Crown d) (hs : d.RootSupport) {i : Node d}
    (hi : 0 < c.out i) : 0 < c.v i := by
  have := c.entry_le hs i i
  rw [off_diag,zero_mul] at this
  omega

end
end CharTwo.PhaseTwo.AC
