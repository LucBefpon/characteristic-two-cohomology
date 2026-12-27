import PhaseTwo.ACConverse

/-!
# Explicit Cartan diagrams of types A and C

Rows in our convention are roots. In a chain of length at least two,
the successive entries above the diagonal are all −1. The entries below
the diagonal are −1 apart from a possible −2 in the last row. The latter
case is type C, with the long simple root at the end.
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


/-- The ordered off-diagonal entries of a Cartan block. -/
inductive CartanChain (d : F.Data) (last : ℤ) : List (Node d) → Prop
  | one (i : Node d) : CartanChain d last [i]
  | two {i j : Node d} (forward : off d i j = 1) (back : off d j i = last) :
      CartanChain d last [i,j]
  | cons {i j k : Node d} {l : List (Node d)} (forward : off d i j = 1)
      (back : off d j i = 1) (far : ∀ z ∈ k :: l, off d i z = 0)
      (tail : CartanChain d last (j :: k :: l)) :
      CartanChain d last (i :: j :: k :: l)

def ClosedIn (d : F.Data) (S T : Finset (Node d)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ S, 0 < off d i j → j ∈ T

/-- Each simple root belongs to an isolated Cartan block of type A or C.
This includes a rank-two diagram with a double edge in either labeling. -/
def TypeAC (d : F.Data) : Prop :=
  ∀ i : Node d, ∃ l : List (Node d), i ∈ l ∧ l.Nodup ∧
    ClosedIn d Finset.univ l.toFinset ∧ (CartanChain d 1 l ∨ CartanChain d 2 l)

omit [CharP K 2] [Algebra.FiniteType K A]

variable {i j k : Node d} {l : List (Node d)} {last : ℤ}

omit [IsAlgClosed K] in
theorem CartanChain.first (h : CartanChain d last (i :: j :: l)) : off d i j = 1 := by
  cases h with
  | two h _ => exact h
  | cons h _ _ _ => exact h

omit [IsAlgClosed K] in
theorem CartanChain.low (h : CartanChain d last (i :: l)) (hn : (i::l).Nodup) :
    ∑ j ∈ (i :: l).toFinset, off d i j ≤ 1 := by
  cases h with
  | one => simp [off_diag]
  | @two _ j h _ =>
    have hi : i ∉ [j].toFinset := by simpa using (List.nodup_cons.mp hn).1
    rw [List.toFinset_cons,Finset.sum_insert hi,off_diag,zero_add]
    simp [h]
  | @cons _ j k l h _ hf _ =>
    obtain ⟨hi,h'⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ (j::k::l).toFinset := by simpa using hi
    have hj' : j ∉ (k::l).toFinset := by simpa using (List.nodup_cons.mp h').1
    rw [List.toFinset_cons,Finset.sum_insert hi',off_diag,zero_add,
      List.toFinset_cons,Finset.sum_insert hj',h]
    rw [Finset.sum_eq_zero (fun z hz => hf z (List.mem_toFinset.mp hz)), add_zero]

theorem CartanChain.bound (h : CartanChain d last l) (hl : last ≤ 2) (hn : l.Nodup) :
    ∀ i ∈ l, ∑ j ∈ l.toFinset, off d i j ≤ 2 := by
  induction h with
  | one i =>
    intro z hz
    have hz' : z = i := by simpa using hz
    subst z
    simp [off_diag]
  | @two i j h h' =>
    intro z hz
    have hi : i ∉ [j].toFinset := by simpa using (List.nodup_cons.mp hn).1
    rw [List.toFinset_cons,Finset.sum_insert hi]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · simp [off_diag,h]
    · simpa [off_diag,h'] using hl
  | @cons i j k l h h' hf ht ih =>
    intro z hz
    rcases List.mem_cons.mp hz with hz|hz
    · subst z
      exact le_trans ((CartanChain.cons h h' hf ht).low hn) (by decide)
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ (j::k::l).toFinset := by simpa using hi
    rw [List.toFinset_cons,Finset.sum_insert hi']
    rcases List.mem_cons.mp hz with hz|hz'
    · subst z
      rw [h']
      have := ht.low hnd
      omega
    rw [(off_zero i z).mp (hf z hz'),zero_add]
    exact ih hnd z hz

theorem TypeAC.rowBound (h : TypeAC d) (hs : d.RootSupport) : RowBound d := by
  intro i
  obtain ⟨l,hi,hn,hc,h⟩ := h i
  have he : ∑ j ∈ l.toFinset, off d i j = ∑ j, off d i j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hj'
    exact le_antisymm (le_of_not_gt fun hp =>
      hj' (hc _ (List.mem_toFinset.mpr hi) _ hj hp)) (off_nonneg hs i j)
  rw [← he]
  rcases h with h|h <;> exact h.bound (by decide) hn i hi

theorem low_vertex (hs : d.RootSupport) (h : RowBound d)
    (S : Finset (Node d)) (hn : S.Nonempty) :
    ∃ i ∈ S, ∑ j ∈ S, off d i j ≤ 1 := by
  by_contra! hh
  let u : Node d → ℤ := fun i => if i ∈ S then 1 else 0
  have hu (i : Node d) (hi : u i ≠ 0) : Lattice.pair i.val (coSum d u) = 0 := by
    have him : i ∈ S := by
      by_contra hn
      exact hi (ite_eq_right hn)
    have he : ∑ j, off d i j * u j = ∑ j ∈ S, off d i j := by
      symm
      rw [← Finset.sum_filter_of_ne (p := fun j => j ∈ S) (s := Finset.univ)
        (f := fun j => off d i j * u j) (by
          intro j _ hj
          by_contra h
          exact hj (by rw [show u j = 0 from ite_eq_right h,mul_zero]))]
      have hf : Finset.univ.filter (fun j => j ∈ S) = S := by ext; simp
      rw [hf]
      exact Finset.sum_congr rfl fun j hj => by rw [show u j = 1 from ite_eq_left hj,mul_one]
    rw [row_pair,he,show u i = 1 from ite_eq_left him]
    have hl := hh i him
    have hu := deficit_nonneg hs h S i
    unfold deficit at hu
    omega
  obtain ⟨i,hi⟩ := hn
  have hz := cartan_nondegenerate hs hu i
  rw [show u i = 1 from ite_eq_left hi] at hz
  omega

end
end CharTwo.PhaseTwo.AC
