import PhaseTwo.ACMarkers

/-!
# Propagation along the support of a highest coroot

At a node already reached with coefficient one, either the pairing with
the highest coroot or the preceding edge accounts for one of the two
units in the row identity. There is room for at most one unreached
neighbor, with coefficient and outgoing multiplicity both one.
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

theorem Crown.induction (c : Crown d) (hs : d.RootSupport) (hex : d.Expansion)
    (w : d.Representative) (ha : AntiFixedCocharEqCascadeSpan d)
    (P : Node d → Prop)
    (start : ∀ i, 0 < c.out i → P i)
    (step : ∀ i j, P i → off d i j = 1 →
      (∀ k, k ≠ j → 0 < off d i k → P k) → P j) :
    ∀ i, 0 < c.v i → c.v i = 1 ∧ P i := by
  classical
  let Q := fun i => c.v i = 1 ∧ P i
  let T := fun i => Q i ∧ (0 < c.out i ∨ ∃ k, 0 < off d i k ∧ Q k)
  have start' (i : Node d) (h : 0 < c.out i) : T i :=
    ⟨⟨c.mark_one hs hex w ha h,start i h⟩,Or.inl h⟩
  have next (i j : Node d) (hi : T i) (hij : 0 < off d i j) : T j := by
    refine ⟨?_,Or.inr ⟨i,(off_pos hs).mp hij,hi.1⟩⟩
    by_cases hj : Q j
    · exact hj
    let f : Node d → ℤ := fun k => off d i k * c.v k
    let s := Finset.univ.filter (fun k => ¬Q k)
    have hj' : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have hn (k : Node d) : 0 ≤ f k := mul_nonneg (off_nonneg hs i k) (c.nonneg k)
    have hp : 0 < c.v i := by rw [hi.1.1]; decide
    have hp' (k : Node d) (h : 0 < off d i k) : 0 < f k :=
      mul_pos h (c.closed hs hp h)
    have hbound : ∑ k ∈ s, f k ≤ 1 := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ Q f
      change ∑ k ∈ Finset.univ.filter Q, f k + ∑ k ∈ s, f k =
        ∑ k, off d i k * c.v k at h
      rw [c.row,hi.1.1] at h
      rcases hi.2 with h'|⟨k,hk,hq⟩
      · have := Finset.sum_nonneg (s := Finset.univ.filter Q) (f := f) (fun k _ => hn k)
        omega
      · have hk' : k ∈ Finset.univ.filter Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
        have := (hp' k hk).trans_le (Finset.single_le_sum (f := f) (fun k _ => hn k) hk')
        have := c.out_nonneg hs i
        omega
    have hz := Finset.sum_erase_add s f hj'
    have hz' := Finset.sum_nonneg (s := s.erase j) (f := f) (fun k _ => hn k)
    have hjf := hp' j hij
    have hval : f j = 1 := by omega
    have hjv := c.closed hs hp hij
    have hv : c.v j = 1 := by
      have := mul_le_mul_of_nonneg_right (show 1 ≤ off d i j by omega) hjv.le
      change off d i j * c.v j = 1 at hval
      omega
    have he : off d i j = 1 := by
      simpa only [f,hv,mul_one] using hval
    refine ⟨hv,step i j hi.1.2 he ?_⟩
    intro k hkj hk
    by_contra hkp
    have hm : k ∈ s.erase j := Finset.mem_erase.mpr ⟨hkj,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hkp h.2⟩⟩
    have := (hp' k hk).trans_le (Finset.single_le_sum (f := f) (fun k _ => hn k) hm)
    omega
  let u := fun i => if T i then (0 : ℤ) else c.v i
  have hu (i : Node d) (hn : u i ≠ 0) : Lattice.pair i.val (coSum d u) = 0 := by
    have ht : ¬T i := by
      intro hh
      exact hn (ite_eq_left hh)
    have hv : c.out i = 0 := le_antisymm
      (le_of_not_gt (fun h => ht (start' i h))) (c.out_nonneg hs i)
    have he : ∑ j, off d i j * u j = ∑ j, off d i j * c.v j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : T j
      · have hz : off d i j = 0 := le_antisymm
          (le_of_not_gt fun hj => ht (next j i h ((off_pos hs).mp hj))) (off_nonneg hs i j)
        rw [hz,zero_mul,zero_mul]
      rw [show u j = c.v j from ite_eq_right h]
    rw [row_pair,he,c.row,show u i = c.v i from ite_eq_right ht,hv,sub_zero,sub_self]
  intro i hi
  have h := cartan_nondegenerate hs hu i
  by_cases ht : T i
  · exact ht.1
  rw [show u i = c.v i from ite_eq_right ht] at h
  exact (hi.ne' h).elim

theorem Crown.all_one (c : Crown d) (hs : d.RootSupport) (hex : d.Expansion)
    (w : d.Representative) (ha : AntiFixedCocharEqCascadeSpan d)
    {i : Node d} (hi : 0 < c.v i) : c.v i = 1 :=
  (c.induction hs hex w ha (fun _ => True) (fun _ _ => trivial)
    (fun _ _ _ _ _ => trivial) i hi).1

/-- The sum of simple coroots is dominant, in the given Cartan convention. -/
def RowBound (d : F.Data) : Prop :=
  ∀ i : Node d, ∑ j, off d i j ≤ 2

theorem rowBound (hs : d.RootSupport) (hd : d.NoDouble) (hex : d.Expansion)
    (w : d.Representative) (ha : AntiFixedCocharEqCascadeSpan d) :
    RowBound d := by
  intro i
  obtain ⟨c,hi⟩ := crown_cover hs hd i
  have he : ∑ j, off d i j = ∑ j, off d i j * c.v j := by
    apply Finset.sum_congr rfl
    intro j _
    rcases (off_nonneg hs i j).eq_or_lt with hj|hj
    · rw [← hj,zero_mul]
    rw [c.all_one hs hex w ha (c.closed hs hi hj),mul_one]
  rw [he,c.row,c.all_one hs hex w ha hi]
  have := c.out_nonneg hs i
  omega

end
end CharTwo.PhaseTwo.AC
