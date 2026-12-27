import PhaseTwo.ManuscriptLateReducedCover

/-! # Theorem 12.6, no residual étale quotient in type C

A product of type C diagrams includes isolated A₁ and either labeling
of B₂. In the character group of the covering kernel, every Cartan row
vanishes. With two cancellable, the last row forces its two coordinates
to agree. The chain propagates this equality back to its first row.
-/
namespace PhaseTwo.ManuscriptLate.SymplecticBlocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 880000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {i j : Node d} {l : List (Node d)}

/-- Every simple node is in an isolated Cartan chain of type C. -/
def AllC (d : F.Data) : Prop :=
  ∀ i : Node d, ∃ l : List (Node d), i ∈ l ∧ l.Nodup ∧
    ClosedIn d Finset.univ l.toFinset ∧ CartanChain d 2 l

def χ (i : Node d) : KernelChars d := Submodule.Quotient.mk (Pi.single i 1)

def row (l : List (Node d)) (i : Node d) : KernelChars d :=
  ∑ j ∈ l.toFinset, off d i j • χ j

theorem off_relation (i : Node d) :
    (2 : ℤ) • χ i = ∑ j, off d i j • χ j := by
  let π := (restriction d).range.mkQ
  have he : (2 : ℤ) • (Pi.single i 1 : Node d → ℤ) -
      (∑ j, off d i j • (Pi.single j 1 : Node d → ℤ)) = restriction d i.val := by
    funext k
    change _ = cartan d i k
    rw [off_entry]
    simp [Pi.single_apply,Finset.sum_apply,eq_comm]
  have hz : π (restriction d i.val) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  rw [← he,map_sub,map_sum,map_smul,sub_eq_zero] at hz
  simp only [map_smul] at hz
  exact hz

theorem row_cons (hi : i ∉ l) (j : Node d) :
    row (i::l) j = off d j i • χ i + row l j := by
  rw [row,row,List.toFinset_cons,Finset.sum_insert (by simpa using hi)]

theorem first_row (hc : CartanChain d 2 (i::j::l)) (hn : (i::j::l).Nodup) :
    row (i::j::l) i = χ j := by
  obtain ⟨hi,hj⟩ := List.nodup_cons.mp hn
  rw [row_cons hi,off_diag,zero_smul,zero_add,row_cons (List.nodup_cons.mp hj).1,
    hc.first,one_smul]
  suffices h : row l i = 0 by rw [h,add_zero]
  cases hc with
  | two => simp [row]
  | cons _ _ hf _ =>
    exact Finset.sum_eq_zero fun k hk => by rw [hf k (List.mem_toFinset.mp hk),zero_smul]

theorem double_cancel (μ : OddWeights d) {x y : KernelChars d}
    (he : (2 : ℤ) • x = (2 : ℤ) • y) : x = y := by
  apply sub_eq_zero.mp
  have hz : (2 : ℕ) • (x-y) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ,Nat.cast_ofNat,smul_sub,he,sub_self]
  have h := μ.annihilate (x-y)
  rwa [add_smul,mul_comm,mul_smul,hz,smul_zero,one_smul,zero_add] at h

variable [IsAlgClosed K]

theorem constant (μ : OddWeights d) (hc : CartanChain d 2 l) (hn : l.Nodup)
    (hr : ∀ z ∈ l.tail, (2 : ℤ) • χ z = row l z) :
    ∀ x ∈ l, ∀ y ∈ l, χ x = χ y := by
  induction hc with
  | one i =>
    intro x hx y hy
    simp only [List.mem_singleton] at hx hy
    rw [hx,hy]
  | @two i j _ hb =>
    have he := hr j (by simp)
    rw [row_cons (List.nodup_cons.mp hn).1,hb] at he
    have hz : row [j] j = 0 := by simp [row,off_diag]
    rw [hz,add_zero] at he
    have hh := double_cancel μ he
    intro x hx y hy
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all only
  | @cons i j k l _ hb hf ht ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hn
    have hs : ∀ z ∈ (j::k::l).tail, (2 : ℤ) • χ z = row (j::k::l) z := by
      intro z hz
      have h := hr z (List.mem_cons_of_mem j hz)
      rwa [row_cons hi,(off_zero i z).mp (hf z hz),zero_smul,zero_add] at h
    have hh := ih hnd hs
    have he := hr j (by simp)
    rw [row_cons hi,hb,one_smul,first_row ht hnd,hh k (by simp) j (by simp),two_zsmul] at he
    have hij := add_right_cancel he
    have hv (x : Node d) (hx : x ∈ i::j::k::l) : χ x = χ j := by
      rcases List.mem_cons.mp hx with rfl|h
      · exact hij.symm
      exact hh _ h _ (by simp)
    exact fun x hx y hy => (hv x hx).trans (hv y hy).symm

theorem head_zero (μ : OddWeights d) (hc : CartanChain d 2 l) (hn : l.Nodup)
    (hr : ∀ z ∈ l, (2 : ℤ) • χ z = row l z) (i : Node d) (hi : i ∈ l) : χ i = 0 := by
  cases l with
  | nil => simp at hi
  | cons j l =>
    have hh := constant μ hc hn (fun z hz => hr z (List.mem_cons_of_mem j hz))
    rw [hh i hi j (by simp)]
    have he := hr j (by simp)
    cases l with
    | nil =>
      apply double_cancel μ
      simpa [row,off_diag] using he
    | cons k l =>
      rw [first_row hc hn,hh k (by simp) j (by simp),two_zsmul] at he
      exact add_left_cancel (he.trans (add_zero _).symm)

theorem vanishes (hs : d.RootSupport) (h : AllC d) (μ : OddWeights d) (i : Node d) :
    χ i = 0 := by
  obtain ⟨l,hi,hn,hb,hc⟩ := h i
  refine head_zero μ hc hn ?_ i hi
  intro z hz
  rw [off_relation]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j hj hj'
  have he : off d z j = 0 := le_antisymm
    (le_of_not_gt fun hp => hj' (hb z (List.mem_toFinset.mpr hz) j hj hp)) (off_nonneg hs z j)
  rw [he,zero_smul]

theorem onto (hs : d.RootSupport) (h : AllC d) (μ : OddWeights d) :
    Function.Surjective (restriction d) := by
  intro u
  have he : u = ∑ i, u i • (Pi.single i 1 : Node d → ℤ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change u ∈ (restriction d).range
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ ((Submodule.Quotient.mk_eq_zero _).mp (vanishes hs h μ i))

end
end PhaseTwo.ManuscriptLate.SymplecticBlocks
