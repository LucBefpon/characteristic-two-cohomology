import CharTwo.BarCorrection

/-!
# Acyclicity of the kernel of the diagonal

Each fixed cohomological degree has only finitely many basis tuples.
Repeatedly applying the matched-cut correction kills all of them. The
primitive vanishes on the diagonal, which is crucial to lifting cycles.
-/

namespace CharTwo.Bar.PBW
noncomputable section
open MvPolynomial

variable {K V ι : Type} [Field K] [CharP K 2] [NonUnitalRing V] [Module K V]
    [IsScalarTower K V V] [SMulCommClass K V V]
    [LinearOrder ι] [Fintype ι] (v : ι → V) (P : Presentation K v)
    (hchain : ∀ g : Cochain K V, diagonal v g = 0 → diagonal v (d K V g) = 0)

include P hchain

theorem clear_before (n : ℕ) (f : Cochain K V) (hf : f ∈ piece K V (n+1))
    (hc : d K V f = 0) (he : diagonal v f = 0) (k : ℕ) :
    ∃ g : Cochain K V, g ∈ piece K V n ∧ diagonal v g = 0 ∧
      ∀ w, rank w < k → read v (f - d K V g) w = 0 := by
  induction k with
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨g, hg, hdiag, hz⟩ := ih
    let r := f - d K V g
    have hr : r ∈ piece K V (n+1) := (piece K V _).sub_mem hf (d_mem_piece hg)
    have hrc : d K V r = 0 := by unfold r; rw [map_sub, hc, d_sq, sub_zero]
    have hre : diagonal v r = 0 := by unfold r; rw [map_sub, he, hchain g hdiag, sub_zero]
    refine ⟨g + correction v P n k r, (piece K V _).add_mem hg (correction_mem _ _ _ _ _), ?_, ?_⟩
    · rw [map_add, hdiag, correction_diagonal, zero_add]
    · rw [map_add, ← sub_sub]
      exact clear_layer v P hchain n k r hr hrc hre hz

/-- A homogeneous primitive of one degree less, still in the kernel. -/
theorem kernel_exact_succ (n : ℕ) (f : Cochain K V) (hf : f ∈ piece K V (n+1))
    (hc : d K V f = 0) (he : diagonal v f = 0) :
    ∃ g : Cochain K V, g ∈ piece K V n ∧ diagonal v g = 0 ∧ d K V g = f := by
  let s := shortWords (Block ι) (n+1)
  obtain ⟨g, hg, hdiag, hz⟩ := clear_before v P hchain n f hf hc he (s.sup rank + 1)
  refine ⟨g, hg, hdiag, Eq.symm (sub_eq_zero.mp ?_)⟩
  apply cochain_zero_of_basis P.basis
  intro w
  rw [Presentation.basis_eq v P]
  by_cases hw : w.length = n + 1
  · have hs : w ∈ s := mem_shortWords.mpr hw.le
    exact hz w (Nat.lt_succ_of_le (Finset.le_sup hs))
  · exact mem_piece.mp ((piece K V _).sub_mem hf (d_mem_piece hg)) _ (by simpa using hw)

theorem kernel_exact_piece (n : ℕ) (f : Cochain K V) (hf : f ∈ piece K V n)
    (hc : d K V f = 0) (he : diagonal v f = 0) :
    ∃ g : Cochain K V, diagonal v g = 0 ∧ d K V g = f := by
  cases n with
  | zero =>
    rw [of_mem_piece_zero hf, AlgHom.commutes, ← C_eq_algebraMap] at he
    have hz : f [] = 0 := C_injective ι K (he.trans (map_zero _).symm)
    exact ⟨0, map_zero _, by rw [of_mem_piece_zero hf, hz, map_zero, map_zero]⟩
  | succ n =>
    obtain ⟨g, _, hg, hd⟩ := kernel_exact_succ v P hchain n f hf hc he
    exact ⟨g, hg, hd⟩

/-- The diagonal kernel is an acyclic subcomplex. No PBW statement
about the cohomology or its dimensions is assumed. -/
theorem kernel_exact (f : Cochain K V) (hc : d K V f = 0) (he : diagonal v f = 0) :
    ∃ g : Cochain K V, diagonal v g = 0 ∧ d K V g = f := by
  have hp (n : ℕ) : ∃ g : Cochain K V, diagonal v g = 0 ∧ d K V g = part K V n f := by
    apply kernel_exact_piece v P hchain n _ (part_mem _ _)
    · rw [d_part, hc, map_zero]
    · rw [diagonal_part, he, map_zero]
  choose g hdiag hd using hp
  obtain ⟨n, hn⟩ := sum_parts f
  refine ⟨∑ i ∈ Finset.range n, g i, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hdiag i
  · rw [map_sum]
    simpa only [hd] using hn

end
end CharTwo.Bar.PBW
