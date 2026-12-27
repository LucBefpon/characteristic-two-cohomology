import CharTwo.BarLeading

/-!
# The diagonal detects critical words

For a weakly decreasing list the corresponding polynomial coefficient
is the value on that tuple, provided all strictly earlier tuple values
vanish. This avoids division by factorials in characteristic two.
-/
namespace CharTwo.Bar.PBW
noncomputable section
open MvPolynomial Cochain Block

variable {ι : Type}

def exponents : List ι → (ι →₀ ℕ)
  | [] => 0
  | i :: l => Finsupp.single i 1 + exponents l

theorem exponents_of_notMem [DecidableEq ι] {j : ι} {l : List ι} (h : j ∉ l) :
    exponents l j = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have he : j ≠ i := fun he => h (he ▸ List.mem_cons_self)
    have hn : j ∉ l := fun hl => h (List.mem_cons_of_mem _ hl)
    simp [exponents, Ne.symm he, ih hn]

variable {K V : Type} [Field K] [NonUnitalRing V] [Module K V]
  [LinearOrder ι] [Fintype ι] (v : ι → V)

theorem critical_coeff (l : List ι) (hd : l.Pairwise (· ≥ ·)) (f : Cochain K V)
    (hf : f ∈ piece K V l.length)
    (hz : ∀ a : List ι, index a < index l → f (a.map v) = 0) :
    (diagonal v f).coeff (exponents l) = f (l.map v) := by
  induction l generalizing f with
  | nil =>
    rw [of_mem_piece_zero hf, AlgHom.commutes, ← C_eq_algebraMap]
    simp [exponents, Cochain.algebraMap_apply]
  | cons i l ih =>
    rw [diagonal_rec, mem_piece.mp hf [] (by simp), map_zero, zero_add, coeff_sum,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [exponents, coeff_X_mul]
      exact ih (List.pairwise_cons.mp hd).2 (shift (v i) f) (shift_mem hf _)
        (fun a ha => hz (i :: a) (index_cons ha i))
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · have hs : diagonal v (shift (v j) f) = 0 := by
          apply diagonal_zero_of_labels v (shift_mem hf _)
          intro a ha
          exact hz (j :: a) (index_smaller_head h ha)
        rw [hs, mul_zero]
        rfl
      · have hn : j ∉ i :: l := by
          intro hm
          rcases List.mem_cons.mp hm with he | he
          · exact hj he
          · exact (not_le_of_gt h) ((List.pairwise_cons.mp hd).1 j he)
        rw [coeff_X_mul', ite_eq_right (by
          rw [Finsupp.mem_support_iff]
          exact not_not.mpr (exponents_of_notMem hn))]

theorem critical_zero (l : List ι) (hd : l.Pairwise (· ≥ ·)) {n : ℕ} (f : Cochain K V)
    (hf : f ∈ piece K V n) (hdiag : diagonal v f = 0)
    (hl : ∀ w, rank w < rank (l.map single) → read v f w = 0) :
    read v f (l.map single) = 0 := by
  rw [read_singles]
  by_cases he : l.length = n
  · subst n
    have hz (a : List ι) (ha : index a < index l) : f (a.map v) = 0 := by
      rw [← read_singles]
      exact hl _ (by simpa [rank] using ha)
    rw [← critical_coeff v l hd f hf hz, hdiag]
    rfl
  · exact mem_piece.mp hf _ (by simpa using he)

end
end CharTwo.Bar.PBW
