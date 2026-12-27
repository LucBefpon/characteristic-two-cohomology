import PhaseTwo.ManuscriptEarlyKoszulSeries

/-! # Coordinate ideals as shifted twists -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable (S : Series d R) (q : d.SectionData)

def Series.twist (μ : F.P) : Parts R A where
  part a := if 0 ≤ a then d.inducedSpace (μ+S.weight a) else ⊥
  mul {a b x y} hx hy := by
    by_cases hn : x = 0
    · rw [hn,zero_smul];exact Submodule.zero_mem _
    split at hy
    · next hb =>
      rw [ite_eq_left (add_nonneg (R.pos hx hn) hb),map_add,add_left_comm]
      exact inducedSpace_mul (S.mem hx) hy
    · rw [Submodule.mem_bot] at hy
      rw [hy,smul_zero];exact Submodule.zero_mem _
  pos {a x} hx hn := by
    split at hx
    · assumption
    · rw [Submodule.mem_bot] at hx
      exact (hn hx).elim
  finite a := by
    by_cases h : 0 ≤ a
    · rw [ite_eq_left h];exact finite_spaces q _
    · rw [ite_eq_right h];exact Module.Finite.iff_fg.mpr Submodule.fg_bot

omit [CharP K 2] in
theorem Series.twist_eq (μ : F.P) (ha : 0 ≤ a) :
    S.twist q μ a = d.inducedSpace (μ+S.weight a) := ite_eq_left ha

omit [CharP K 2] in
theorem Series.twist_mem {x : A} (hx : x ∈ S.twist q μ a) :
    x ∈ d.inducedSpace (μ+S.weight a) := by
  by_cases h : x = 0
  · rw [h];exact Submodule.zero_mem _
  · rwa [← S.twist_eq q μ ((S.twist q μ).pos hx h)]

omit [CharP K 2] in
theorem Series.twist_neg (μ : F.P) (ha : ¬ 0 ≤ a) : S.twist q μ a = ⊥ :=
  ite_eq_right ha

omit [CharP K 2] in
theorem Series.twist_zero : S.twist q 0 = R.reg := by
  apply Parts.ext
  intro a
  by_cases ha : 0 ≤ a
  · rw [S.twist_eq q _ ha,zero_add,R.reg_apply,S.piece ha]
  · rw [S.twist_neg q _ ha]
    exact (eq_bot_iff.mpr fun _ hx => by rw [Submodule.mem_bot];exact Parts.of_neg hx ha).symm

omit [CharP K 2] in
theorem Series.color_eq (μ : F.P) (i : I) :
    colors (S.twist q μ) {i} =
      (S.twist q (μ+S.weight (atom i))).shift (atom i) (atom_nonneg i) := by
  apply Parts.ext
  intro a
  rw [colors_apply,hit_single]
  change _ = S.twist q (μ+S.weight (atom i)) (a-atom i)
  by_cases h : 0 ≤ a-atom i
  · have ha := (atom_nonneg i).trans (sub_nonneg.mp h)
    have hi : 0 < a i := lt_of_lt_of_le (by simp [atom]) (sub_nonneg.mp h i)
    rw [ite_eq_left hi,S.twist_eq q _ ha,S.twist_eq q _ h,map_sub]
    congr 1
    abel
  · rw [S.twist_neg q _ h]
    split
    · next hi =>
      exact S.twist_neg q _ (fun ha => h (sub_nonneg.mpr (atom_le ha hi)))
    · rfl

end
end PhaseTwo.Manuscript.Koszul
