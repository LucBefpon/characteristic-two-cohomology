import PhaseTwo.ManuscriptEarlyKoszulNil

/-! # From one denominator to a whole space of sections -/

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

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

open LeviCheck.Power

omit [Fintype I] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem dom_mul (hμ : d.Dominant μ) (n : ℕ) : d.Dominant (n • μ) := by
  induction n with
  | zero => rw [zero_smul];exact dominant_zero _
  | succ n ih => rw [succ_nsmul];exact dominant_add ih hμ

theorem section_power_eq (red : G.Reductive) (hμ : d.Dominant μ) (n : ℕ) :
    d.inducedSpace μ ^ n = d.inducedSpace (n • μ) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul,Submodule.one_eq_span,constant_space (d.orderSectionData red)]
  | succ n ih =>
    rw [pow_succ,ih,multiplication red d (dom_mul hμ n) hμ,succ_nsmul]

omit [CharP K 2] in
theorem ann_piece (hf : Stage R n f) (hu : u ∈ ann S q f a μ)
    {m : ℕ} (hm : 0 < m) : piece G u m ≤ ann S q f a (m • μ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  change (∏ i, G.regularL (g i) u) ∈ ann S q f a ((m+1) • μ)
  rw [Fin.prod_univ_succ,succ_nsmul,add_comm (m • μ)]
  apply ann_mul S q f a μ (m • μ)
  exact Submodule.mul_mem_mul (ann_stable hf _ hu)
    (piece_induced hu.1 _ (piece_prod u (fun i : Fin m => g i.succ)))

theorem ann_power (red : G.Reductive) (hf : Stage R n f)
    (hμ : d.Dominant μ) (hne : ann S q f a μ ≠ ⊥) :
    ∃ m : ℕ, 0 < m ∧ d.inducedSpace (m • μ) ≤ ann S q f a (m • μ) := by
  let Z (m : ℕ) := ann S q f a (m • μ)
  let T := d.inducedSpace μ
  have hZ (n k : ℕ) : Z n * T^k ≤ Z (n+k) := by
    unfold T Z
    rw [section_power_eq red hμ,add_smul]
    exact ann_mul _ _ _ _ _ _
  have hx (x : A) (hx : x ∈ T) : ∃ m : ℕ, 0 < m ∧ x^m ∈ Z m := by
    have hh := ann_highest hf hne (principalMinor_spec red F d μ hμ)
    obtain ⟨m,hm⟩ := section_power red d hμ x hx
    exact ⟨_,Nat.two_pow_pos m,ann_piece hf hh (Nat.two_pow_pos m) hm⟩
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp (finite_spaces q μ)
  obtain ⟨m,hm,he⟩ := nil_bound hZ hx s (fun _ hy => hs.le (Submodule.subset_span hy))
  rw [hs,section_power_eq red hμ] at he
  exact ⟨m,hm,he⟩

end
end PhaseTwo.Manuscript.Koszul
