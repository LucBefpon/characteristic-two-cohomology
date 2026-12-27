import PhaseTwo.ManuscriptEarlyHullStep

/-! # Finite chains between nested modules with complete rows -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

open PhaseTwo.ABDegree
variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

/-- If all the top values already lie in P, subtract a lift in P to
reduce the height. The overlap hypothesis ensures that the subtraction
stays in Q. -/
theorem drop_height (h : Full d V P) (ht : Q ≤ d.W V m) (hi : P ⊓ d.W V m ≤ Q)
    (hv : ∀ x ∈ Q, ∀ i : Label d m, ∀ g, value d V i.val g x ∈ P) :
    P ⊔ (Q ⊓ d.W V (m-1)) = P ⊔ Q := by
  refine le_antisymm (sup_le_sup_left inf_le_left _) (sup_le le_sup_left ?_)
  intro x hx
  let z : d.W V m := ⟨x,ht hx⟩
  obtain ⟨y,hy,he⟩ := lift_row red (h m) (rows red d V m z)
    (fun i g => by rw [read_rows]; exact hv x hx i g)
  refine Submodule.mem_sup.mpr ⟨y.val,hy,x-y.val,
    ⟨Submodule.sub_mem _ hx (hi ⟨hy,y.property⟩),?_⟩,add_sub_cancel _ _⟩
  apply (prev_iff (Submodule.sub_mem _ (ht hx) y.property)).mpr
  intro i g
  rw [map_sub,← read_rows red i y,he,read_rows]
  exact sub_self _

/-- A prescribed full submodule may serve as the initial stage. The
induction decreases the dimension of the part Q yet to be added. -/
theorem finite_extension_aux (hp : Weights.Stable V.onPoints P) (h : Full d V P)
    (n : ℕ) : ∀ Q : Submodule K M, Module.Finite K Q → Module.finrank K Q ≤ n →
      Weights.Stable V.onPoints Q → Full d V Q →
      (∃ m : ℤ, Q ≤ d.W V m ∧ P ⊓ d.W V m ≤ Q) → Series d V P (P ⊔ Q) := by
  induction n with
  | zero =>
    intro Q _ hdim _ _ _
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim),sup_bot_eq]
    exact CharTwo.Chain.refl _
  | succ n ih =>
    rintro Q hfin hdim hq hf ⟨m,ht,hi⟩
    by_cases hn : Q = ⊥
    · rw [hn,sup_bot_eq]; exact CharTwo.Chain.refl _
    let q := d.orderSectionData red
    obtain ⟨a,ha,x,hx,hx0,hh⟩ := LeviCheck.top_weight d V Q hq hn
      ((q.parameters.contracts q.positive).rational V).1
    have hi' : P ⊓ d.W V (d.height a) ≤ Q :=
      le_trans (inf_le_inf_left _ (d.W_mono V (d.W_weight V (ht hx) hh.1 hx0))) hi
    by_cases hv : ∀ z ∈ Q, ∀ i : Label d (d.height a), ∀ g, value d V i.val g z ∈ P
    · rw [← drop_height red h ha hi' hv]
      have hlt : Q ⊓ d.W V (d.height a - 1) < Q := by
        refine lt_of_le_of_ne inf_le_left fun he => ?_
        have hw := d.W_weight V (he.ge hx).2 hh.1 hx0
        omega
      have hl := Submodule.finrank_lt_finrank_of_lt hlt
      exact ih _ (finite_of_le hlt.le) (by omega)
        (fun g y hy => ⟨hq g _ hy.1,(d.split V).level_stable _ g _ hy.2⟩) (cut_full hf _)
        ⟨_,inf_le_right,le_inf (le_trans (inf_le_inf_left _ (d.W_mono V (by omega))) hi')
          inf_le_right⟩
    push Not at hv
    obtain ⟨z,hz,i,g,hg⟩ := hv
    have hi'' : Q ≤ d.W V (d.height i.val) := i.property.symm ▸ ha
    obtain ⟨T,hlt,hs,hf',ho,link⟩ := quotient_step red hp hq hf hi''
      (value_mem hq hz i.val g) (value_highest (hi'' hz) g) hg
    have hl := Submodule.finrank_lt_finrank_of_lt hlt
    exact (ih T (finite_of_le hlt.le) (by omega) hs hf'
      ⟨_,le_trans hlt.le ha,le_trans (le_inf inf_le_left hi') ho⟩).snoc link

theorem finite_extension (hp : Weights.Stable V.onPoints P) (hq : Weights.Stable V.onPoints Q)
    (h : Full d V P) (h' : Full d V Q) [Module.Finite K Q] (hl : P ≤ Q) :
    Series d V P Q := by
  by_cases hn : Q = ⊥
  · have hz := eq_bot_iff.mpr (hl.trans hn.le)
    rw [hz,hn]; exact CharTwo.Chain.refl _
  let q := d.orderSectionData red
  obtain ⟨a,ha,_⟩ := LeviCheck.top_weight d V Q hq hn
    ((q.parameters.contracts q.positive).rational V).1
  have hs := finite_extension_aux red hp h _ Q inferInstance le_rfl hq h'
    ⟨_,ha,inf_le_of_left_le hl⟩
  rwa [sup_eq_right.mpr hl] at hs

end
end PhaseTwo.Manuscript.Hull
