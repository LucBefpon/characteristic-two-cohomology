import PhaseTwo.ManuscriptEarlyKoszulExpand

/-! # The distinguished vector for a matrix-valued retraction -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Slots I} {S T : RingParts K A I}
variable {J : Type} [Fintype J]

variable {e : J → A} {c : Scalar R S} {σ : Expand S R J}

def diag (R : RingParts K A I) (X : Slots I) (he : ∀ j, e j ∈ R 0) :
    Arrow R X (layers X J) where
  col i j := if j.1 = i then e j.2 else 0
  mem i := rows_iff.mpr fun j => by
    change (if j.1 = i then e j.2 else 0) ∈ R (X.deg i - X.deg j.1)
    split
    · next h => rw [h,sub_self];exact he _
    · exact Submodule.zero_mem _

def select (R : RingParts K A I) (X : Slots I) (j : J) : Arrow R (layers X J) X where
  col i := if i.2 = j then Pi.single i.1 1 else 0
  mem i := by
    split
    · exact rows_single _ i.1 (by change (1:A) ∈ R (X.deg i.1-X.deg i.1)
                                  rw [sub_self];exact R.unit)
    · exact Submodule.zero_mem _

omit [Fintype I] in
theorem diag_act (he : ∀ j, e j ∈ R 0) (x : X.idx → A) (i : X.idx) (j : J) :
    (diag R X he).act A x (i,j) = e j * x i := by
  rw [Arrow.apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [diag,ite_true,smul_eq_mul]
  · intro k _ hk
    simp only [diag,ite_eq_right (Ne.symm hk),zero_smul]

omit [Fintype I] in
theorem select_act (x : (layers X J).idx → A) (i : X.idx) (j : J) :
    (select R X j).act A x i = x (i,j) := by
  rw [Arrow.apply,Finset.sum_eq_single_of_mem (i,j) (Finset.mem_univ _)]
  · simp only [select,ite_true,Pi.single_eq_same,one_smul]
  · rintro ⟨k,l⟩ _ hk
    by_cases h : l = j
    · subst l
      have hn : i ≠ k := by rintro rfl;exact hk rfl
      simp only [select,ite_true,Pi.single_eq_of_ne hn,zero_smul]
    · simp only [select,ite_eq_right h,Pi.zero_apply,zero_smul]

omit [Fintype I] in
theorem select_diag (he : ∀ j, e j ∈ R 0) (j : J) (hj : e j = 1) (X : Slots I) :
    (select R X j).comp (diag R X he) = Arrow.id R X := by
  apply Arrow.ext
  intro i
  funext l
  rw [Arrow.comp_col,select_act]
  by_cases h : l = i
  · subst l;simp only [diag,Arrow.id,ite_true,hj,Pi.single_eq_same]
  · simp only [diag,Arrow.id,ite_eq_right h,Pi.single_eq_of_ne h]

structure Pairing (c : Scalar R S) (σ : Expand S R J) where
  e : J → A
  mem (j) : e j ∈ R 0
  split : ∃ j, e j = 1
  law {a : D I} {x : A} : x ∈ R a → ∀ j, (∑ k, σ.mat (c.hom x) k j * e k) = e j * x

omit [Fintype I] in
theorem Pairing.natural (P : Pairing c σ) (f : Arrow R X Y) :
    (σ.arrow (c.mat f)).comp (diag R X P.mem) = (diag R Y P.mem).comp f := by
  apply Arrow.ext
  intro i
  funext b
  obtain ⟨l,j⟩ := b
  rw [Arrow.comp_col,Arrow.comp_col,diag_act,Arrow.apply]
  change (∑ t : X.idx × J, σ.mat (c.hom (f.col t.1 l)) t.2 j *
    (if t.1 = i then P.e t.2 else 0)) = _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [ite_true]
    exact P.law (f.entry i l) j
  · intro k _ hk
    simp only [ite_eq_right hk,mul_zero,Finset.sum_const_zero]

end
end PhaseTwo.Manuscript.Koszul
