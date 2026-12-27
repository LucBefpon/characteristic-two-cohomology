import PhaseTwo.ManuscriptEarlyKoszulLabel

/-! # Finite labeled sums of rows -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]

open CharTwo AddMonoidAlgebra
variable {X : Slots I} {z w : Label I}

abbrev Ambient (A : Type) [CommRing A] (X : Slots I) := X.idx → AddMonoidAlgebra A (Label I)

def tag (z : Label I) (x : X.idx → A) : Ambient A X := fun i => single z (x i)

def value (z : Label I) (x : Ambient A X) : X.idx → A := fun i => (x i).coeff z

theorem tag_zero (z : Label I) : tag (X := X) z (0 : X.idx → A) = 0 := by
  funext i
  simp [tag]

theorem tag_add (z : Label I) (x y : X.idx → A) : tag z (x+y) = tag z x + tag z y := by
  funext i
  exact single_add z _ _

theorem tag_smul (z : Label I) (x : X.idx → A) (c : K) :
    tag z (c • x) = c • tag z x := by
  funext i
  change single z (c • x i) = c • (single z (x i) : AddMonoidAlgebra A (Label I))
  rw [smul_single]

theorem tag_mul (E : IndexedAlgebra K A (Label I)) (u : E.space w) (x : X.idx → A) :
    E.incl w u • tag z x = tag (w+z) (u.val • x) := by
  funext i
  exact single_mul_single w z u.val (x i)

theorem value_tag (z : Label I) (x : X.idx → A) : value z (tag z x) = x := by
  funext i
  rw [value,tag,coeff_single,Finsupp.single_eq_same]

theorem value_other (h : z ≠ w) (x : X.idx → A) : value z (tag w x) = 0 := by
  funext i
  rw [value,tag,coeff_single,Finsupp.single_eq_of_ne h]
  rfl

theorem value_zero (z : Label I) : value (X := X) z (0 : Ambient A X) = 0 := by
  funext i
  simp [value]

theorem value_add (z : Label I) (x y : Ambient A X) : value z (x+y) = value z x + value z y := by
  funext i
  rw [value,Pi.add_apply,coeff_add]
  rfl

def coordinate (X : Slots I) (i : X.idx) (u : A) : Ambient A X :=
  tag (X.deg i,0) (Pi.single i u)

theorem tag_sum (z : Label I) (x : X.idx → A) :
    tag z x = ∑ i, tag z (Pi.single i (x i) : X.idx → A) := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [tag,Pi.single_eq_same]
  · intro j _ hj
    simp [tag,Pi.single_eq_of_ne (Ne.symm hj)]

end
end PhaseTwo.Manuscript.Koszul
