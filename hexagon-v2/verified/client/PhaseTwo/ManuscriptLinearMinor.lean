import PhaseTwo.ManuscriptLinearBlock

/-! # Section 12, principal Pfaffians of the block are arbitrary minors -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

theorem renumber (Z : Matrix α β R) (a : γ → α) (b : δ → β)
    (ha : Function.Injective a) (hb : Function.Injective b) (I : Finset γ) (J : Finset δ) :
    minor Z (I.image a) (J.image b) = minor (Z.submatrix a b) I J := by
  induction I using Finset.induction_on generalizing J with
  | empty => simp [minor_empty]
  | @insert i I hi ih =>
    have hm : a i ∉ I.image a := by simpa only [mem_image,ha.eq_iff,exists_eq_right] using hi
    rw [image_insert,minor_insert _ _ _ hm,minor_insert _ _ _ hi,sum_image hb.injOn]
    apply sum_congr rfl
    intro j _
    rw [← image_erase hb,ih]
    rfl

variable (X : Sq n R)

theorem rect_minor (I J : Sets n) :
    minor (rect X) (I.image e) (J.image f) = minor X I J := by
  rw [renumber _ _ _ einj finj]
  have hm : (rect X).submatrix e f = X := Matrix.ext (re X)
  rw [hm]

variable [CharP R 2]

theorem lower_empty (J : Sets n) :
    (Pf.vector (polar X)).atSet (J.image f) = if J = ∅ then 1 else 0 := by
  induction J using Finset.induction_on with
  | empty => simp [Pf.vector_empty]
  | @insert j J hj _ =>
    have hm : f j ∉ J.image f := by simpa only [mem_image,finj.eq_iff,exists_eq_right] using hj
    rw [image_insert,(Pf.vector_solves (alternating X)).expand _ hm,sum_image finj.injOn]
    simp

theorem mixed (I J : Sets n) :
    (Pf.vector (polar X)).atSet (I.image e ∪ J.image f) = minor X I J := by
  induction I using Finset.induction_on generalizing J with
  | empty => rw [image_empty,empty_union,lower_empty,minor_empty]
  | @insert i I hi ih =>
    have hm : e i ∉ I.image e := by simpa only [mem_image,einj.eq_iff,exists_eq_right] using hi
    have hn : e i ∉ J.image f := by simp
    rw [image_insert,insert_union,(Pf.vector_solves (alternating X)).expand _ (notMem_union.mpr ⟨hm,hn⟩),
      sum_union (disj _ _),sum_image einj.injOn,sum_image finj.injOn,minor_insert _ _ _ hi]
    simp only [pee,zero_mul,sum_const_zero,zero_add,pe]
    apply sum_congr rfl
    intro j _
    have ht : f j ∉ I.image e := by simp
    rw [erase_union_distrib,erase_eq_of_notMem ht,← image_erase finj,ih]

theorem extended_minor (I J : Sets n) :
    (Pf.extended (polar X) 0).atSet (I.image e ∪ J.image f) =
      minor (rect X) (I.image e) (J.image f) := by
  rw [Pf.extended,show Grass.line (0 : Letter n → R) = 0 from Pf.line_zero,
    zero_mul,add_zero,mixed,rect_minor]

end
end PhaseTwo.ManuscriptLate.LinearCone
