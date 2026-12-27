import PhaseTwo.ManuscriptEarlyKoszulWindow

/-! # Finite support and strictness for leading rows -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {R : RingParts K A I} {H : ℤ → B → Prop}

namespace Filtered
variable {Dg : Filtered R B H} {m n p : ℤ} {a b : D I} {X Y Z : Slots I}
  {x y : X.idx → B} {f : Arrow R X Y} {g : X.idx → Y.idx → B}

theorem row_sub (hx : x ∈ Dg.order X m) (hy : y ∈ Dg.order X m) (a : D I) :
    Dg.row X m (x-y) a = Dg.row X m x a - Dg.row X m y a := by
  funext i
  rw [row,Pi.sub_apply,Dg.symb_sub (hx i trivial) (hy i trivial),coeff_sub]
  rfl

theorem row_sum {J : Type} (s : Finset J) (u : J → X.idx → B)
    (hu : ∀ j ∈ s, u j ∈ Dg.order X m) (a : D I) :
    Dg.row X m (∑ j ∈ s, u j) a = ∑ j ∈ s, Dg.row X m (u j) a := by
  funext i
  rw [row,Finset.sum_apply,Dg.symb_sum _ _ (fun j hj => hu j hj i trivial),coeff_sum,
    Finsupp.finsetSum_apply,Finset.sum_apply]
  rfl

theorem row_lower (hx : x ∈ Dg.order X m) :
    (∀ a, Dg.row X m x a = 0) ↔ x ∈ Dg.order X (m-1) := by
  constructor
  · intro h i _
    have he : Dg.symb (m-Dg.h (X.deg i)) (x i) = 0 := by
      ext b
      have hh := congrFun (h (b+X.deg i)) i
      rw [row,add_sub_cancel_right] at hh
      exact hh
    change x i ∈ Dg.W.space (m-1-Dg.h (X.deg i))
    rw [sub_right_comm]
    exact (Dg.symb_lower (hx i trivial)).mp he
  · intro h a
    funext i
    have hh : x i ∈ Dg.W.space (m-Dg.h (X.deg i)-1) := by
      rw [sub_right_comm]
      exact h i trivial
    rw [row,(Dg.symb_lower (hx i trivial)).mpr hh,coeff_zero,Finsupp.zero_apply]
    rfl

def points (Dg : Filtered R B H) (X : Slots I) (m : ℤ) (x : X.idx → B) : Finset (D I) :=
  Finset.univ.biUnion fun i =>
    (Dg.symb (m-Dg.h (X.deg i)) (x i)).coeff.support.image (· + X.deg i)

theorem row_points (hn : Dg.row X m x a ≠ 0) : a ∈ Dg.points X m x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨a-X.deg i,Finsupp.mem_support_iff.mpr hi,sub_add_cancel _ _⟩⟩

end Filtered

end
end PhaseTwo.Manuscript.Koszul
