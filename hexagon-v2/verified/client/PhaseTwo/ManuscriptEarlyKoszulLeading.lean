import PhaseTwo.ManuscriptEarlyKoszulRowLift

/-! # Taking a differential on the leading rows -/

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

theorem Lifts.graded (h : Dg.Lifts f g) (hx : x ∈ Dg.homogeneous X p) :
    action g B x ∈ Dg.homogeneous Y p := by
  intro j _
  apply (Dg.grading.part _).sum_mem
  intro i _
  change H (p-Dg.degree (Y.deg j)) (g i j * x i)
  have hd : H (Dg.degree (X.deg i)-Dg.degree (Y.deg j)) (g i j) := (h i).1.1 j trivial
  have hx' : H (p-Dg.degree (X.deg i)) (x i) := hx i trivial
  convert Dg.grading.multiply hd hx' using 1
  abel

theorem Lifts.entry (h : Dg.Lifts f g) (hx : x ∈ Dg.order X m) (i : X.idx) (j : Y.idx) :
    g i j * x i ∈ Dg.W.space (m-Dg.h (Y.deg j)) := by
  have he : g i j ∈ Dg.W.space (Dg.h (X.deg i)-Dg.h (Y.deg j)) := (h i).1.2 j trivial
  have hm : x i ∈ Dg.W.space (m-Dg.h (X.deg i)) := hx i trivial
  convert Dg.W.mul he hm using 2
  abel

theorem Lifts.acts (h : Dg.Lifts f g) (hx : x ∈ Dg.window X p m) :
    action g B x ∈ Dg.window Y p m :=
  ⟨h.graded hx.1,fun j _ => Submodule.sum_mem _ (fun i _ => h.entry hx.2 i j)⟩

theorem Lifts.entry_coeff (h : Dg.Lifts f g) (hx : x ∈ Dg.order X m)
    (i : X.idx) (j : Y.idx) (a : D I) :
    (Dg.symb (m-Dg.h (Y.deg j)) (g i j*x i)).coeff (a-Y.deg j) =
      f.col i j * Dg.row X m x a i := by
  have he : g i j ∈ Dg.W.space (Dg.h (X.deg i)-Dg.h (Y.deg j)) := (h i).1.2 j trivial
  have hm : x i ∈ Dg.W.space (m-Dg.h (X.deg i)) := hx i trivial
  rw [Dg.symb_mul he hm (by abel : _ = m-Dg.h (Y.deg j)),(h i).2 j]
  rw [show a-Y.deg j = X.deg i-Y.deg j+(a-X.deg i) by abel,coeff_single_mul_add]
  rfl

theorem Lifts.leading (h : Dg.Lifts f g) (hx : x ∈ Dg.order X m) (a : D I) :
    Dg.row Y m (action g B x) a = f.act A (Dg.row X m x a) := by
  funext j
  rw [row,action_apply]
  simp only [smul_eq_mul]
  rw [Dg.symb_sum _ _ (fun i _ => h.entry hx i j),coeff_sum,
    Finsupp.finsetSum_apply,Arrow.apply]
  exact Finset.sum_congr rfl fun i _ => h.entry_coeff hx i j a

theorem Lifts.cycle (h : Dg.Lifts f g) (hx : x ∈ Dg.order X m) (hz : action g B x = 0)
    (a : D I) : Dg.row X m x a ∈ cycles f R.reg a :=
  cycles_iff.mpr ⟨row_mem hx _,by rw [← h.leading hx,hz,row_zero]⟩

theorem Lifts.lower_image (h : Dg.Lifts f g) {u : X.idx → A} (hu : u ∈ cycles f R.reg a)
    (hx : Dg.Represents X a u x) :
    action g B x ∈ Dg.window Y (Dg.degree a) (Dg.h a-1) := by
  have hh := h.acts hx.1
  refine ⟨hh.1,(row_lower hh.2).mp ?_⟩
  intro b
  rw [h.leading hx.1.2]
  by_cases he : b = a
  · rw [he,hx.row_eq];exact (cycles_iff.mp hu).2
  · rw [hx.other he,map_zero]

end Filtered

end
end PhaseTwo.Manuscript.Koszul
