import PhaseTwo.ManuscriptEarlyKoszulRow

/-! # Simultaneous lifts in internal and height degree -/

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

def Represents (Dg : Filtered R B H) (X : Slots I) (a : D I)
    (u : X.idx → A) (x : X.idx → B) :=
  x ∈ Dg.window X (Dg.degree a) (Dg.h a) ∧
    ∀ i, Dg.symb (Dg.h a-Dg.h (X.deg i)) (x i) = single (a-X.deg i) (u i)

variable {u : X.idx → A}

theorem represents_exists (Dg : Filtered R B H) (hu : u ∈ rows R.reg X a) :
    ∃ x, Dg.Represents X a u x := by
  choose v hv he using fun i => Dg.lift (a := a-X.deg i) (u := u i) (rows_iff.mp hu i)
  refine ⟨fun i => (v i).val,window_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro i
    rw [← map_sub]
    exact hv i
  · intro i
    rw [← map_sub]
    exact (v i).property
  · intro i
    rw [← map_sub,Dg.symb_eq (v i).property]
    exact he i

theorem Represents.row_eq (h : Dg.Represents X a u x) : Dg.row X (Dg.h a) x a = u := by
  funext i
  rw [row,h.2,coeff_single,Finsupp.single_eq_same]

theorem Represents.other (h : Dg.Represents X a u x) (he : b ≠ a) :
    Dg.row X (Dg.h a) x b = 0 := by
  funext i
  rw [row,h.2,coeff_single,Finsupp.single_eq_of_ne (mt sub_left_inj.mp he)]
  rfl

theorem Represents.correct (h : Dg.Represents X a u x)
    (hy : y ∈ Dg.window X (Dg.degree a) (Dg.h a-1)) : Dg.Represents X a u (x-y) := by
  have hm := lower hy.2 (by omega : Dg.h a-1 ≤ Dg.h a)
  refine ⟨Submodule.sub_mem _ h.1 ⟨hy.1,hm⟩,?_⟩
  intro i
  have hz : y i ∈ Dg.W.space (Dg.h a-Dg.h (X.deg i)-1) := by
    rw [sub_right_comm]
    exact hy.2 i trivial
  rw [Pi.sub_apply,Dg.symb_sub (h.1.2 i trivial) (hm i trivial),
    (Dg.symb_lower (hm i trivial)).mpr hz,sub_zero,h.2]

def Lifts (Dg : Filtered R B H) (f : Arrow R X Y) (g : X.idx → Y.idx → B) : Prop :=
  ∀ i, Dg.Represents Y (X.deg i) (f.col i) (g i)

theorem zero_lifts (Dg : Filtered R B H) (X Y : Slots I) :
    Dg.Lifts (Arrow.zero R X Y) 0 := by
  intro i
  refine ⟨Submodule.zero_mem _,fun j => ?_⟩
  simp [symb_zero,Arrow.zero]

end Filtered

end
end PhaseTwo.Manuscript.Koszul
