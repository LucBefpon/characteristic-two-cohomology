import PhaseTwo.ManuscriptEarlyKoszulFiltered

/-! # Internal degree and filtration of a row -/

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

def homogeneous (Dg : Filtered R B H) (X : Slots I) (p : ℤ) : Submodule K (X.idx → B) :=
  Submodule.pi Set.univ (fun i => Dg.grading.part (p - Dg.degree (X.deg i)))

def order (Dg : Filtered R B H) (X : Slots I) (m : ℤ) : Submodule K (X.idx → B) :=
  Submodule.pi Set.univ (fun i => Dg.W.space (m - Dg.h (X.deg i)))

def window (Dg : Filtered R B H) (X : Slots I) (p m : ℤ) := Dg.homogeneous X p ⊓ Dg.order X m

theorem window_iff : x ∈ Dg.window X p m ↔
    (∀ i, H (p-Dg.degree (X.deg i)) (x i)) ∧
    ∀ i, x i ∈ Dg.W.space (m-Dg.h (X.deg i)) :=
  ⟨fun h => ⟨fun i => h.1 i trivial,fun i => h.2 i trivial⟩,
    fun h => ⟨fun i _ => h.1 i,fun i _ => h.2 i⟩⟩

theorem lower (hx : x ∈ Dg.order X m) (hl : m ≤ n) : x ∈ Dg.order X n :=
  fun i _ => Dg.W.mono (sub_le_sub hl (le_refl _)) (hx i trivial)

theorem under (hx : x ∈ Dg.order X m) (hm : m < 0) : x = 0 := by
  funext i
  have h := Dg.hpos (X.nn i)
  have hz : x i ∈ Dg.W.space (-1) :=
    Dg.W.mono (show m-Dg.h (X.deg i) ≤ -1 by omega) (hx i trivial)
  rwa [Dg.bottom,Submodule.mem_bot] at hz

theorem bounded (Dg : Filtered R B H) (x : X.idx → B) : ∃ m, x ∈ Dg.order X m := by
  choose m hm using fun i => Dg.W.exhaustive (x i)
  let w (i) := (m i + Dg.h (X.deg i)).toNat
  refine ⟨↑(∑ i, w i),fun i _ => Dg.W.mono ?_ (hm i)⟩
  have hh := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  apply le_sub_iff_add_le.mpr
  have h : m i + Dg.h (X.deg i) ≤ (w i : ℤ) := by unfold w;omega
  exact h.trans (Int.ofNat_le.mpr hh)

def row (Dg : Filtered R B H) (X : Slots I) (m : ℤ) (x : X.idx → B) (a : D I) :
    X.idx → A := fun i => (Dg.symb (m-Dg.h (X.deg i)) (x i)).coeff (a-X.deg i)

theorem row_mem (hx : x ∈ Dg.order X m) (a : D I) : Dg.row X m x a ∈ rows R.reg X a :=
  rows_iff.mpr fun i => Dg.symb_mem (hx i trivial) _

theorem row_grade (hx : x ∈ Dg.window X p m) (hn : Dg.row X m x a ≠ 0) :
    Dg.h a = m ∧ Dg.degree a = p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨hh,hp⟩ := Dg.symb_coord (a := a-X.deg i) (hx.2 i trivial) (hx.1 i trivial) hi
  rw [map_sub] at hh hp
  exact ⟨sub_left_inj.mp hh,sub_left_inj.mp hp⟩

theorem row_zero (Dg : Filtered R B H) (X : Slots I) (m : ℤ) (a : D I) :
    Dg.row X m 0 a = 0 := by
  funext i
  simp [row,symb_zero]

end Filtered

end
end PhaseTwo.Manuscript.Koszul
