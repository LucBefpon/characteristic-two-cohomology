import PhaseTwo.ManuscriptEarlyKoszulLayer

/-! # Strict exactness of the filtered complex in positive degree -/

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

variable [Fintype I] {r : ℕ} {U : Slots I}
  {k : Arrow R U X} {l : U.idx → X.idx → B}

def Strict (Dg : Filtered R B H) (U X : Slots I)
    (l : U.idx → X.idx → B) (P : (X.idx → B) → Prop) : Prop :=
  ∀ (p m : ℤ) (x : X.idx → B), p ≠ 0 → x ∈ Dg.window X p m → P x →
    ∃ y ∈ Dg.window U p m, action l B y = x

theorem strict (hf : Stage R r f) (hk : Leads r k f)
    (hg : Dg.Lifts f g) (hl : Dg.Lifts k l)
    (hd : ∀ i, action g B (l i) = 0) :
    Dg.Strict U X l (fun x => action g B x = 0) := by
  have hc (y : U.idx → B) : action g B (action l B y) = 0 := by
    rw [action_comp]
    funext i
    simp only [action_apply,hd,Pi.zero_apply,zero_smul,Finset.sum_const_zero]
  intro p m x hp hx hz
  have aux (n : ℕ) (hm : m < n) : ∃ y ∈ Dg.window U p m, action l B y = x := by
    induction n generalizing m x with
    | zero =>
      exact ⟨0,Submodule.zero_mem _,(map_zero _).trans (under hx.2 (by omega)).symm⟩
    | succ n ih =>
      obtain ⟨y,hy,he⟩ := lift_layer hf hk hg hl hx hp hz
      obtain ⟨v,hv,hv'⟩ := ih _ _ he (by rw [map_sub,hz,hc,sub_zero]) (by omega)
      refine ⟨v+y,Submodule.add_mem _ ⟨hv.1,lower hv.2 (by omega)⟩ hy,?_⟩
      rw [map_add,hv',sub_add_cancel]
  exact aux (m.toNat+1) (by omega)

structure Term (Dg : Filtered R B H) (r : ℕ) where
  X : Slots I
  Y : Slots I
  f : Arrow R X Y
  g : X.idx → Y.idx → B
  stage : Stage R r f
  lift : Dg.Lifts f g
  pred : (Y.idx → B) → Prop
  cycle : ∀ x, pred (action g B x)
  cover : Dg.Strict X Y g pred

def originTerm (Dg : Filtered R B H) : Dg.Term 0 where
  X := origin I
  Y := origin I
  f := Arrow.zero R (origin I) (origin I)
  g := 0
  stage := Stage.start
  lift := Dg.zero_lifts _ _
  pred y := y = 0
  cycle _ := by funext i;simp [action_apply]
  cover _ _ _ _ _ hz := ⟨0,Submodule.zero_mem _,(map_zero _).trans hz.symm⟩

end Filtered

end
end PhaseTwo.Manuscript.Koszul
