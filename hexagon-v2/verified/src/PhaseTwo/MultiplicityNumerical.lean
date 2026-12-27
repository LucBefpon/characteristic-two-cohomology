import PhaseTwo.MultiplicityLayer
import PhaseTwo.MultiplicityAnnihilator

/-!
# The Hilbert polynomial by ascending induction on homogeneous ideals

One linear equation suffices at every step. If it is regular, the
count for the next ideal is the first difference. Otherwise both
quotients appearing in the recurrence have strictly larger ideals.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R} {i : ℕ} {x : Tangent m} {I J : Ideal (Tangent m)}

def count (K : Type) [Field K] [Algebra K R] (I : Ideal (Tangent m)) : Sequence :=
  fun n => ∑ j ∈ Finset.range n, layer K I j

theorem count_zero (K : Type) [Field K] [Algebra K R] (I : Ideal (Tangent m)) :
    count K I 0 = 0 := by simp [count]

theorem count_succ (K : Type) [Field K] [Algebra K R] (I : Ideal (Tangent m)) (n : ℕ) :
    count K I (n+1) = count K I n + layer K I n := Finset.sum_range_succ _ _

theorem layer_zero (h : ∀ x ∈ piece K m i, x ∈ I) : layer K I i = 0 := by
  have hr : relations K I i = ⊤ := top_unique fun y _ => h _ y.property
  rw [layer,hr,finrank_top,sub_self]

theorem count_recurrence (hfin : ∀ n, Module.Finite K (piece K m n))
    (hI : Graded I) (hx : x ∈ piece K m i) (n : ℕ) :
    count K I (n+i) = count K (plus I x) (n+i) + count K (colon I x) n := by
  induction n with
  | zero =>
    rw [Nat.zero_add,count_zero,add_zero]
    exact Finset.sum_congr rfl fun j hj =>
      (layer_low hI hx (Finset.mem_range.mp hj)).symm
  | succ n ih =>
    rw [Nat.succ_add,count_succ,count_succ,count_succ,ih,
      Nat.add_comm n i,layer_add hfin hI hx]
    omega

theorem count_numerical [IsNoetherianRing (Tangent m)]
    (hfin : ∀ n, Module.Finite K (piece K m n)) (hI : Graded I) :
    Numerical (count K I) := by
  let := IsNoetherian.wf (inferInstance : IsNoetherian (Tangent m) (Tangent m))
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases h : ∀ x ∈ piece K m 1, x ∈ I
    · refine ⟨1,1,fun n hn => ?_⟩
      obtain _|n := n
      · omega
      change count K I (n+1+1) - count K I (n+1) = 0
      rw [count_succ,layer_zero (of_degree_one I h n),add_zero,sub_self]
    push Not at h
    obtain ⟨x,hx,hne⟩ := h
    have h₁ := (Numerical.shift_iff 1).mpr
      (ih _ (lt_plus hne) (hI.plus_ideal hx))
    rcases (le_colon I x).eq_or_lt with he | hlt
    · apply Numerical.of_derivative
      have heq : (fun n => count K I (n+1) - count K I n) =
          (fun n => count K (plus I x) (n+1)) := by
        funext n
        rw [count_recurrence hfin hI hx,← he,add_sub_cancel_right]
      exact heq.symm ▸ h₁
    have h₂ := ih _ hlt (hI.colon_ideal hx)
    apply (Numerical.shift_iff 1).mp
    have heq : (fun n => count K I (n+1)) =
        (fun n => count K (plus I x) (n+1) + count K (colon I x) n) :=
      funext (count_recurrence hfin hI hx)
    rw [heq]
    exact h₁.add h₂

theorem layer_nonneg (hfin : ∀ n, Module.Finite K (piece K m n))
    (I : Ideal (Tangent m)) (n : ℕ) : 0 ≤ layer K I n := by
  have := (relations K I n).finrank_le
  unfold layer
  omega

theorem count_nonneg (hfin : ∀ n, Module.Finite K (piece K m n))
    (I : Ideal (Tangent m)) (n : ℕ) : 0 ≤ count K I n :=
  Finset.sum_nonneg fun _ _ => layer_nonneg hfin I _

theorem count_positive (hfin : ∀ n, Module.Finite K (piece K m n))
    (hI : I ≠ ⊤) (n : ℕ) : 0 < count K I (n+1) := by
  induction n with
  | zero =>
    have hr : relations K I 0 ≠ ⊤ := by
      intro he
      have h1 : (1 : Tangent m) ∈ piece K m 0 :=
        mem_piece.mpr ⟨1,Symbol.mem_zero _ _,term_one _ _⟩
      have ht : (⟨1,h1⟩ : piece K m 0) ∈ relations K I 0 := by rw [he]; exact Submodule.mem_top
      exact hI ((Ideal.eq_top_iff_one _).mpr ht)
    have := Submodule.finrank_lt hr
    rw [count_succ,count_zero,zero_add,layer]
    omega
  | succ n ih =>
    rw [count_succ]
    exact add_pos_of_pos_of_nonneg ih (layer_nonneg hfin I _)

theorem count_antitone (hfin : ∀ n, Module.Finite K (piece K m n))
    (hle : I ≤ J) (n : ℕ) : count K J n ≤ count K I n := by
  refine Finset.sum_le_sum fun j _ => ?_
  have ht : relations K I j ≤ relations K J j := fun _ hy => hle hy
  have := Submodule.finrank_mono ht
  unfold layer
  omega

end
end PhaseTwo.Multiplicity
