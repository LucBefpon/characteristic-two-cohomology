import SpinCliffordComponent

/-! # Representatives of the prescribed signs in the special group

Exchange the first r hyperbolic pairs using products of Clifford mirrors.
For even dimension group the mirrors in pairs. Odd dimension also allows
one unpaired mirror. This includes dimension three.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open SO (Space End form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {n r : ℕ} {alt : Bool} {K : Type} [Field K] [CharP K 2]

def turn (r : ℕ) (i : Fin n) (b : Bool) : Bool := if i.val < r then !b else b

theorem turn_twice (r : ℕ) (i : Fin n) (b : Bool) :
    turn r i (turn r i b) = b := by
  simp only [turn]
  split <;> simp

def Swaps (r : ℕ) (g : End n alt K) : Prop :=
  ∀ i b, g.mulVec (slot K alt i b) = slot K alt i (turn r i b)

private def hyper (K : Type) [Field K] (alt : Bool) (i : Fin n) :=
  slot K alt i false + slot K alt i true

private theorem unit_hyper (i : Fin n) : form (hyper K alt i) = 1 := by
  rw [hyper,q_add,q_slot,q_slot,zero_add,zero_add]
  exact B_same i false

private theorem exchange (i j : Fin n) (b : Bool) :
    (mirror (hyper K alt i) 1).mulVec (slot K alt j b) =
      slot K alt j (if j = i then !b else b) := by
  rw [move,one_mul,B_comm,hyper,B_add]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    have he : B (slot K alt i false) (slot K alt i true) = 1 := B_same i false
    cases b
    · rw [B_self,B_comm,he,zero_add,one_smul,← add_assoc,twice K,zero_add]
      rfl
    rw [he,B_self,add_zero,one_smul,add_left_comm,twice K,add_zero]
    rfl
  rw [ite_eq_right h,B_diff (Ne.symm h),B_diff (Ne.symm h),add_zero,zero_smul,add_zero]

private theorem extend_swaps {g : End n alt K} (h : Swaps r g) (hr : r < n) :
    Swaps (r+1) (mirror (hyper K alt ⟨r,hr⟩) 1 * g) := by
  intro i b
  rw [← Matrix.mulVec_mulVec,h,exchange]
  congr 1
  simp only [Fin.ext_iff,turn]
  split_ifs <;> first | rfl | omega

private theorem even_swaps (s : ℕ) (hs : s+s ≤ n) :
    ∃ g : End n alt K, SO.Special g ∧ Swaps (s+s) g := by
  induction s with
  | zero =>
    refine ⟨1,special_one,fun i b => ?_⟩
    simp [turn]
  | succ s ih =>
    obtain ⟨g,hg,h⟩ := ih (by omega)
    have h₁ : s+s < n := by omega
    have h₂ : s+s+1 < n := by omega
    rw [show s.succ+s.succ = s+s+1+1 by omega]
    refine ⟨_,?_,extend_swaps (extend_swaps h h₁) h₂⟩
    rw [← mul_assoc]
    exact special_mul (two_mirrors (unit_hyper _) (unit_hyper _)) hg

theorem special_swaps (hr : r ≤ n) (he : alt = true → Even r) :
    ∃ x : (special K n alt).Point K, Swaps r (toMatrix x) := by
  suffices h : ∃ g : End n alt K, SO.Special g ∧ Swaps r g by
    obtain ⟨g,hg,h⟩ := h
    obtain ⟨x,hx⟩ := (field_range g).mpr hg
    exact ⟨x,hx.symm ▸ h⟩
  by_cases h : Even r
  · obtain ⟨s,rfl⟩ := h
    exact even_swaps s hr
  have ha : alt = false := Bool.eq_false_iff.mpr (fun e => h (he e))
  subst alt
  obtain ⟨s,hs⟩ := (Nat.even_or_odd r).resolve_left h
  rw [two_mul] at hs
  subst r
  obtain ⟨g,hg,hg'⟩ := even_swaps (K := K) (n := n) (alt := false) s (by omega)
  exact ⟨_,special_mul (odd_mirror (unit_hyper ⟨s+s,hr⟩)) hg,extend_swaps hg' hr⟩

/-- Equality on all hyperbolic slots suffices. The radical column is
fixed by the defining equations of the ambient orthogonal group. -/
theorem slot_ext {R : Type} [CommRing R] [Algebra K R]
    {x y : (special K n alt).Point R}
    (h : ∀ i b, (toMatrix x).mulVec (slot R alt i b) =
      (toMatrix y).mulVec (slot R alt i b)) : x = y := by
  apply toMatrix_injective
  ext i j
  rcases j with j|t
  · have e : (toMatrix x).mulVec (Pi.single (.inl j) 1) =
        (toMatrix y).mulVec (Pi.single (.inl j) 1) := by
      rcases Minors.letter j with hj|hj
      · rw [hj]
        exact h _ false
      rw [hj]
      exact h _ true
    rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at e
    exact congrFun e i
  have fixed (z : (special K n alt).Point R) : SO.Orthogonal (toMatrix z) :=
    matrix_orthogonal ((inclusion K n alt).point z)
  exact ((fixed x).1.fixed i t).trans ((fixed y).1.fixed i t).symm

theorem swaps_inv {x : (special K n alt).Point K} (h : Swaps r (toMatrix x)) :
    x⁻¹ = x := by
  apply inv_eq_of_mul_eq_one_right
  apply slot_ext
  intro i b
  rw [map_mul,← Matrix.mulVec_mulVec,h,h,turn_twice,map_one,Matrix.one_mulVec]

#print axioms special_swaps
#print axioms slot_ext
#print axioms swaps_inv
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
