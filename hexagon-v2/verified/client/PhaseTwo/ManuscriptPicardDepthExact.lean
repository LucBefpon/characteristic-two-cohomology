import PhaseTwo.ManuscriptPicardDepth

/-!
# Exactness across a regular section

One direction adds an equation to the complex. The other cuts the
base by a regular equation and shortens the range of exactness.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

variable {R ι : Type} [CommRing R] {J Q I : Ideal R} {a x : R} {n r : ℕ}

namespace Complex

variable (t : Complex R ι)

theorem sub_mem_trans {y z : R} (h : x - y ∈ J) (h' : y - z ∈ J) : x - z ∈ J := by
  simpa using J.add_mem h h'

theorem lift (v : ι → R) (h : t.Van (adjoin J a) n v) :
    ∃ w, t.Van J n (v - a • w) := by
  have hh (i : ι) : ∃ w, t.deg i = n → v i - a * w ∈ J := by
    by_cases hi : t.deg i = n
    · obtain ⟨w,hw⟩ := mem_adjoin.mp (h i hi)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0, fun he => (hi he).elim⟩
  choose w hw using hh
  exact ⟨w, hw⟩

theorem cone_exact (hr : Regular J a) (h : t.Exact (adjoin J a) n) :
    (t.cone a).Exact J (n+1) := by
  intro k hk v hv
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have hy (i : ι) (hi : t.deg i = k) : a * x i - t.d y i ∈ J :=
    hv (.inr i) (congrArg Nat.succ hi)
  cases k with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero]
    intro i hi
    cases i with
    | inr i => simp [cone] at hi
    | inl i =>
      have h₁ := hy i hi
      rw [t.zero i hi] at h₁
      rw [sub_zero] at h₁
      exact hr _ h₁
  | succ l =>
    have hdy : t.Van (adjoin J a) (l+1) (t.d y) := by
      intro i hi
      exact mem_adjoin.mpr ⟨x i, by simpa using J.neg_mem (hy i hi)⟩
    obtain ⟨z,hz⟩ := h l (Nat.lt_of_succ_lt_succ hk) y hdy
    obtain ⟨w,hw⟩ := t.lift _ hz
    have hsw := t.congr J l _ hw
    rw [map_sub,map_sub,t.dd,sub_zero,map_smul] at hsw
    refine ⟨Sum.elim w (-z),?_⟩
    intro i hi
    cases i with
    | inl i =>
      change x i - t.d w i ∈ J
      apply hr
      rw [mul_sub]
      exact sub_mem_trans (hy i hi) (hsw i hi)
    | inr i =>
      change y i - (a * w i - t.d (-z) i) ∈ J
      rw [map_neg,Pi.neg_apply,sub_neg_eq_add,add_comm,← sub_sub]
      exact hw i (Nat.succ.inj hi)

theorem section_exact (hr : Regular J a) (h : t.Exact J (n+1)) :
    t.Exact (adjoin J a) n := by
  intro k hk x hx
  obtain ⟨y,hy⟩ := t.lift _ hx
  have hdy := t.congr J (k+1) _ hy
  rw [map_sub,t.dd,zero_sub,map_smul] at hdy
  obtain ⟨z,hz⟩ := h (k+1) (Nat.succ_lt_succ hk) y
    (fun i hi => hr _ (by simpa using J.neg_mem (hdy i hi)))
  have hd : t.Van J (k+1) (t.d (x - a • z)) := by
    rw [map_sub,map_smul]
    intro i hi
    have hy' : t.d x i - a * y i ∈ J := hy i hi
    have hz' : y i - t.d z i ∈ J := hz i hi
    have hz'' := J.mul_mem_left a hz'
    rw [mul_sub] at hz''
    exact sub_mem_trans hy' hz''
  obtain ⟨w,hw⟩ := h k (by omega) _ hd
  refine ⟨w,?_⟩
  intro i hi
  exact mem_adjoin.mpr ⟨z i,by rw [Pi.sub_apply, sub_right_comm]; exact hw i hi⟩

theorem quotient (s : Sequence Q J r) (h : t.Exact J (n+r)) :
    t.Exact Q n := by
  induction s with
  | done => exact h
  | step reg _ ih => exact ih (t.section_exact reg h)

def start (R : Type) [CommRing R] : Complex R Unit where
  deg _ := 0
  d := 0
  dd _ := rfl
  zero _ _ _ := rfl
  congr _ _ _ _ _ hi := (Nat.zero_ne_add_one _ hi).elim

end Complex

theorem Grade.complex (h : Grade I J n) :
    ∃ (ι : Type) (t : Complex R ι), t.Exact J n ∧ t.Catches I := by
  induction h with
  | done =>
    refine ⟨Unit,.start R,?_,⟨(),rfl⟩,?_⟩
    · intro k hk; omega
    · intro Q x hx i hi
      exact Q.zero_mem
  | @step J a n mem reg _ ih =>
    obtain ⟨ι,t,he,hc⟩ := ih
    exact ⟨_, t.cone a,t.cone_exact reg he,t.cone_catches hc mem⟩

theorem cancel (s : Sequence Q J r) (h : Grade I J (r+1))
    (hx : ∀ a ∈ I, a * x ∈ Q) : x ∈ Q := by
  obtain ⟨ι,t,he,⟨i,hi⟩,hc⟩ := h.complex
  have ht : t.Exact Q 1 := t.quotient s (by rw [Nat.add_comm]; exact he)
  obtain ⟨w,hw⟩ := ht 0 zero_lt_one _ (hc Q x hx)
  have h₁ : x - t.d w i ∈ Q := hw i hi
  rwa [t.zero i hi,sub_zero] at h₁

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
