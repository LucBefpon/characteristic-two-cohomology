import PhaseTwo.ManuscriptPicardDepthAssociated

/-!
# Choosing regular lifts of local equations

Over an infinite field a finite union of proper affine subspaces
cannot exhaust an affine space. Apply this to the associated primes
of a partial sequence. It allows regular lifts of prescribed classes
modulo the product of the maximal ideal and the equations.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

variable {K R : Type} [Field K] [CommRing R] {P Q I J M : Ideal R} {n r : ℕ} {a b x : R}

theorem Grade.shorten (h : Grade I Q n) (hr : r ≤ n) : Grade I Q r := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih h.weaken

variable (K) [Infinite K] [Algebra K R]

include K

theorem avoid {s : Set (Ideal R)} (hs : s.Finite) (h : ∀ P ∈ s, ¬ I ≤ P) (x : R) :
    ∃ t ∈ I, ∀ P ∈ s, x + t ∉ P := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,I.zero_mem,by simp⟩
  | @insert P s _ hs ih =>
    obtain ⟨t,ht,he⟩ := ih (fun Q hQ => h Q (Set.mem_insert_of_mem _ hQ))
    obtain ⟨y,hy,hp⟩ := Set.not_subset.mp (h P (Set.mem_insert _ _))
    let bad (Q : Ideal R) := {c : K | x+t+c • y ∈ Q}
    have hf (Q : Ideal R) (hQ : Q ∈ insert P s) : (bad Q).Finite := by
      apply Set.Subsingleton.finite
      intro c hc d hd
      by_contra hn
      have hz := Q.sub_mem (show x+t+c • y ∈ Q from hc) (show x+t+d • y ∈ Q from hd)
      rw [add_sub_add_left_eq_sub,← sub_smul,Algebra.smul_def] at hz
      have hy' := (Q.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map
        (algebraMap K R))).mp hz
      rcases hQ with rfl|hQ
      · exact hp hy'
      apply he Q hQ
      have hcy : c • y ∈ Q := by rw [Algebra.smul_def]; exact Q.mul_mem_left _ hy'
      simpa using Q.sub_mem (show x+t+c • y ∈ Q from hc) hcy
    obtain ⟨c,hc⟩ := ((hs.insert P).biUnion hf).exists_notMem
    refine ⟨t+c • y,I.add_mem ht (by rw [Algebra.smul_def]; exact I.mul_mem_left _ hy),?_⟩
    intro Q hQ ha
    rw [← add_assoc] at ha
    exact hc (Set.mem_iUnion₂.mpr ⟨Q,hQ,ha⟩)

variable [IsNoetherianRing R]

theorem regular_lift (h : Codim I n) (hm : I ≤ M) (s : Sequence Q ⊥ r) (hr : r < n)
    (hx : x ∈ I) : ∃ y ∈ I, x-y ∈ M*I ∧ Regular Q y := by
  have ha : ∀ P ∈ associated Q, ¬ M*I ≤ P := by
    rintro P ⟨hp,a,hP⟩ hle
    have hi : I ≤ P := (hp.mul_le.mp hle).elim hm.trans id
    have he : a ∈ Q := cancel s ((h P hp hi).shorten hr) (by rw [hP]; exact fun _ hu => hu)
    exact (ann_proper.mp (hP ▸ hp.ne_top)) he
  obtain ⟨t,ht,he⟩ := avoid K (associated_finite Q) ha x
  exact ⟨x+t,I.add_mem hx (Ideal.mul_le_right ht),by simpa using (M*I).neg_mem ht,
    regular_of_avoid he⟩

theorem lifts (h : Codim I n) (hm : I ≤ M) (s : Sequence Q ⊥ r) (hq : Q ≤ I)
    {m : ℕ} (hr : r+m=n) (f : Fin m → R) (hf : ∀ i, f i ∈ I) :
    ∃ L : Ideal R, Sequence L ⊥ n ∧ Q ≤ L ∧ L ≤ I ∧ ∀ i, f i ∈ L ⊔ M*I := by
  induction m generalizing Q r with
  | zero =>
    rw [Nat.add_zero] at hr
    subst r
    exact ⟨Q,s,le_rfl,hq,fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨y,hy,he,hu⟩ := regular_lift K h hm s (by omega) (hf 0)
    have hj : adjoin Q y ≤ I := sup_le hq ((I.span_singleton_le_iff_mem).mpr hy)
    obtain ⟨L,sl,hl,hi,ht⟩ :=
      ih (s.append hu) hj (by omega) (f ∘ Fin.succ) (fun i => hf _)
    refine ⟨L,sl,le_trans le_sup_left hl,hi,fun i => ?_⟩
    cases i using Fin.cases with
    | zero =>
      have hy' : y ∈ L := hl (mem_adjoin.mpr ⟨1,by simp⟩)
      exact Submodule.mem_sup.mpr ⟨y,hy',_,he,add_sub_cancel _ _⟩
    | succ i => exact ht i

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
