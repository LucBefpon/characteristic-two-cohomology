import PhaseTwo.ManuscriptChowPowers
import PhaseTwo.ManuscriptChowClosed
import PhaseTwo.ManuscriptChowDivisors

/-!
# Finding successive parameters through a given closed point
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

variable [IsNoetherianRing A]

theorem through (M I : Ideal A) : ∃ s : Finset (Ideal A),
    (∀ P ∈ s, P.IsPrime ∧ I ≤ P ∧ P < M) ∧
    ∀ Q : Ideal A, Q.IsPrime → I ≤ Q → Q < M → ∃ P ∈ s, P ≤ Q := by
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases h : I < M
    · by_cases hp : I.IsPrime
      · exact ⟨{I},fun P hP => by rw [Finset.mem_singleton] at hP;subst P;exact ⟨hp,le_rfl,h⟩,
          fun Q _ he _ => ⟨I,Finset.mem_singleton_self _,he⟩⟩
      rw [Ideal.isPrime_iff,and_iff_right h.ne_top] at hp
      push Not at hp
      obtain ⟨x,y,hxy,hx,hy⟩ := hp
      have hl : I < cut I x := lt_of_le_not_ge le_sup_left (fun e => hx (e (cut_mem I x)))
      have hr : I < cut I y := lt_of_le_not_ge le_sup_left (fun e => hy (e (cut_mem I y)))
      obtain ⟨s,hs,hh⟩ := ih _ hl
      obtain ⟨t,ht,hk⟩ := ih _ hr
      refine ⟨s∪t,fun P hP => ?_,fun Q hQ hi hM => ?_⟩
      · rcases Finset.mem_union.mp hP with hP|hP
        · obtain ⟨p,q,r⟩ := hs P hP
          exact ⟨p,hl.le.trans q,r⟩
        obtain ⟨p,q,r⟩ := ht P hP
        exact ⟨p,hr.le.trans q,r⟩
      rcases hQ.mem_or_mem (hi hxy) with he|he
      · obtain ⟨P,hP,hQ⟩ := hh Q hQ (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr he)) hM
        exact ⟨P,Finset.mem_union_left _ hP,hQ⟩
      obtain ⟨P,hP,hQ⟩ := hk Q hQ (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr he)) hM
      exact ⟨P,Finset.mem_union_right _ hP,hQ⟩
    exact ⟨∅,by simp,fun _ _ hi hM => (h (hi.trans_lt hM)).elim⟩

theorem avoid_smaller (M I : Ideal A) : ∃ x ∈ M, ∀ Q : Ideal A,
    Q.IsPrime → cut I x ≤ Q → Q < M → ∃ P : Ideal A, P.IsPrime ∧ I ≤ P ∧ P < Q := by
  obtain ⟨s,hs,hh⟩ := through M I
  have he : ¬(M : Set A) ⊆ ⋃ P ∈ s, (P : Set A) := by
    refine (Ideal.subset_union_prime ⊥ ⊥ ?_).not.mpr ?_
    · exact fun P hp _ _ => (hs P hp).1
    rintro ⟨P,hP,h⟩
    exact (hs P hP).2.2.not_ge h
  simp_rw [Set.not_subset,Set.mem_iUnion,not_exists] at he
  obtain ⟨x,hx,hn⟩ := he
  refine ⟨x,hx,fun Q hQ hi hM => ?_⟩
  obtain ⟨P,hP,h⟩ := hh Q hQ (le_trans le_sup_left hi) hM
  exact ⟨P,(hs P hP).1,(hs P hP).2.1,lt_of_le_not_ge h
    (fun h' => hn P hP (h' (hi (cut_mem I x))))⟩

end
end PhaseTwo.ManuscriptChow
