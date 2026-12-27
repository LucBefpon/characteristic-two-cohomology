import PhaseTwo.ManuscriptChowAvoid

/-!
# Bounding the dimension of an affine domain by the dimension of a nonempty hypersurface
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

variable (F) [Algebra.FiniteType F A]

theorem short_list (M : Ideal A) [M.IsMaximal] (n : ℕ) (I : Ideal A)
    (h : ∀ P : Ideal A, P.IsPrime → I ≤ P → P < M → trdeg F (A ⧸ P) ≤ n) :
    ∃ l : List A, l.length = n ∧ (∀ y ∈ l, y ∈ M) ∧
      ∀ P : Ideal A, P.IsPrime → I ≤ P → P < M → (∀ y ∈ l, y ∈ P) → False := by
  let := Algebra.FiniteType.isNoetherianRing F A
  induction n generalizing I with
  | zero =>
    refine ⟨[],rfl,by simp,fun P hp hi hm _ => ?_⟩
    have ht := (dim_lt F hm).trans_le (h P hp hi hm)
    rw [Nat.cast_zero] at ht
    exact (not_lt.mpr zero_le) ht
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := avoid_smaller M I
    have hl (Q : Ideal A) (hq : Q.IsPrime) (hi : cut I x ≤ Q) (hm : Q < M) :
        trdeg F (A ⧸ Q) ≤ n := by
      obtain ⟨P,hp,hp',hu⟩ := he Q hq hi hm
      have hd := (dim_lt F hu).trans_le (h P hp hp' (hu.trans hm))
      rw [Nat.cast_succ,Cardinal.lt_natCast_add_one_iff] at hd
      exact hd
    obtain ⟨l,hc,ha,hb⟩ := ih (cut I x) hl
    refine ⟨x::l,by rw [List.length_cons,hc],by simp [hx];exact ha,fun P hp hi hm hv => ?_⟩
    exact hb P hp (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr (hv x (by simp))))
      hm (fun y hy => hv y (List.mem_cons_of_mem _ hy))

theorem hypersurface [IsDomain A] (x : A) (h : Ideal.span {x} ≠ ⊤) :
    trdeg F A ≤ trdeg F (A ⧸ Ideal.span {x}) + 1 := by
  let I := Ideal.span {x}
  obtain ⟨M,hm,hM⟩ := Ideal.exists_le_maximal I h
  obtain ⟨n,he⟩ := Cardinal.lt_aleph0.mp (show trdeg F (A ⧸ I) < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
  obtain ⟨l,hl,hs,hp⟩ := short_list F M n I (fun P _ hi _ => (dim_le F hi).trans he.le)
  have hi : Isolated M (x::l) := by
    have hx := (Ideal.span_singleton_le_iff_mem _).mp hM
    refine ⟨by simp [hx];exact hs,fun P hP hm' hv => ?_⟩
    exact hp P hP ((Ideal.span_singleton_le_iff_mem _).mpr (hv x (by simp))) hm'
      (fun y hy => hv y (List.mem_cons_of_mem _ hy))
  have hd := local_bound F hi
  rw [List.length_cons,hl,Nat.cast_succ,← he] at hd
  exact hd

end
end PhaseTwo.ManuscriptChow
