import PhaseTwo.ManuscriptPicardNormal

/-!
# Regular sequences for the geometric character fibre

To use the smooth locus in §10.3 one needs a depth argument both for
the fibre and for a principal section of it. This file sets up the
elementary Koszul complex used in the argument. Cochains are functions
on a graded set. Adding one equation forms the usual two-column complex.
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

def adjoin (J : Ideal R) (a : R) : Ideal R := J ⊔ Ideal.span {a}

theorem mem_adjoin : x ∈ adjoin J a ↔ ∃ t, x - a * t ∈ J := by
  rw [adjoin, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨t, by simpa⟩
  · rintro ⟨t, ht⟩
    exact ⟨_,ht,_,Ideal.mem_span_singleton.mpr ⟨t,rfl⟩,sub_add_cancel _ _⟩

def Regular (J : Ideal R) (a : R) : Prop := ∀ y, a * y ∈ J → y ∈ J

/-- A regular sequence generating the quotient ideal. -/
inductive Sequence (Q : Ideal R) : Ideal R → ℕ → Prop
  | done : Sequence Q Q 0
  | step {J : Ideal R} {a : R} {n : ℕ} (reg : Regular J a)
      (tail : Sequence Q (adjoin J a) n) : Sequence Q J (n+1)

/-- A regular sequence contained in an ideal. -/
inductive Grade (I : Ideal R) : Ideal R → ℕ → Prop
  | done {J : Ideal R} : Grade I J 0
  | step {J : Ideal R} {a : R} {n : ℕ} (mem : a ∈ I) (reg : Regular J a)
      (tail : Grade I (adjoin J a) n) : Grade I J (n+1)

theorem Sequence.append (s : Sequence Q J n) (ha : Regular Q a) :
    Sequence (adjoin Q a) J (n+1) := by
  induction s with
  | done => exact .step ha .done
  | step reg _ ih => exact .step reg ih

theorem Grade.weaken (h : Grade I J (n+1)) : Grade I J n := by
  induction n generalizing J with
  | zero => exact .done
  | succ n ih =>
    cases h with
    | step mem reg tail => exact .step mem reg (ih tail)

structure Complex (R ι : Type) [CommRing R] where
  deg : ι → ℕ
  d : (ι → R) →ₗ[R] (ι → R)
  dd : ∀ v, d (d v) = 0
  zero : ∀ i, deg i = 0 → ∀ v, d v i = 0
  congr : ∀ (J : Ideal R) (n : ℕ) (v : ι → R), (∀ i, deg i = n → v i ∈ J) →
    ∀ i, deg i = n+1 → d v i ∈ J

namespace Complex

variable (t : Complex R ι)

def Van (J : Ideal R) (n : ℕ) (v : ι → R) : Prop := ∀ i, t.deg i = n → v i ∈ J

def Exact (J : Ideal R) (n : ℕ) : Prop :=
  ∀ k < n, ∀ v, t.Van J (k+1) (t.d v) → ∃ w, t.Van J k (v - t.d w)

def Catches (I : Ideal R) : Prop :=
  (∃ i, t.deg i = 0) ∧ ∀ (Q : Ideal R) (x : R), (∀ a ∈ I, a * x ∈ Q) →
    t.Van Q 1 (t.d (fun _ => x))

def delta (a : R) : (ι ⊕ ι → R) →ₗ[R] (ι ⊕ ι → R) where
  toFun v := Sum.elim (t.d (v ∘ Sum.inl)) (a • (v ∘ Sum.inl) - t.d (v ∘ Sum.inr))
  map_add' v w := by
    have h (j : ι → ι ⊕ ι) : (v+w) ∘ j = v ∘ j + w ∘ j := rfl
    funext i
    cases i <;> simp [h,sub_add_sub_comm]
  map_smul' b v := by
    have h (j : ι → ι ⊕ ι) : (b • v) ∘ j = b • (v ∘ j) := rfl
    funext i
    cases i <;> simp [h]
    ring

theorem left (a : R) (v : ι ⊕ ι → R) :
    t.delta a v ∘ Sum.inl = t.d (v ∘ Sum.inl) := rfl

theorem right (a : R) (v : ι ⊕ ι → R) :
    t.delta a v ∘ Sum.inr = a • (v ∘ Sum.inl) - t.d (v ∘ Sum.inr) := rfl

def cone (a : R) : Complex R (ι ⊕ ι) where
  deg := Sum.elim t.deg (fun i => t.deg i + 1)
  d := t.delta a
  dd v := by
    funext i
    cases i with
    | inl i =>
      change (t.delta a (t.delta a v) ∘ Sum.inl) i = 0
      rw [left,left,t.dd]; rfl
    | inr i =>
      change (t.delta a (t.delta a v) ∘ Sum.inr) i = 0
      rw [right,left,right,map_sub,map_smul,t.dd,sub_zero,sub_self]; rfl
  zero i hi v := by
    cases i with
    | inl i => exact t.zero i hi _
    | inr i => simp at hi
  congr J n v hv i hi := by
    cases i with
    | inl i => exact t.congr J n (v ∘ Sum.inl) (fun k => hv (.inl k)) i hi
    | inr i =>
      have he : t.deg i = n := Nat.succ.inj hi
      apply J.sub_mem (J.mul_mem_left a (hv (.inl i) he))
      cases n with
      | zero =>
        rw [t.zero i he]
        exact J.zero_mem
      | succ n =>
        exact t.congr J n (v ∘ Sum.inr) (fun k hk => hv (.inr k) (congrArg Nat.succ hk)) i he

theorem cone_catches (h : t.Catches I) (ha : a ∈ I) : (t.cone a).Catches I := by
  obtain ⟨⟨i,hi⟩,hc⟩ := h
  refine ⟨⟨.inl i,hi⟩,?_⟩
  intro Q x hx k hk
  cases k with
  | inl k => exact hc Q x hx k hk
  | inr k =>
    change a * x - t.d (fun _ => x) k ∈ Q
    rw [t.zero k (Nat.succ.inj hk),sub_zero]
    exact hx a ha

end Complex

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
