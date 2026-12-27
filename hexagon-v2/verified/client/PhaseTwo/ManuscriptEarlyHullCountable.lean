import PhaseTwo.ManuscriptEarlyHullEnvelope
import PhaseTwo.ManuscriptEarlyHullSeries
import LeviCheck.Modules

/-! # From complete rows to an exhaustive good filtration in Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

open PhaseTwo.ABDegree

/-- An exhaustion by finite stable subspaces. The given sequence need
not be increasing and need not have good quotients. -/
def Exhausted (V : G.Representation M) (S : Submodule K M) : Prop :=
  ∃ B : ℕ → Submodule K M, (∀ n, Small V S (B n)) ∧ ∀ x ∈ S, ∃ n, x ∈ B n

omit [IsAlgClosed K] in
theorem exhausted_stable (hx : Exhausted V S) : Weights.Stable V.onPoints S := by
  obtain ⟨B,hb,he⟩ := hx
  intro g x hx
  obtain ⟨n,hn⟩ := he x hx
  exact (hb n).1 ((hb n).2.2 g _ hn)

theorem splice (B : ℕ → Submodule K M) (h0 : B 0 = ⊥)
    (hb : ∀ n, Small V S (B n)) (he : ∀ x ∈ S, ∃ n, x ∈ B n)
    (hc : ∀ n, Series d V (B n) (B (n+1))) : Nonempty (GoodFiltrationSub d V S) := by
  let R := fun P Q => Link d V P Q ∧ Q ≤ S
  have h (n : ℕ) : CharTwo.Chain R (B n) (B (n+1)) :=
    LeviCheck.bounded_chain (R := Link d V) (fun H => H.1) (hc n) (hb _).1
  have stay (n : ℕ) : R (B n) (B n) :=
    ⟨⟨le_rfl,(hb n).2.2,Or.inl rfl⟩,(hb n).1⟩
  obtain ⟨f,hf,hf',hr⟩ := CharTwo.Chain.join B h stay
  have hf'' (n : ℕ) : R (f n) (f n) := by
    cases n with
    | zero => rw [hf]; exact stay 0
    | succ i => exact ⟨⟨le_rfl,(hf' i).1.2.choose,Or.inl rfl⟩,(hf' i).2⟩
  refine ⟨⟨f,hf.trans h0,monotone_nat_of_le_succ (fun n => (hf' n).1.1),
    fun n => (hf'' n).2,?_,fun n => (hf'' n).1.2.choose,fun n => (hf' n).1.2.choose_spec⟩⟩
  intro x hx
  obtain ⟨n,hn⟩ := he x hx
  obtain ⟨m,hm⟩ := hr n
  exact ⟨m,hm.ge hn⟩

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem good_exhausted (J : GoodFiltrationSub d V S) : Exhausted V S := by
  have hs (n : ℕ) : Link d V (J.stage n) (J.stage (n+1)) :=
    ⟨J.mono (Nat.le_succ n),J.stable _,J.factor n⟩
  exact ⟨J.stage,fun n => ⟨J.le n,LeviCheck.finite_stage red d _ _ J.zero hs n,
    J.stable n⟩,J.exhaustive⟩

/-- Complete rows give a good filtration for every countably exhausted
module. The hypothesis on the exhaustion will be supplied by the source
filtration in the surjectivity assertion. -/
theorem full_good (h : Full d V S) (hx : Exhausted V S) :
    Nonempty (GoodFiltrationSub d V S) := by
  have hs := exhausted_stable hx
  obtain ⟨B,hb,he⟩ := hx
  let D := {P : Submodule K M // Small V S P ∧ Full d V P}
  have step (n : ℕ) (P : D) : ∃ Q : D, P.val ⊔ B n ≤ Q.val := by
    obtain ⟨Q,hq,hl,hf⟩ := approximate red hs h (small_sup P.property.1 (hb n))
    exact ⟨⟨Q,hq,hf⟩,hl⟩
  let f : ℕ → D := Nat.rec ⟨⊥,small_bot _ _,full_bot _ _⟩ (fun n P => (step n P).choose)
  have hf (n : ℕ) : (f n).val ⊔ B n ≤ (f (n+1)).val := (step n (f n)).choose_spec
  refine splice (fun n => (f n).val) rfl (fun n => (f n).property.1) ?_ ?_
  · intro x hx
    obtain ⟨n,hn⟩ := he x hx
    exact ⟨n+1,(show B n ≤ (f (n+1)).val from le_trans le_sup_right (hf n)) hn⟩
  intro n
  let _ := (f (n+1)).property.1.2.1
  exact finite_extension red (f n).property.1.2.2 (f (n+1)).property.1.2.2
    (f n).property.2 (f (n+1)).property.2 (le_trans le_sup_left (hf n))

end
end PhaseTwo.Manuscript.Hull
