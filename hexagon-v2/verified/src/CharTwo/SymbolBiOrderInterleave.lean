import CharTwo.SymbolBiOrderSeries

/-!
# A good filtration for a countable sum

At tick n advance the summand indexed by the first coordinate of the
inverse pairing function. Each summand is visited arbitrarily often.
Elements have finite support, so the resulting filtration is exhaustive.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
variable {K A M ι : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
  {d : F.Data} (V : G.Representation M) {N : ι → Type}
  [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] (Y : ∀ i, G.Representation (N i))

structure Columns where
  read : ∀ i, M →ₗ[K] N i
  entry : ∀ i, N i → M
  same : ∀ i x, read i (entry i x) = x
  other : ∀ i j, i ≠ j → ∀ x, read i (entry j x) = 0
  detects : ∀ x, (∀ i, read i x = 0) → x = 0
  finite : ∀ x, ∃ S : Finset ι, ∀ i ∉ S, read i x = 0
  acts : ∀ g x i, read i (V.onPoints g x) = (Y i).onPoints g (read i x)

namespace Columns
variable {V Y} {P : ι → d.Λ → Prop}
  (C : Columns V Y) (J : ∀ i, d.SectionSeries (Y i) (P i))

def atStages (r : ι → ℕ) : Submodule K M := ⨅ i, ((J i).stage (r i)).comap (C.read i)

theorem mem_atStages (r : ι → ℕ) (x : M) :
    x ∈ C.atStages J r ↔ ∀ i, C.read i x ∈ (J i).stage (r i) :=
  Submodule.mem_iInf _

theorem atStages_mono : Monotone (C.atStages J) :=
  fun _ _ h => iInf_mono fun i => Submodule.comap_mono ((J i).mono (h i))

theorem atStages_stable (r : ι → ℕ) : Symbol.Weights.Stable V.onPoints (C.atStages J r) := by
  intro g x hx
  rw [C.mem_atStages] at hx ⊢
  intro i
  rw [C.acts]
  exact (J i).stable _ g _ (hx i)

theorem step (i : ι) (r t : ι → ℕ) (hi : t i = r i + 1) (ho : ∀ j, j ≠ i → t j = r j) :
    d.SectionStep V (fun a => ∃ i, P i a) (C.atStages J r) (C.atStages J t) := by
  have ht (x : C.atStages J t) : C.read i x.val ∈ (J i).stage (r i+1) :=
    hi ▸ (C.mem_atStages J t _).mp x.property i
  have he (x : C.atStages J t) : C.read i x.val ∈ (J i).stage (r i) ↔ x.val ∈ C.atStages J r := by
    rw [C.mem_atStages]
    refine ⟨fun h j => ?_,fun h => h i⟩
    by_cases hj : j = i
    · subst j
      exact h
    rw [← ho j hj]
    exact (C.mem_atStages J t _).mp x.property j
  have le : C.atStages J r ≤ C.atStages J t := by
    apply C.atStages_mono J
    intro j
    by_cases hj : j = i
    · subst j
      rw [hi]
      exact Nat.le_succ _
    exact (ho j hj).ge
  rcases (J i).factor (r i) with ⟨h,_⟩ | ⟨a,ha,_,_,f,hf,hk,heq⟩
  · refine Or.inl ⟨le_antisymm le (fun x hx => (he ⟨x,hx⟩).mp ?_),C.atStages_stable J t⟩
    rw [h]
    exact ht ⟨x,hx⟩
  let π := ((C.read i).domRestrict (C.atStages J t)).codRestrict _ ht
  refine Or.inr ⟨a,⟨i,ha⟩,le,C.atStages_stable J t,f.comp π,?_,fun x =>
    (hk (π x)).trans (he x),fun g x => ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hf y
    have hx : C.entry i x.val ∈ C.atStages J t := by
      rw [C.mem_atStages]
      intro j
      by_cases hj : j = i
      · subst j
        rw [hi,C.same]
        exact x.property
      rw [C.other j i hj]
      exact Submodule.zero_mem _
    exact ⟨⟨_,hx⟩,congrArg f (Subtype.ext (C.same i x.val))⟩
  · exact (congrArg f (Subtype.ext (C.acts g x.val i))).trans (heq g (π x))

section
variable [DecidableEq ι] (u : ℕ → ι)

def tick (n : ℕ) := u (Nat.unpair n).1

def count : ℕ → ι → ℕ
  | 0 => fun _ => 0
  | n+1 => fun i => if i = tick u n then count n i + 1 else count n i

theorem count_mono : Monotone (count u) := by
  apply monotone_nat_of_le_succ
  intro n i
  simp only [count]
  split
  · exact Nat.le_succ _
  · exact le_rfl

theorem count_unbounded (hu : Function.Surjective u) (i : ι) (k : ℕ) :
    ∃ n, k ≤ count u n i := by
  obtain ⟨j,rfl⟩ := hu i
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨Nat.pair j n + 1,?_⟩
    simp only [count,tick,Nat.unpair_pair,ite_true]
    exact Nat.succ_le_succ (hn.trans (count_mono u (Nat.right_le_pair j n) _))

end

include C J in
theorem interleave [Nonempty ι] [Countable ι] :
    Nonempty (d.SectionSeries V (fun a => ∃ i, P i a)) := by
  classical
  obtain ⟨u,hu⟩ := exists_surjective_nat ι
  refine ⟨⟨fun n => C.atStages J (count u n),?_,(C.atStages_mono J).comp (count_mono u),
    ?_,fun _ => C.atStages_stable J _,fun n => C.step J (tick u n) _ _ ?_ ?_⟩⟩
  · apply le_bot_iff.mp
    intro x hx
    apply (Submodule.mem_bot K).mpr
    apply C.detects
    intro i
    have hi := (C.mem_atStages J _ _).mp hx i
    rw [count,(J i).zero] at hi
    exact (Submodule.mem_bot K).mp hi
  · intro x
    obtain ⟨S,hS⟩ := C.finite x
    choose k hk using fun i => (J i).exhaustive (C.read i x)
    choose n hn using fun i => count_unbounded u hu i (k i)
    refine ⟨S.sup n,(C.mem_atStages J _ _).mpr fun i => ?_⟩
    by_cases hi : i ∈ S
    · exact (J i).mono ((hn i).trans (count_mono u (Finset.le_sup hi) i)) (hk i)
    · rw [hS i hi]
      exact Submodule.zero_mem _
  · simp only [count,ite_true]
  · intro j hj
    simp only [count,ite_eq_right hj]

end Columns
end CharTwo.AffineGroup.Flag.Data
