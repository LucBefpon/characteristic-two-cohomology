import LeviCheck.Refine
import ExtensionA204.OrbitAndOrdinary
import CharTwo.SymbolInducedOrder
import CharTwo.SymbolBiOrderHighest

/-!
# Removing repetitions and bounding the individual stages

The released filtration types allow repeated steps. Enumerating the
distinct stages in increasing order yields a strict filtration up to
exhaustion. A finite filtration is padded only after its last term.
-/
namespace LeviCheck
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary

noncomputable section
set_option autoImplicit false

/-- Pass to the first strictly larger stage if there is one.
In either case the step ending at m starts at exactly f n. -/
theorem next_stage {P : Type} [PartialOrder P] (f : ℕ → P) (mono : Monotone f) (n : ℕ) :
    ∃ m : ℕ, n < m ∧ f (m-1) = f n ∧
      ∀ k, f n < f k → f n < f m ∧ f m ≤ f k := by
  classical
  by_cases h : ∃ k, f n < f k
  · let m := Nat.find h
    have hm : f n < f m := Nat.find_spec h
    have hn : n < m := lt_of_not_ge (fun he => hm.not_ge (mono he))
    have hstep : f n = f (m-1) :=
      (mono (show n ≤ m-1 by omega)).eq_or_lt.resolve_right
        (Nat.find_min h (show m-1 < m by omega))
    exact ⟨m,hn,hstep.symm,fun k hk => ⟨hm,mono (Nat.find_min' h hk)⟩⟩
  exact ⟨n+1,Nat.lt_succ_self _,rfl,fun k hk => (h ⟨k,hk⟩).elim⟩

variable {K A M C : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [CommRing C] [Algebra K C]
  {L : AffineGroup K A} {F : L.Flag} {d : F.Data} {S : Submodule K M}

/-- A finite or countable filtration with finite-dimensional stages,
strict at every step before reaching the whole filtered space. -/
def StrictStages (S : Submodule K M) (f : ℕ → Submodule K M) : Prop :=
  ∀ n, Module.Finite K (f n) ∧ (f n = S ∨ f n < f (n+1))

/-- Reindex without changing the set of stages or the successive strict steps. -/
theorem reindex {R : Submodule K M → Submodule K M → Prop}
    (f : ℕ → Submodule K M) (mono : Monotone f)
    (le : ∀ n, f n ≤ S) (ex : ∀ x ∈ S, ∃ n, x ∈ f n)
    (fin : ∀ n, Module.Finite K (f n)) (step : ∀ n, R (f n) (f (n+1))) :
    ∃ j : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ StrictStages S (f ∘ j) ∧
      (∀ n, R (f (j n)) (f (j (n+1)))) ∧ ∀ m, ∃ n, f (j n) = f m := by
  choose k hk he hfirst using next_stage f mono
  let j (i : ℕ) : ℕ := Nat.rec 0 (fun _ m => k m) i
  refine ⟨j,rfl,strictMono_nat_of_lt_succ (fun i => hk (j i)),fun i => ⟨fin _,?_⟩,fun i => ?_,?_⟩
  · by_cases h : ∃ m, f (j i) < f m
    · obtain ⟨m,hm⟩ := h
      exact Or.inr (hfirst _ m hm).1
    refine Or.inl (le_antisymm (le _) fun x hx => ?_)
    obtain ⟨m,hm⟩ := ex x hx
    rcases le_total m (j i) with hl | hl
    · exact mono hl hm
    have e := (mono hl).eq_or_lt.resolve_right fun hlt => h ⟨m,hlt⟩
    exact e.ge hm
  · have h := step (k (j i)-1)
    have hp : 1 ≤ k (j i) := Nat.zero_lt_of_lt (hk (j i))
    rw [he,Nat.sub_add_cancel hp] at h
    exact h
  intro m
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    obtain ⟨i,hi⟩ := ih
    rcases (mono (Nat.le_succ m)).eq_or_lt with he | hlt
    · exact ⟨i,hi.trans he⟩
    obtain ⟨h₁,h₂⟩ := hfirst (j i) (m+1) (hi.symm ▸ hlt)
    have hl : m < k (j i) := lt_of_not_ge fun h =>
      h₁.not_ge (le_trans (mono h) hi.symm.le)
    exact ⟨i+1,le_antisymm h₂ (mono hl)⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Every stage is finite-dimensional by induction on the number of steps. -/
theorem finite_stage (red : L.Reductive) (d : F.Data) (act : L.Point K → M → M)
    (f : ℕ → Submodule K M) (h₀ : f 0 = ⊥)
    (h : ∀ n, Refine.Step d act (f n) (f (n+1))) (n : ℕ) : Module.Finite K (f n) := by
  induction n with
  | zero => rw [h₀]; infer_instance
  | succ n ih =>
    obtain ⟨hle,_,hs⟩ := h n
    rcases hs with he | ⟨a,_,p,hp,hk,_⟩
    · exact he ▸ ih
    let q := d.orderSectionData red
    have : Module.Finite K (d.nabla a) :=
      induced_finite q.big (q.parameters.contracts q.positive) q.representative
        (q.opposes.reverses q.representative) a
    have ex : Function.Exact (Submodule.inclusion hle) p := by
      apply LinearMap.exact_iff.mpr
      rw [Submodule.range_inclusion]
      exact Submodule.ext fun x => hk x
    exact Module.Finite.of_exact ex hp

theorem strict_sub (red : L.Reductive) {V : L.Representation M} (J : GoodFiltrationSub d V S) :
    ∃ I : GoodFiltrationSub d V S, StrictStages S I.stage ∧ ∀ n, ∃ m, I.stage m = J.stage n := by
  have hs (n : ℕ) : Refine.Step d (fun g => V.onPoints g) (J.stage n) (J.stage (n+1)) :=
    ⟨J.mono (Nat.le_succ n),J.stable _,J.factor n⟩
  obtain ⟨j,h₀,hj,hstrict,hstep,hr⟩ :=
    reindex J.stage J.mono J.le J.exhaustive (finite_stage red d _ _ J.zero hs) hs
  refine ⟨⟨J.stage ∘ j,by simp only [Function.comp_apply,h₀,J.zero],J.mono.comp hj.monotone,
    fun n => J.le (j n),?_,fun n => J.stable (j n),fun n => (hstep n).2.choose_spec⟩,hstrict,hr⟩
  intro x hx
  obtain ⟨n,hn⟩ := J.exhaustive x hx
  obtain ⟨m,hm⟩ := hr n
  exact ⟨m,hm.ge hn⟩

theorem strict_algebra (red : L.Reductive) {X : L.AlgebraAction C} (J : d.GoodFiltration X) :
    ∃ I : d.GoodFiltration X, StrictStages ⊤ I.stage ∧ ∀ n, ∃ m, I.stage m = J.stage n := by
  have hs (n : ℕ) : Refine.Step d (fun g => X.act g) (J.stage n) (J.stage (n+1)) :=
    ⟨J.mono (Nat.le_succ n),J.stable _,J.factor n⟩
  obtain ⟨j,h₀,hj,hstrict,hstep,hr⟩ := reindex (S := ⊤) J.stage J.mono (fun _ => le_top)
    (fun x _ => J.exhaustive x) (finite_stage red d _ _ J.zero hs) hs
  refine ⟨⟨J.stage ∘ j,by simp only [Function.comp_apply,h₀,J.zero],J.mono.comp hj.monotone,
    ?_,fun n => J.stable (j n),fun n => (hstep n).2.choose_spec⟩,hstrict,hr⟩
  intro x
  obtain ⟨n,hn⟩ := J.exhaustive x
  obtain ⟨m,hm⟩ := hr n
  exact ⟨m,hm.ge hn⟩

end
end LeviCheck
