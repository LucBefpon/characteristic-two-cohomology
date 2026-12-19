import CharTwo.SymbolBiOrderBlock

/-! # Rational good filtrations of modules and their base changes -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
  (d : F.Data) (V : G.Representation M) (P : d.Λ → Prop)

/-- A good filtration of a rational module with prescribed possible labels.
Repeats allow both finite filtrations and gaps between nonempty rows. -/
structure SectionSeries where
  stage : ℕ → Submodule K M
  zero : stage 0 = ⊥
  mono : Monotone stage
  exhaustive : ∀ x, ∃ n, x ∈ stage n
  stable : ∀ n, Symbol.Weights.Stable V.onPoints (stage n)
  factor : ∀ n, d.SectionStep V P (stage n) (stage (n+1))

variable {d V P} {L T : Submodule K M}

theorem SectionStep.finite (h : d.SectionStep V P L T) (fin : d.FiniteSections)
    [Module.Finite K L] : Module.Finite K T := by
  rcases h with ⟨rfl,_⟩ | ⟨i,_,_,_,f,_,hk,_⟩
  · infer_instance
  let := fin i
  let j : f.ker →ₗ[K] L :=
    (T.subtype.comp f.ker.subtype).codRestrict L fun x => (hk x.val).mp x.property
  have hj : Function.Injective j := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun x : L => x.val) hxy))
  exact (Symbol.rank_from_kernel f j hj).1

namespace SectionSeries

theorem of_blocks (U : ℕ → Submodule K M) (hz : U 0 = ⊥) (hex : ∀ x, ∃ n, x ∈ U n)
    (b : ∀ n, ∃ S, (∀ i ∈ S, P i) ∧ Nonempty (d.SectionBlock V (U n) (U (n+1)) S)) :
    ∃ J : d.SectionSeries V P, ∀ n, ∃ k, J.stage k = U n := by
  have hs : ∀ n, Symbol.Weights.Stable V.onPoints (U n) := by
    intro n
    cases n with
    | zero =>
      rw [hz]
      exact fun g x h => by rw [(Submodule.mem_bot K).mp h,map_zero]; exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨_,_,⟨p⟩⟩ := b n
      exact p.stable
  have hc (n : ℕ) : Chain (d.SectionStep V P) (U n) (U (n+1)) := by
    obtain ⟨S,hi,⟨p⟩⟩ := b n
    exact p.chain hi
  obtain ⟨f,h₀,hf,hr⟩ := Chain.join U hc (fun n => Or.inl ⟨rfl,hs n⟩)
  refine ⟨⟨f,h₀.trans hz,monotone_nat_of_le_succ (fun n => (hf n).le),?_,?_,hf⟩,hr⟩
  · intro x
    obtain ⟨n,hn⟩ := hex x
    obtain ⟨j,hj⟩ := hr n
    exact ⟨j,hj.symm ▸ hn⟩
  · intro n
    cases n with
    | zero => rw [h₀]; exact hs 0
    | succ n => exact (hf n).stable

variable (J : d.SectionSeries V P) (hd : G.separating)

theorem finite (fin : d.FiniteSections) (n : ℕ) : Module.Finite K (J.stage n) := by
  induction n with
  | zero => rw [J.zero]; infer_instance
  | succ n ih => exact (J.factor n).finite fin

def rep (n : ℕ) : G.Representation (J.stage n) :=
  (Representation.stable_rep hd (J.stable n)).choose

theorem rep_val (n : ℕ) (g : G.Point K) (x : J.stage n) :
    ((J.rep hd n).onPoints g x).val = V.onPoints g x.val :=
  (Representation.stable_rep hd (J.stable n)).choose_spec.2.2 g x

theorem rep_sub (n : ℕ) :
    Representation.TestMap (J.rep hd n) V (J.stage n).subtype :=
  (Representation.stable_rep hd (J.stable n)).choose_spec.2.1

def step (n : ℕ) : J.stage n →ₗ[K] J.stage (n+1) :=
  Submodule.inclusion (J.mono (Nat.le_succ n))

structure Rational : Prop where
  ambient : ∀ n, Representation.TestMap (J.rep hd n) V (J.stage n).subtype
  nested : ∀ {m n : ℕ} (h : m ≤ n), Representation.TestMap (J.rep hd m) (J.rep hd n)
    (Submodule.inclusion (J.mono h))
  finite : ∀ n, Module.Finite K (J.stage n)
  quotient : ∀ n, J.stage n = J.stage (n+1) ∨
    ∃ i : d.Λ, P i ∧ d.Dominant i.val ∧ ∃ f : J.stage (n+1) →ₗ[K] d.nabla i.val,
      Function.Surjective f ∧ Function.Exact (J.step n) f ∧
      (J.rep hd (n+1)).Intertwines (Induced.rep hd d.weights i.val) f ∧
      Representation.TestMap (J.rep hd (n+1)) (Induced.rep hd d.weights i.val) f ∧
      ∀ (R : Type) [CommRing R] [Algebra K R],
        Function.Injective ((J.step n).baseChange R) ∧
        Function.Exact ((J.step n).baseChange R) (f.baseChange R) ∧
        Function.Surjective (f.baseChange R)

theorem rational (fin : d.FiniteSections) : J.Rational hd where
  ambient := J.rep_sub hd
  finite := J.finite fin
  nested {m n} h := by
    apply (Representation.intertwines_test _ _ _).mp
    apply (Representation.intertwines_points hd _ _ _).mpr
    intro g x
    apply Subtype.ext
    exact (J.rep_val hd n g _).trans (J.rep_val hd m g x).symm
  quotient n := by
    rcases J.factor n with ⟨h,_⟩ | ⟨i,hi,_,_,f,hf,hk,ha⟩
    · exact Or.inl h
    have he : Function.Exact (J.step n) f := by
      apply LinearMap.exact_iff.mpr
      rw [step,Submodule.range_inclusion]
      exact Submodule.ext fun x => hk x
    have ht : (J.rep hd (n+1)).Intertwines (Induced.rep hd d.weights i.val) f := by
      apply (Representation.intertwines_points hd _ _ _).mpr
      intro g x
      rw [Induced.onPoints,← ha]
      exact congrArg f (Subtype.ext (J.rep_val hd _ g x).symm)
    exact Or.inr ⟨i,hi,i.property.2,f,hf,he,ht,(Representation.intertwines_test _ _ _).mp ht,
      fun R _ _ => ⟨Representation.injective_test R (Submodule.inclusion_injective _),
        Representation.exact_test R he hf,LinearMap.baseChange_surjective R hf⟩⟩

end SectionSeries
end CharTwo.AffineGroup.Flag.Data
