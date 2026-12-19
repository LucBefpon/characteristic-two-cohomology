import CharTwo.VertexInducedAction
import CharTwo.VertexRationalExact

/-!
# Good filtrations by rational submodules

For a group with dense rational points, each stage inherits a unique
coaction. Every equivariant quotient map appearing in the filtration
intertwines this coaction with the induced one. The short exact
sequences and their equivariance persist over arbitrary K-algebras.
-/
namespace CharTwo.AffineGroup.Flag.Data.GoodFiltration
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} (J : d.GoodFiltration X) (hd : G.separating)

include hd in
theorem stable_coefficients (n : ℕ) (x : J.stage n) (u : G.Dual) :
    X.rep.action u x.val ∈ J.stage n := by
  have h : Symbol.Weights.Stable X.rep.onPoints (J.stage n) := by
    intro g b hb
    rw [X.act_rep]
    exact J.stable n g b hb
  exact Representation.stable_of_points hd X.rep _ h x.property u

include hd in
theorem rational_stage (n : ℕ) :
    ∃! V : G.Representation (J.stage n), V.Intertwines X.rep (J.stage n).subtype := by
  obtain ⟨V,hV⟩ := Representation.induce X.rep (J.stage n).subtype
    (J.stage n).subtype_injective (fun u x => by
      rw [Submodule.range_subtype]
      exact J.stable_coefficients hd n x u)
  refine ⟨V,hV,fun Y hY => Representation.equals_on_points hd ?_⟩
  intro g x
  apply (J.stage n).subtype_injective
  rw [←(Representation.intertwines_points hd _ _ _).mp hY,
    ←(Representation.intertwines_points hd _ _ _).mp hV]

def rep (n : ℕ) : G.Representation (J.stage n) := (J.rational_stage hd n).choose

theorem subtype (n : ℕ) : (J.rep hd n).Intertwines X.rep (J.stage n).subtype :=
  (J.rational_stage hd n).choose_spec.1

theorem points (n : ℕ) (g : G.Point K) (x : J.stage n) :
    (J.rep hd n).onPoints g x = ⟨X.act g x.val,J.stable n g _ x.property⟩ := by
  apply Subtype.ext
  exact ((Representation.intertwines_points hd _ _ _).mp (J.subtype hd n) g x).symm.trans
    (X.act_rep g x.val)

theorem inclusion {m n : ℕ} (h : m ≤ n) :
    (J.rep hd m).Intertwines (J.rep hd n) (Submodule.inclusion (J.mono h)) := by
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g x
  rw [J.points,J.points]
  rfl

/-- This applies to every choice of the quotient map. -/
theorem quotient {n : ℕ} {a : F.P} (p : J.stage n →ₗ[K] d.nabla a)
    (h : ∀ (g : G.Point K) (x : J.stage n),
      p ⟨X.act g x.val,J.stable n g _ x.property⟩ = inducedAct d.weights a g (p x)) :
    (J.rep hd n).Intertwines (Induced.rep hd d.weights a) p := by
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g x
  rw [J.points,Induced.onPoints,h]

theorem quotient_test {n : ℕ} {a : F.P} (p : J.stage n →ₗ[K] d.nabla a)
    (h : ∀ (g : G.Point K) (x : J.stage n),
      p ⟨X.act g x.val,J.stable n g _ x.property⟩ = inducedAct d.weights a g (p x)) :
    Representation.TestMap (J.rep hd n) (Induced.rep hd d.weights a) p :=
  (Representation.intertwines_test _ _ _).mp (J.quotient hd p h)

def step (n : ℕ) : J.stage n →ₗ[K] J.stage (n+1) :=
  Submodule.inclusion (J.mono (Nat.le_succ n))

/-- The whole filtration, with one choice of quotient maps working for
every test algebra. Each rational object is specified by its coaction. -/
structure Rational : Prop where
  ambient : ∀ n, (J.rep hd n).Intertwines X.rep (J.stage n).subtype
  nested : ∀ {m n} (h : m ≤ n),
    (J.rep hd m).Intertwines (J.rep hd n) (Submodule.inclusion (J.mono h))
  factor : ∀ n, J.stage n = J.stage (n+1) ∨
    ∃ a : F.P, d.Dominant a ∧ ∃ p : J.stage (n+1) →ₗ[K] d.nabla a,
      Function.Surjective p ∧ Function.Exact (J.step n) p ∧
      (J.rep hd (n+1)).Intertwines (Induced.rep hd d.weights a) p ∧
      Representation.TestMap (J.rep hd (n+1)) (Induced.rep hd d.weights a) p ∧
      ∀ (S : Type) [CommRing S] [Algebra K S],
        Function.Injective ((J.step n).baseChange S) ∧
        Function.Exact ((J.step n).baseChange S) (p.baseChange S) ∧
        Function.Surjective (p.baseChange S)

theorem rational : J.Rational hd where
  ambient := J.subtype hd
  nested := fun h => J.inclusion hd h
  factor n := by
    rcases J.factor n with h|⟨a,ha,p,hp,hk,he⟩
    · exact Or.inl h
    have ex : Function.Exact (J.step n) p := by
      apply LinearMap.exact_iff.mpr
      rw [step,Submodule.range_inclusion]
      exact Submodule.ext fun x => hk x
    exact Or.inr ⟨a,ha,p,hp,ex,J.quotient hd p he,J.quotient_test hd p he,
      fun S _ _ => ⟨Representation.injective_test S (Submodule.inclusion_injective _),
        Representation.exact_test S ex hp,LinearMap.baseChange_surjective S hp⟩⟩

variable (S : Type) [CommRing S] [Algebra K S]

/-- Actual submodules in the extension of scalars of the algebra. -/
def over (n : ℕ) : Submodule S (S ⊗[K] B) := ((J.stage n).subtype.baseChange S).range

theorem over_injective (n : ℕ) : Function.Injective ((J.stage n).subtype.baseChange S) :=
  Representation.injective_test S (J.stage n).subtype_injective

theorem over_zero : J.over S 0 = ⊥ := by
  rw [over,J.zero]
  have e : (⊥ : Submodule K B).subtype = 0 := LinearMap.ext fun x =>
    (Submodule.mem_bot K).mp x.property
  rw [e,LinearMap.baseChange_zero,LinearMap.range_zero]

theorem over_mono : Monotone (J.over S) := by
  rintro m n h _ ⟨x,rfl⟩
  refine ⟨(Submodule.inclusion (J.mono h)).baseChange S x,?_⟩
  rw [←LinearMap.comp_apply,←LinearMap.baseChange_comp,Submodule.subtype_comp_inclusion]

theorem over_exhaustive (x : S ⊗[K] B) : ∃ n, x ∈ J.over S n := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨max m n,Submodule.add_mem _ (J.over_mono S (le_max_left m n) hm)
      (J.over_mono S (le_max_right m n) hn)⟩
  | tmul s b =>
    obtain ⟨n,hn⟩ := J.exhaustive b
    exact ⟨n,s ⊗ₜ[K] (⟨b,hn⟩ : J.stage n),LinearMap.baseChange_tmul _ _ _⟩

include hd in
theorem over_stable (n : ℕ) (g : G.Point S) (x : S ⊗[K] B) (hx : x ∈ J.over S n) :
    X.rep.onTest S g x ∈ J.over S n := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨(J.rep hd n).onTest S g y,
    ((Representation.intertwines_test _ _ _).mp (J.subtype hd n) S g y).symm⟩

end
end CharTwo.AffineGroup.Flag.Data.GoodFiltration
