import ExtensionA204.OrbitAndOrdinary
import CharTwo.VertexGoodFiltration

/-!
# Rational good filtrations inside representations

Extend the argument of CharTwo.VertexGoodFiltration to GoodFiltrationSub.
For a kernel we also identify exactly the union of the resulting stages
in the tensor product, for each commutative test algebra.
-/
namespace LeviCheck
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {L : AffineGroup K A} {F : L.Flag} {d : F.Data} {V : L.Representation M}
  {S : Submodule K M} (J : GoodFiltrationSub d V S) (sep : L.separating)

namespace SubStages

include sep in
theorem exists_rep (n : ℕ) :
    ∃! W : L.Representation (J.stage n), W.Intertwines V (J.stage n).subtype := by
  obtain ⟨W,hw⟩ := Representation.induce V (J.stage n).subtype (J.stage n).subtype_injective
    fun u x => by
      rw [Submodule.range_subtype]
      exact Representation.stable_of_points sep V _ (J.stable n) x.property u
  refine ⟨W,hw,fun Y hy => Representation.equals_on_points sep ?_⟩
  intro g x
  apply (J.stage n).subtype_injective
  rw [← (Representation.intertwines_points sep _ _ _).mp hy,
    ← (Representation.intertwines_points sep _ _ _).mp hw]

def rep (n : ℕ) : L.Representation (J.stage n) := (exists_rep J sep n).choose

theorem subtype (n : ℕ) : (rep J sep n).Intertwines V (J.stage n).subtype :=
  (exists_rep J sep n).choose_spec.1

theorem points (n : ℕ) (g : L.Point K) (x : J.stage n) :
    (rep J sep n).onPoints g x = ⟨V.onPoints g x.val,J.stable n g _ x.property⟩ :=
  Subtype.ext ((Representation.intertwines_points sep _ _ _).mp (subtype J sep n) g x).symm

theorem nested {m n : ℕ} (h : m ≤ n) :
    (rep J sep m).Intertwines (rep J sep n) (Submodule.inclusion (J.mono h)) := by
  apply (Representation.intertwines_points sep _ _ _).mpr
  intro g x
  rw [points,points]
  rfl

def step (n : ℕ) : J.stage n →ₗ[K] J.stage (n+1) := Submodule.inclusion (J.mono (Nat.le_succ n))

variable (R : Type) [CommRing R] [Algebra K R]

/-- The image of a stage in the scalar extension of the ambient representation. -/
def over (n : ℕ) : Submodule R (R ⊗[K] M) := ((J.stage n).subtype.baseChange R).range

theorem over_mono : Monotone (over J R) := by
  rintro m n h _ ⟨x,rfl⟩
  refine ⟨(Submodule.inclusion (J.mono h)).baseChange R x,?_⟩
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,Submodule.subtype_comp_inclusion]

include sep in
theorem over_stable (n : ℕ) (g : L.Point R) (x : R ⊗[K] M) (hx : x ∈ over J R n) :
    V.onTest R g x ∈ over J R n := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨(rep J sep n).onTest R g y,
    ((Representation.intertwines_test _ _ _).mp (subtype J sep n) R g y).symm⟩

theorem over_union (x : R ⊗[K] M) :
    (∃ n, x ∈ over J R n) ↔ x ∈ (S.subtype.baseChange R).range := by
  constructor
  · rintro ⟨n,y,rfl⟩
    refine ⟨(Submodule.inclusion (J.le n)).baseChange R y,?_⟩
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,Submodule.subtype_comp_inclusion]
  rintro ⟨y,rfl⟩
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
    obtain ⟨m,hm⟩ := hy
    obtain ⟨n,hn⟩ := hz
    rw [map_add]
    exact ⟨max m n,Submodule.add_mem _ (over_mono J R (le_max_left m n) hm)
      (over_mono J R (le_max_right m n) hn)⟩
  | tmul r y =>
    obtain ⟨n,hn⟩ := J.exhaustive y.val y.property
    refine ⟨n,r ⊗ₜ[K] (⟨y.val,hn⟩ : J.stage n),?_⟩
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    rfl

/-- Exhaustion of the actual kernel after extension of scalars. -/
theorem over_kernel {f : M →ₗ[K] N} (hf : Function.Surjective f)
    (I : GoodFiltrationSub d V (LinearMap.ker f)) (x : R ⊗[K] M) :
    (∃ n, x ∈ over I R n) ↔ x ∈ LinearMap.ker (f.baseChange R) := by
  have ex : Function.Exact (LinearMap.ker f).subtype f :=
    LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  rw [over_union,LinearMap.exact_iff.mp (Representation.exact_test R ex hf)]

end SubStages
open SubStages

/-- The stages are rational submodules. The same quotient maps work on
all test algebras, including nonreduced ones. -/
structure RationalSub : Prop where
  ambient : ∀ n, (rep J sep n).Intertwines V (J.stage n).subtype
  nested : ∀ {m n : ℕ} (h : m ≤ n),
    (rep J sep m).Intertwines (rep J sep n) (Submodule.inclusion (J.mono h))
  factor : ∀ n, J.stage n = J.stage (n+1) ∨
    ∃ a : F.P, d.Dominant a ∧ ∃ p : J.stage (n+1) →ₗ[K] d.nabla a,
      Function.Surjective p ∧ Function.Exact (step J n) p ∧
      (rep J sep (n+1)).Intertwines (Induced.rep sep d.weights a) p ∧
      Representation.TestMap (rep J sep (n+1)) (Induced.rep sep d.weights a) p ∧
      ∀ (R : Type) [CommRing R] [Algebra K R],
        Function.Injective ((step J n).baseChange R) ∧
        Function.Exact ((step J n).baseChange R) (p.baseChange R) ∧
        Function.Surjective (p.baseChange R)
  stable : ∀ (R : Type) [CommRing R] [Algebra K R] (n : ℕ) (g : L.Point R),
    ∀ x ∈ over J R n, V.onTest R g x ∈ over J R n
  exhaustive : ∀ (R : Type) [CommRing R] [Algebra K R] (x : R ⊗[K] M),
    (∃ n, x ∈ over J R n) ↔ x ∈ (S.subtype.baseChange R).range

theorem rational_sub : RationalSub J sep where
  ambient := subtype J sep
  nested := fun h => SubStages.nested J sep h
  factor n := by
    rcases J.factor n with h | ⟨a,ha,p,hp,hk,he⟩
    · exact Or.inl h
    have ex : Function.Exact (step J n) p := by
      apply LinearMap.exact_iff.mpr
      rw [step,Submodule.range_inclusion]
      exact Submodule.ext fun x => hk x
    have hi : (rep J sep (n+1)).Intertwines (Induced.rep sep d.weights a) p := by
      apply (Representation.intertwines_points sep _ _ _).mpr
      intro g x
      rw [points,Induced.onPoints,he]
    exact Or.inr ⟨a,ha,p,hp,ex,hi,(Representation.intertwines_test _ _ _).mp hi,
      fun R _ _ => ⟨Representation.injective_test R (Submodule.inclusion_injective _),
        Representation.exact_test R ex hp,LinearMap.baseChange_surjective R hp⟩⟩
  stable := fun R _ _ => over_stable J sep R
  exhaustive := fun R _ _ => over_union J R

end
end LeviCheck
