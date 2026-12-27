import CharTwo.BarAlternateModel

/-!
# An ordinary sequence of injective modules

No realization as an internal direct sum is required of the input.
Any exact augmented sequence of injectives gives a model by taking
its external direct sum.
-/

namespace CharTwo.Bar.Alternate
noncomputable section
open Resolution
open scoped DirectSum
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

structure Terms (ε : A →ₐ[K] K) where
  obj : ℕ → Yoneda.Obj A
  start : Ground ε →ₗ[A] (obj 0).V
  d : ∀ n, Yoneda.Hom (obj n) (obj (n+1))
  mono : Function.Injective start
  exact₀ : LinearMap.range start = LinearMap.ker (d 0)
  exact : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n+1))
  injective : ∀ n, IsInjectiveModule A (obj n).V

namespace Terms
variable {ε : A →ₐ[K] K} (J : Terms ε)

abbrev Sum := ⨁ n, (J.obj n).V

def incl (n : ℕ) : (J.obj n).V →ₗ[A] J.Sum :=
  DirectSum.lof A ℕ (fun i => (J.obj i).V) n

def coord (n : ℕ) : J.Sum →ₗ[A] (J.obj n).V :=
  DirectSum.component A ℕ (fun i => (J.obj i).V) n

@[simp] theorem coord_incl (n : ℕ) (x : (J.obj n).V) : J.coord n (J.incl n x) = x := by
  rw [coord,incl,DirectSum.component.of]
  simp

theorem coord_other {m n : ℕ} (h : m ≠ n) (x : (J.obj m).V) :
    J.coord n (J.incl m x) = 0 := by
  rw [coord,incl,DirectSum.component.of,dite_eq_right h]

theorem incl_injective (n : ℕ) : Function.Injective (J.incl n) :=
  Function.LeftInverse.injective (g := J.coord n) (J.coord_incl n)

def term (n : ℕ) := LinearMap.range (J.incl n)

theorem incl_mem (n : ℕ) (x : (J.obj n).V) : J.incl n x ∈ J.term n := ⟨x,rfl⟩

theorem term_independent : iSupIndep J.term := by
  rw [iSupIndep_def]
  intro n
  have hle : (⨆ m, ⨆ (_ : m ≠ n), J.term m) ≤ LinearMap.ker (J.coord n) := by
    refine iSup_le fun m => iSup_le fun hm => ?_
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (J.coord_other hm x)
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,rfl⟩ hx
  have h := LinearMap.mem_ker.mp (hle hx)
  rw [J.coord_incl] at h
  rw [h,map_zero]

theorem term_exhaustive : (⨆ n, J.term n) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | of i x => exact le_iSup J.term i (J.incl_mem i x)

theorem term_injective (n : ℕ) : IsInjectiveModule A (J.term n) := by
  apply IsInjectiveModule.retract (J.injective n) ((J.coord n).comp (J.term n).subtype) (J.incl n).rangeRestrict
  rintro ⟨_,x,rfl⟩
  exact Subtype.ext (congrArg (J.incl n) (J.coord_incl n x))

def diff : Module.End A J.Sum :=
  DirectSum.toModule A ℕ J.Sum (fun n => (J.incl (n+1)).comp (J.d n))

theorem diff_incl (n : ℕ) (x : (J.obj n).V) :
    J.diff (J.incl n x) = J.incl (n+1) (J.d n x) :=
  DirectSum.toModule_lof _ _ _

theorem diff_zero (n : ℕ) (x : (J.obj n).V) :
    J.diff (J.incl n x) = 0 ↔ J.d n x = 0 := by
  rw [J.diff_incl,map_eq_zero_iff _ (J.incl_injective _)]

def model : Model ε where
  space := J.Sum
  scalar := Module.compHom J.Sum (algebraMap K A)
  tower := by
    let : Module K J.Sum := Module.compHom J.Sum (algebraMap K A)
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  term := J.term
  independent := J.term_independent
  exhaustive := J.term_exhaustive
  d := J.diff
  up := by
    rintro n _ ⟨x,rfl⟩
    rw [J.diff_incl]
    exact J.incl_mem _ _
  start := (J.incl 0).comp J.start
  first := fun c => J.incl_mem _ (J.start c)
  mono := (J.incl_injective 0).comp J.mono
  exact₀ := by
    rintro _ ⟨x,rfl⟩
    rw [J.diff_zero,← LinearMap.mem_ker,← J.exact₀]
    exact ⟨fun ⟨c,hc⟩ => ⟨c,congrArg (J.incl 0) hc⟩,
      fun ⟨c,hc⟩ => ⟨c,J.incl_injective 0 hc⟩⟩
  exact := by
    rintro n _ ⟨x,rfl⟩
    rw [J.diff_zero,← LinearMap.mem_ker,← J.exact n]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,J.incl_mem n y,J.diff_incl n y⟩
    · rintro ⟨_,⟨y,rfl⟩,hy⟩
      rw [J.diff_incl] at hy
      exact ⟨y,J.incl_injective _ hy⟩
  injective := J.term_injective

theorem model_d (n : ℕ) (x : (J.obj n).V) :
    J.model.d (J.incl n x) = J.incl (n+1) (J.d n x) := J.diff_incl n x

theorem model_start (c : Ground ε) : J.model.start c = J.incl 0 (J.start c) := rfl

end Terms
end
end CharTwo.Bar.Alternate
