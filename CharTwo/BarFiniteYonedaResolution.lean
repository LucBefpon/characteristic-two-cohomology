import CharTwo.BarFiniteYonedaInjective
import CharTwo.BarAlternateDual

/-!
# Resolutions internal to the finite category

The input consists of coactions on finite vector spaces and exact
intertwining maps. Every injectivity test quantifies only over finite
vector spaces. Keeping the given terms and maps gives an unrestricted
rational resolution. This operation is reversible for precisely the
termwise finite resolutions.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite
local notation "ε" => Dual.augmentation G


structure FiniteResolution (G : AffineGroup K A) [Module.Finite K A] where
  obj : ℕ → Alternate.Rep G
  finite : ∀ n, Module.Finite K (obj n).space
  start : Ground (Dual.augmentation G) →ₗ[K] (obj 0).space
  d : ∀ n, (obj n).space →ₗ[K] (obj (n+1)).space
  start_rep : (FiniteGroup.trivial G).Intertwines (obj 0).rep start
  d_rep : ∀ n, (obj n).rep.Intertwines (obj (n+1)).rep (d n)
  mono : Function.Injective start
  exact₀ : LinearMap.range start = LinearMap.ker (d 0)
  exact : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n+1))
  injective : ∀ n, FiniteTest (obj n).rep

namespace FiniteResolution
variable (J : FiniteResolution G)

def all : Alternate.RationalTerms G where
  obj := J.obj
  start := J.start
  d := J.d
  start_rep := J.start_rep
  d_rep := J.d_rep
  mono := J.mono
  exact₀ := J.exact₀
  exact := J.exact
  injective n := by
    let _ := J.finite n
    rw [← finiteTest_iff (J.obj n).rep]
    exact J.injective n

abbrev model := J.all.model

def ofAll (I : Alternate.RationalTerms G) (h : ∀ n, Module.Finite K (I.obj n).space) :
    FiniteResolution G where
  obj := I.obj
  finite := h
  start := I.start
  d := I.d
  start_rep := I.start_rep
  d_rep := I.d_rep
  mono := I.mono
  exact₀ := I.exact₀
  exact := I.exact
  injective n := by
    let _ := h n
    rw [finiteTest_iff (I.obj n).rep]
    exact I.injective n

variable (G)

def equivalence : FiniteResolution G ≃
    {I : Alternate.RationalTerms G // ∀ n, Module.Finite K (I.obj n).space} where
  toFun J := ⟨J.all,J.finite⟩
  invFun I := ofAll I.val I.property
  left_inv _ := rfl
  right_inv _ := rfl

variable [CharP K 2]

/-- The normalized resolution already lies in the finite category. -/
def normalized : FiniteResolution G where
  obj n := { space := term ε n, rep := resolutionTerm G n }
  finite := FiniteTerms.term_finite ε
  start := (Resolution.start ε).restrictScalars K
  d n := (differential ε n).restrictScalars K
  start_rep := start_intertwines G
  d_rep := differential_intertwines G
  mono := start_injective ε
  exact₀ := by
    apply Submodule.ext
    intro x
    exact SetLike.ext_iff.mp (exact_first ε) x
  exact n := by
    apply Submodule.ext
    intro x
    exact SetLike.ext_iff.mp (exact_next ε n) x
  injective n := by
    let _ := FiniteTerms.term_finite ε n
    change FiniteTest (resolutionTerm G n)
    rw [finiteTest_iff]
    exact term_comodule_injective G n

theorem normalized_start (c : Ground ε) :
    (normalized G).start c = Resolution.start ε c := rfl

theorem normalized_d (n : ℕ) (x : term ε n) : (normalized G).d n x = differential ε n x := rfl

end FiniteResolution

end
end CharTwo.Bar.Yoneda.Rational
