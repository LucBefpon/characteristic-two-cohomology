import CharTwo.BarFiniteYonedaComposition
import CharTwo.BarAlternatePullback

/-!
# Comparison morphisms between finite rational resolutions

The input is a family of intertwiners of finite representations after
restriction along a morphism of finite group schemes. The target is
injective in the finite category and the restricted source only needs
to be exact. Comparison families always exist.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

namespace FiniteResolution
open Alternate.Restriction
variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}
    [Module.Finite K A] [Module.Finite K B] (f : G.Hom H)
    (J : FiniteResolution H) (L : FiniteResolution G)
attribute [local instance] FiniteGroup.dualFinite Alternate.Rep.action Alternate.Rep.tower


def coord (n : ℕ) : J.model.space →ₗ[K] (J.obj n).space :=
  (show J.model.space →ₗ[H.Dual] (J.obj n).space from J.all.terms.coord n).restrictScalars K

theorem coord_inclusion (n : ℕ) (x : (J.obj n).space) :
    J.coord n (J.all.inclusion n x) = x := J.all.terms.coord_incl n x

theorem inclusion_coord {n : ℕ} {x : J.model.space} (hx : x ∈ J.model.term n) :
    J.all.inclusion n (J.coord n x) = x := by
  obtain ⟨y,rfl⟩ := hx
  exact congrArg (J.all.inclusion n) (J.coord_inclusion n y)

theorem coord_smul (a : H.Dual) (x : J.model.space) :
    J.coord n (a • x) = a • J.coord n x := map_smul (J.all.terms.coord n) a x

theorem inclusion_smul (a : H.Dual) (x : (J.obj n).space) :
    J.all.inclusion n (a • x) = a • J.all.inclusion n x := map_smul (J.all.terms.incl n) a x

structure Comparison where
  map : ∀ n, (J.obj n).space →ₗ[K] (L.obj n).space
  equivariant : ∀ n, (pullRep f (J.obj n).rep).Intertwines (L.obj n).rep (map n)
  chain : ∀ n x, L.d n (map n x) = map (n+1) (J.d n x)
  start : ∀ c : K, map 0 (J.start (c : Ground (Dual.augmentation H))) =
    L.start (c : Ground (Dual.augmentation G))

namespace Comparison
variable {f J L} (T : Comparison f J L)

theorem map_smul (n : ℕ) (a : G.Dual) (x : (J.obj n).space) :
    T.map n (f.dual a • x) = a • T.map n x := by
  have h := (Comodule.intertwines_iff _ _ _).mp (T.equivariant n) a x
  rw [pullRep_action] at h
  exact h.symm

def component (n : ℕ) : J.model.term n →ₗ[K] L.model.space :=
  (L.all.inclusion n).comp ((T.map n).comp
    ((J.coord n).comp ((J.model.term n).subtype.restrictScalars K)))

theorem component_linear (n : ℕ) : Linear f.dual (T.component n) := by
  intro a x
  change L.all.inclusion n (T.map n (J.coord n (f.dual a • x.val))) =
    a • L.all.inclusion n (T.map n (J.coord n x.val))
  rw [J.coord_smul,T.map_smul]
  exact L.inclusion_smul a _

def total : J.model.space →ₗ[K] L.model.space := assemble J.model T.component

theorem total_apply (n : ℕ) (x : (J.obj n).space) :
    T.total (J.all.inclusion n x) = L.all.inclusion n (T.map n x) := by
  refine (assemble_apply J.model T.component n (J.all.terms.incl_mem n x)).trans ?_
  exact congrArg (fun y => L.all.inclusion n (T.map n y)) (J.coord_inclusion n x)

theorem total_chain : Chain J.model L.model T.total := by
  apply total_ext J.model (f := (L.model.d.restrictScalars K).comp T.total)
    (g := T.total.comp (J.model.d.restrictScalars K))
  rintro n _ ⟨x,rfl⟩
  change L.model.d (T.total (J.all.inclusion n x)) = T.total (J.model.d (J.all.inclusion n x))
  erw [T.total_apply,L.all.inclusion_d,J.all.inclusion_d,T.total_apply,T.chain]
  rfl

def toComparison : Alternate.Restriction.Comparison f.dual J.model L.model where
  map := T.total
  linear := assemble_linear f.dual J.model T.component T.component_linear
  chain := T.total_chain
  degree := by
    rintro n _ ⟨x,rfl⟩
    exact ⟨_,(T.total_apply n x).symm⟩
  start c := (T.total_apply 0 _).trans (congrArg (L.all.inclusion 0) (T.start c))

theorem isComparison : Alternate.Pullback.IsComparison f J.model L.model T.total :=
  Alternate.Pullback.ofComparison f J.model L.model T.toComparison

variable (f J L)
variable (u : Alternate.Restriction.Comparison f.dual J.model L.model)

def onTerm (n : ℕ) : (J.obj n).space →ₗ[K] (L.obj n).space :=
  (L.coord n).comp (u.map.comp (J.all.inclusion n))

theorem onTerm_apply (n : ℕ) (x : (J.obj n).space) :
    L.all.inclusion n (onTerm f J L u n x) = u.map (J.all.inclusion n x) :=
  L.inclusion_coord (u.degree n _ (J.all.terms.incl_mem n x))

theorem onTerm_smul (n : ℕ) (a : G.Dual) (x : (J.obj n).space) :
    onTerm f J L u n (f.dual a • x) = a • onTerm f J L u n x := by
  change L.coord n (u.map (J.all.inclusion n (f.dual a • x))) =
    a • L.coord n (u.map (J.all.inclusion n x))
  erw [J.inclusion_smul,u.linear,L.coord_smul]

def ofComparison : Comparison f J L where
  map := onTerm f J L u
  equivariant n := by
    apply (Comodule.intertwines_iff _ _ _).mpr
    intro a x
    rw [pullRep_action]
    exact (onTerm_smul f J L u n a x).symm
  chain n x := by
    apply L.all.inclusion_injective (n+1)
    erw [← L.all.inclusion_d,onTerm_apply,onTerm_apply,← J.all.inclusion_d,u.chain]
  start c := by
    apply L.all.inclusion_injective 0
    exact (onTerm_apply f J L u 0 _).trans (u.start c)

variable [CharP K 2]

def canonical : Comparison f J L :=
  ofComparison f J L (Alternate.Restriction.compare f.dual J.model L.model f.dual_aug)

theorem exists_comparison : Nonempty (Comparison f J L) := ⟨canonical f J L⟩

end Comparison

end FiniteResolution

end
end CharTwo.Bar.Yoneda.Rational
