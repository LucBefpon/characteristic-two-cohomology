import CharTwo.SymbolSectionExtension

/-!
# Endomorphisms of a principal-open union

A coordinate pullback whose images of the defining functions still define
a cover acts on the whole section algebra. Uniqueness of the extension on
each chart proves the action laws by checking them on global functions.
-/

namespace CharTwo.Symbol.SectionPull
open Vertex.Cover
noncomputable section
set_option autoImplicit false

variable {K R B ι : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]
  (r : ι → R) (p : R →ₐ[K] R)

/-- The pulled-back principal opens still cover this union. -/
structure Stable : Prop where
  mem : ∀ i : ι, r i ∈ (Ideal.span (Set.range (p ∘ r))).radical

theorem stable_of_inverse (q : R →ₐ[K] R) (inv : ∀ a, p (q a) = a)
    (hq : ∀ i, q (r i) ∈ Ideal.span (Set.range r)) : Stable r p := by
  constructor
  intro i
  have hm := Ideal.mem_map_of_mem p (hq i)
  rw [Ideal.map_span, ← Set.range_comp, inv] at hm
  exact Ideal.le_radical hm

theorem stable_cover (hp : Stable r p) (f : R →ₐ[K] B)
    (h : Ideal.span (Set.range (f ∘ r)) = ⊤) :
    Ideal.span (Set.range (f.comp p ∘ r)) = ⊤ := by
  apply ideal_top r f h
  intro i
  obtain ⟨n, hn⟩ := hp.mem i
  have hm := Ideal.mem_map_of_mem f hn
  rw [Ideal.map_span, ← Set.range_comp, map_pow] at hm
  exact ⟨n, hm⟩

def locAlg (K : Type) [Field K] [Algebra K R] (s : Finset ι) : R →ₐ[K] Chart r s :=
  IsScalarTower.toAlgHom K R (Chart r s)

def changeAlg (K : Type) [Field K] [Algebra K R] {s t : Finset ι} (hst : s ⊆ t) :
    Chart r s →ₐ[K] Chart r t where
  __ := Vertex.Cover.change r hst
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply K R (Chart r s),
      IsScalarTower.algebraMap_apply K R (Chart r t)]
    exact change_loc r hst _

theorem loc_cover (K : Type) [Field K] [Algebra K R] {s : Finset ι} (hs : s.Nonempty) :
    Ideal.span (Set.range (locAlg r K s ∘ r)) = ⊤ := by
  obtain ⟨i, hi⟩ := hs
  have hu := unit_of_subset r (Finset.singleton_subset_iff.mpr hi)
  rw [Finset.prod_singleton] at hu
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hu

variable [Fintype ι] [DecidableEq ι]

def onChart (hp : Stable r p) {s : Finset ι} (hs : s.Nonempty) :
    ↥(sections r) →ₐ[K] Chart r s :=
  pull r ((locAlg r K s).comp p) (stable_cover r p hp _ (loc_cover r K hs))

theorem onChart_res (hp : Stable r p) {s : Finset ι} (hs : s.Nonempty) (a : R) :
    onChart r p hp hs (res r a) = loc r s (p a) := pull_res _ _ _ _

theorem onChart_change (hp : Stable r p) {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t)
    (x : sections r) :
    Vertex.Cover.change r hst (onChart r p hp hs x) = onChart r p hp (hs.mono hst) x := by
  have he : (changeAlg r K hst).comp (onChart r p hp hs) = onChart r p hp (hs.mono hst) := by
    apply unique
    intro a
    rw [AlgHom.comp_apply, onChart_res]
    exact change_loc r hst _
  exact DFunLike.congr_fun he x

/-- Induced endomorphism on sections, glued using uniqueness on overlaps. -/
def mapSections (hp : Stable r p) : ↥(sections r) →ₐ[K] ↥(sections r) where
  toFun x := ⟨fun i => onChart r p hp (Finset.singleton_nonempty i) x, fun i j => by
    exact (onChart_change r p hp (Finset.singleton_nonempty i)
      (show {i} ⊆ ({i,j} : Finset ι) by simp) x).trans
        (onChart_change r p hp (Finset.singleton_nonempty j)
          (show {j} ⊆ ({i,j} : Finset ι) by simp) x).symm⟩
  map_zero' := Subtype.ext (funext fun i => map_zero (onChart r p hp (Finset.singleton_nonempty i)))
  map_one' := Subtype.ext (funext fun i => map_one (onChart r p hp (Finset.singleton_nonempty i)))
  map_add' x y := Subtype.ext (funext fun i =>
    map_add (onChart r p hp (Finset.singleton_nonempty i)) x y)
  map_mul' x y := Subtype.ext (funext fun i =>
    map_mul (onChart r p hp (Finset.singleton_nonempty i)) x y)
  commutes' k := Subtype.ext (funext fun i =>
    (onChart r p hp (Finset.singleton_nonempty i)).commutes k)

theorem mapSections_res (hp : Stable r p) (a : R) :
    mapSections r p hp (res r a) = res r (p a) :=
  Subtype.ext (funext fun i => onChart_res r p hp (Finset.singleton_nonempty i) a)

def coord (K : Type) [Field K] [Algebra K R] (i : ι) : ↥(sections r) →ₐ[K] Chart r {i} where
  toFun x := x.val i
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem map_unique (hp : Stable r p) (e : ↥(sections r) →ₐ[K] ↥(sections r))
    (he : ∀ a, e (res r a) = res r (p a)) : e = mapSections r p hp := by
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  funext i
  have h : (coord r K i).comp e = onChart r p hp (Finset.singleton_nonempty i) := by
    apply unique
    intro a
    rw [AlgHom.comp_apply, he]
    rfl
  exact DFunLike.congr_fun h x

/-- Compatibility of pullback on sections with a commutative square of
coordinate maps. -/
theorem pull_natural (hp : Stable r p) (f : R →ₐ[K] B)
    (h : Ideal.span (Set.range (f ∘ r)) = ⊤) (b : B →ₐ[K] B)
    (he : ∀ a : R, f (p a) = b (f a)) (x : sections r) :
    pull r f h (mapSections r p hp x) = b (pull r f h x) := by
  have cv := stable_cover r p hp f h
  have h₁ := unique _ _ cv ((pull r f h).comp (mapSections r p hp)) (by
    intro a
    rw [AlgHom.comp_apply, mapSections_res, pull_res]
    rfl)
  have h₂ := unique _ _ cv (b.comp (pull r f h)) (by
    intro a
    rw [AlgHom.comp_apply, pull_res]
    exact (he a).symm)
  exact DFunLike.congr_fun (h₁.trans h₂.symm) x

end
end CharTwo.Symbol.SectionPull
