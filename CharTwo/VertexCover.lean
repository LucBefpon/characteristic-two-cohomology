import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The principal-open cover and its section ring

For `r : ι → R`, the intersection indexed by a finite subset `s` has ring
`R[(∏ i ∈ s, r i)⁻¹]`. The section ring is the equalizer inside the product
of the singleton localizations. The empty intersection is retained for the
augmented Čech complex. Localization is allowed to be the zero ring.
-/

noncomputable section
namespace CharTwo.Vertex.Cover

set_option autoImplicit false

variable {R ι : Type} [CommRing R] (r : ι → R)

/-- The coordinate ring of an intersection in the principal-open cover. -/
abbrev Chart (s : Finset ι) := Localization.Away (∏ i ∈ s, r i)

/-- The canonical localization homomorphism. -/
abbrev loc (s : Finset ι) : R →+* Chart r s := algebraMap R (Chart r s)

theorem chart_unit (s : Finset ι) : IsUnit (loc r s (∏ i ∈ s, r i)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem unit_of_subset {s t : Finset ι} (h : s ⊆ t) :
    IsUnit (loc r t (∏ i ∈ s, r i)) :=
  isUnit_of_dvd_unit (map_dvd (loc r t) (Finset.prod_dvd_prod_of_subset s t r h))
    (chart_unit r t)

/-- Restriction of regular functions to a smaller open. -/
def change {s t : Finset ι} (h : s ⊆ t) : Chart r s →+* Chart r t :=
  IsLocalization.Away.lift (∏ i ∈ s, r i) (unit_of_subset r h)

@[simp] theorem change_loc {s t : Finset ι} (h : s ⊆ t) (x : R) :
    change r h (loc r s x) = loc r t x :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem change_self (s : Finset ι) (x : Chart r s) :
    change r (Finset.Subset.refl s) x = x := by
  have he : change r (Finset.Subset.refl s) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (∏ i ∈ s, r i))
    exact RingHom.ext fun x => change_loc r (Finset.Subset.refl s) x
  rw [he]
  rfl

@[simp] theorem change_change {s t u : Finset ι} (h : s ⊆ t) (k : t ⊆ u)
    (x : Chart r s) :
    change r k (change r h x) = change r (Finset.Subset.trans h k) x := by
  have he : (change r k).comp (change r h) = change r (Finset.Subset.trans h k) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (∏ i ∈ s, r i))
    apply RingHom.ext
    intro a
    change change r k (change r h (loc r s a)) = change r (Finset.Subset.trans h k) (loc r s a)
    rw [change_loc, change_loc, change_loc]
  exact DFunLike.congr_fun he x

theorem zero_iff (s : Finset ι) (x : R) :
    loc r s x = 0 ↔ ∃ n : ℕ, (∏ i ∈ s, r i) ^ n * x = 0 := by
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (∏ i ∈ s, r i)
      (show loc r s x = loc r s 0 from hx.trans (map_zero _).symm)
    exact ⟨n,hn.trans (mul_zero _)⟩
  rintro ⟨n,hn⟩
  apply ((chart_unit r s).pow n).mul_right_eq_zero.mp
  rw [← map_pow, ← map_mul, hn, map_zero]

theorem exists_num {s : Finset ι} (y : Chart r s) :
    ∃ (n : ℕ) (x : R), y * loc r s (∏ i ∈ s, r i) ^ n = loc r s x :=
  IsLocalization.Away.surj _ y

abbrev Family := ∀ s : Finset ι, Chart r s

variable [DecidableEq ι]

/-- The signless Čech operator for characteristic two. -/
def coboundary : Family r →+ Family r :=
  AddMonoidHom.mk' (fun f s => ∑ i ∈ s, change r (Finset.erase_subset i s) (f (s.erase i)))
    (by
      intro f g
      funext s
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib])

theorem coboundary_apply (f : Family r) (s : Finset ι) :
    coboundary r f s = ∑ i ∈ s, change r (Finset.erase_subset i s) (f (s.erase i)) := rfl

/-- Pairwise agreement is tested on the twofold intersections. -/
def Compatible (x : ∀ i : ι, Chart r {i}) : Prop :=
  ∀ i j, change r (show {i} ⊆ ({i,j} : Finset ι) by simp) (x i) =
    change r (show {j} ⊆ ({i,j} : Finset ι) by simp) (x j)

/-- The equalizer ring of the finite principal-open cover. -/
def sections : Subalgebra R (∀ i : ι, Chart r {i}) where
  carrier := {x | Compatible r x}
  add_mem' := by
    intro x y hx hy i j
    simp only [Pi.add_apply, map_add, hx i j, hy i j]
  mul_mem' := by
    intro x y hx hy i j
    simp only [Pi.mul_apply, map_mul, hx i j, hy i j]
  zero_mem' := by intro i j; simp
  one_mem' := by intro i j; simp
  algebraMap_mem' := by
    intro x i j
    exact (change_loc r (show {i} ⊆ ({i,j} : Finset ι) by simp) x).trans
      (change_loc r (show {j} ⊆ ({i,j} : Finset ι) by simp) x).symm

abbrev res : R →+* sections r := algebraMap R (sections r)

@[simp] theorem res_apply (x : R) (i : ι) : (res r x).val i = loc r {i} x := rfl

theorem compatible (x : sections r) : Compatible r x.val := x.property

theorem compatible_on (x : sections r) {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    change r (Finset.singleton_subset_iff.mpr hi) (x.val i) =
      change r (Finset.singleton_subset_iff.mpr hj) (x.val j) := by
  have hs : ({i,j} : Finset ι) ⊆ s := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have he := congrArg (change r hs) (compatible r x i j)
  rw [change_change, change_change] at he
  exact he

theorem res_eq_zero (x : R) :
    res r x = 0 ↔ ∀ i : ι, loc r {i} x = 0 := by
  constructor
  · intro h i
    exact congrArg (fun y : sections r => y.val i) h
  exact fun h => Subtype.ext (funext h)

theorem res_ker (x : R) :
    res r x = 0 ↔ ∀ i : ι, ∃ n : ℕ, r i ^ n * x = 0 := by
  rw [res_eq_zero]
  exact forall_congr' fun i => (zero_iff r {i} x).trans (by rw [Finset.prod_singleton])

end CharTwo.Vertex.Cover
