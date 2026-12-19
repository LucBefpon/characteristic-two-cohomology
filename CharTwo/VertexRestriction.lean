import CharTwo.VertexComparison

/-!
# The two error columns as the kernel and cokernel of restriction

At column zero the Čech cochain is an element of the localization at one.
At column one it is precisely a tuple of functions on the principal opens,
and the cocycle condition says that these functions agree on overlaps.
This file turns the abstract vanishing into injectivity and existence of
homogeneous extensions along the actual restriction map.
-/

noncomputable section
namespace CharTwo.Vertex

open Cover

set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] (D : Differential K (Poly ι K))

theorem local_twice (s : Finset ι) (x : Local D s) : x + x = 0 := by
  have h : (1 : D.H) + 1 = 0 := by
    simpa only [map_one,map_add,map_zero] using
      congrArg (algebraMap K D.H) (CharTwo.add_self_eq_zero (1 : K))
  have h' : (1 : Local D s) + 1 = 0 := by
    simpa only [map_one,map_add,map_zero] using congrArg (localize D s) h
  exact calc
    x + x = (1 + 1) * x := by rw [add_mul, one_mul]
    _ = 0 := by rw [h', zero_mul]

theorem empty_injective : Function.Injective (localize D ∅) := by
  intro x y h
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (∏ i ∈ (∅ : Finset ι), squareClass D i) h
  simpa using hn

variable [DecidableEq ι]

/-- A global class placed in column zero. -/
def augment (a : D.H) : Cochain D :=
  fun s => if s = ∅ then localize D s a else 0

@[simp] theorem augment_empty (a : D.H) : augment D a ∅ = localize D ∅ a :=
  ite_eq_left rfl

theorem augment_zero : augment D 0 = 0 := by
  funext s
  simp [augment]

theorem augment_eq_zero (a : D.H) : augment D a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply empty_injective D
    rw [← augment_empty,h,map_zero]
    rfl
  rintro rfl
  exact augment_zero D

/-- A section placed in column one. -/
def singles (y : Puncture D) : Cochain D := fun s =>
  if s.card = 1 then
    ∑ i ∈ s, if hi : i ∈ s then
      Cover.change (squareClass D) (Finset.singleton_subset_iff.mpr hi) (y.val i) else 0
  else 0

@[simp] theorem singles_apply (y : Puncture D) (i : ι) : singles D y {i} = y.val i := by
  simp [singles, change_self]

theorem singles_injective : Function.Injective (singles D) := by
  intro y z h
  apply Subtype.ext
  funext i
  rw [← singles_apply D y i, h, singles_apply]

theorem singles_zero : singles D 0 = 0 := by
  funext s
  simp [singles]

theorem change_erase (a : Cochain D) {s t : Finset ι} {i : ι} (he : s.erase i = t)
    (ht : t ⊆ s) :
    Cover.change (squareClass D) (Finset.erase_subset i s) (a (s.erase i)) =
    Cover.change (squareClass D) ht (a t) := by
  subst t
  rfl

theorem cob_singleton (a : Cochain D) (i : ι) :
    cob D a {i} = Cover.change (squareClass D) (Finset.empty_subset {i}) (a ∅) := by
  rw [cob,coboundary_apply,Finset.sum_singleton]
  exact change_erase D a (Finset.erase_singleton i) _

theorem cob_augment (a : D.H) : cob D (augment D a) = singles D (restrict D a) := by
  funext s
  by_cases hs : s.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    rw [cob_singleton, augment_empty, change_loc, singles_apply]
    rfl
  rw [singles,ite_eq_right hs,cob,coboundary_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have he : s.erase i ≠ ∅ := by
    have := Finset.card_erase_of_mem hi
    have := Finset.card_pos.mpr ⟨i,hi⟩
    intro he
    have := Finset.card_eq_zero.mpr he
    omega
  rw [augment,ite_eq_right he,map_zero]

theorem cob_singles (y : Puncture D) : cob D (singles D y) = 0 := by
  funext s
  change cob D (singles D y) s = 0
  rw [cob,coboundary_apply]
  by_cases hs : s.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hs
    have hi : i ∈ ({i,j} : Finset ι) := by simp
    have hj : j ∈ ({i,j} : Finset ι) := by simp
    have he : ({i,j} : Finset ι).erase i = {j} := Finset.erase_insert (by simp [hij])
    have he' : ({i,j} : Finset ι).erase j = {i} := by
      rw [Finset.erase_insert_of_ne hij, Finset.erase_singleton]
      simp
    rw [Finset.sum_pair hij,change_erase D _ he (Finset.singleton_subset_iff.mpr hj),
        change_erase D _ he' (Finset.singleton_subset_iff.mpr hi), singles_apply, singles_apply,
        compatible_on _ y hi hj,local_twice]
  apply Finset.sum_eq_zero
  intro i hi
  have he : (s.erase i).card ≠ 1 := by
    rw [Finset.card_erase_of_mem hi]
    omega
  rw [singles,ite_eq_right he,map_zero]

variable {D} {q : ℤ} {z : D.cycles} {y : Puncture D}

theorem augment_grade (hz : Hom q z.val) : CoGrade D 0 q (augment D (D.cls z)) := by
  intro s
  constructor
  · rw [augment]
    split
    · exact localHom_global D s hz
    exact localHom_zero D s q
  intro h
  rw [augment,ite_eq_right (fun hs => h (Finset.card_eq_zero.mpr hs))]

theorem SectionHom.singles_grade (hy : SectionHom D q y) :
    CoGrade D 1 q (singles D y) := by
  intro s
  constructor
  · by_cases hs : s.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
      rw [singles_apply]
      exact hy i
    rw [singles,ite_eq_right hs]
    exact localHom_zero D _ _
  intro hs
  rw [singles,ite_eq_right hs]

theorem CoGrade.augment_of_zero {a : Cochain D} (ha : CoGrade D 0 q a) :
    ∃ z : D.cycles, Hom q z.val ∧ a = augment D (D.cls z) := by
  obtain ⟨m,z,hz,he⟩ := (ha ∅).1
  rw [Finset.card_empty,Nat.cast_zero,mul_zero,add_zero] at hz
  have hd : localize D ∅ (∏ i ∈ (∅ : Finset ι), squareClass D i) = 1 :=
    (congrArg (localize D ∅) Finset.prod_empty).trans (map_one _)
  rw [hd,one_pow,mul_one] at he
  refine ⟨z,hz,?_⟩
  funext s
  by_cases hs : s = ∅
  · subst s
    rw [augment_empty,he]
  rw [augment,ite_eq_right hs,(ha s).2 (fun heq => hs (Finset.card_eq_zero.mp heq))]

theorem AugmentInjective.detect (h : AugmentInjective D q) (hz : Hom q z.val)
    (he : restrict D (D.cls z) = 0) : D.cls z = 0 := by
  apply (augment_eq_zero D _).mp
  exact h _ (augment_grade hz) (by rw [cob_augment,he,singles_zero])

theorem Vanishes.extend (h : Vanishes D 0 q) (hy : SectionHom D q y) :
    ∃ z : D.cycles, Hom q z.val ∧ restrict D (D.cls z) = y := by
  obtain ⟨b,hb,he⟩ := h _ hy.singles_grade (cob_singles D y)
  obtain ⟨z,hz,rfl⟩ := hb.augment_of_zero
  rw [cob_augment] at he
  exact ⟨z,hz,singles_injective D he.symm⟩

end CharTwo.Vertex
