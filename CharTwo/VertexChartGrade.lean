import CharTwo.VertexLocalization
import Mathlib.Tactic.Ring

/-!
# Grading on the localized cohomology rings

Degree `q` means that a representative with denominator of degree `e` has a
homogeneous numerator in degree `q + e`. The Laurent expansion gives the
same grading and a well-defined projection to each degree on the quotient.
-/

noncomputable section
namespace CharTwo.Vertex

open MvPolynomial Cover

set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] (D : Differential K (Poly ι K))

/-- The degree-`q` subspace of a localization of polynomial cohomology. -/
def LocalHom (s : Finset ι) (q : ℤ) (y : Local D s) : Prop :=
  ∃ (m : ℕ) (z : D.cycles), Hom (q + 2 * (m : ℤ) * s.card) z.val ∧
    y * localize D s (∏ i ∈ s, squareClass D i) ^ m = localize D s (D.cls z)

/-- A section is homogeneous if it is homogeneous on every chart. -/
def SectionHom [DecidableEq ι] (q : ℤ) (y : Puncture D) : Prop :=
  ∀ i, LocalHom D {i} q (y.val i)

theorem localHom_zero (s : Finset ι) (q : ℤ) : LocalHom D s q 0 :=
  ⟨0,0,hom_zero _,by rw [zero_mul, map_zero, map_zero]⟩

theorem localHom_global (s : Finset ι) {q : ℤ} {z : D.cycles} (hz : Hom q z.val) :
    LocalHom D s q (localize D s (D.cls z)) := by
  refine ⟨0,z,?_,?_⟩
  · simpa using hz
  rw [pow_zero, mul_one]

variable {D} {s t : Finset ι} {x x' : Laurent ι K} {y y' : Local D s} {p q : ℤ}

theorem LocalHom.mul (h : LocalHom D s p y) (h' : LocalHom D s q y') :
    LocalHom D s (p+q) (y*y') := by
  obtain ⟨m,z,hz,he⟩ := h
  obtain ⟨n,w,hw,hf⟩ := h'
  refine ⟨m+n,z*w,?_,?_⟩
  · rw [show p + q + 2 * ((m+n : ℕ) : ℤ)*s.card =
        (p + 2*(m : ℤ)*s.card) + (q + 2*(n : ℤ)*s.card) by push_cast; ring]
    exact hz.mul hw
  rw [pow_add, mul_mul_mul_comm, he, hf, map_mul, map_mul]

theorem LocalHom.pow (h : LocalHom D s q y) (n : ℕ) :
    LocalHom D s (n * q) (y^n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    refine ⟨0,1,?_,by simp⟩
    change Hom _ (1 : Poly ι K)
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    intro a ha
    have : a = 0 := by
      classical
      by_contra hne
      apply ha
      rw [← map_one (C (σ := ι) (R := K)), coeff_C, ite_eq_right (Ne.symm hne)]
    rw [this, map_zero, Nat.cast_zero]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

variable [Fintype ι]

theorem degree_block (s : Finset ι) (m : ℕ) :
    ((Finsupp.degree (block s m + block s m) : ℕ) : ℤ) = 2 * (m : ℤ) * s.card := by
  rw [degree_eq, ← Finset.sum_subset (Finset.subset_univ s) (by
    intro i _ hi
    simp [Finsupp.add_apply, block_notMem hi])]
  rw [Finset.sum_congr rfl (g := fun _ => (m : ℤ) + m) (by
    intro i hi
    simp [Finsupp.add_apply, block_mem hi]), Finset.sum_const, Int.nsmul_eq_mul]
  ring

theorem localHom_iff :
    LocalHom D s q y ↔ ∃ x, Rep D s x y ∧ Pure q x := by
  constructor
  · rintro ⟨m,z,hz,he⟩
    refine ⟨frac (block s m) z.val,⟨m,z,rfl,?_⟩,?_⟩
    · rw [cls_denominator, map_pow]
      exact he
    rw [pure_frac, degree_block]
    exact hz
  rintro ⟨_,⟨m,z,rfl,he⟩,hp⟩
  rw [cls_denominator, map_pow] at he
  rw [pure_frac, degree_block] at hp
  exact ⟨m,z,hp,he⟩

theorem Rep.hom (hr : Rep D s x y) (hx : Pure q x) : LocalHom D s q y :=
  localHom_iff.mpr ⟨x,hr,hx⟩

theorem LocalHom.change (h : LocalHom D s q y) (hst : s ⊆ t) :
    LocalHom D t q (Cover.change (squareClass D) hst y) := by
  obtain ⟨x,hr,hp⟩ := localHom_iff.mp h
  exact (hr.change hst).hom hp

theorem Rep.part_congr (h : Quadratic D) (hr : Rep D s x y) (hr' : Rep D s x' y)
    (q : ℤ) : Rep D s (part q x - part q x') 0 := by
  have ha := hr.sub hr'
  rw [sub_self] at ha
  obtain ⟨w,hw,he⟩ := rep_zero_iff.mp ha
  rw [← map_sub, he]
  have hv := h.delta_part (q-1) w
  rw [sub_add_cancel] at hv
  rw [← hv]
  exact rep_delta D (hw.part_mem _)

theorem Rep.part_exists (h : Quadratic D) (hr : Rep D s x y) (q : ℤ) :
    ∃ b, Rep D s (part q x) b := by
  apply rep_of_cycle (hr.on_chart.part_mem _)
  rw [h.delta_part, hr.cycle, map_zero]

theorem project_exists (h : Quadratic D) (q : ℤ) (y : Local D s) :
    ∃ b, ∀ x, Rep D s x y → Rep D s (part q x) b := by
  obtain ⟨x,hx⟩ := rep_of_local D y
  obtain ⟨b,hb⟩ := hx.part_exists h q
  refine ⟨b,fun x' hx' => ?_⟩
  have he := (hx'.part_congr h hx q).add hb
  rw [sub_add_cancel, zero_add] at he
  exact he

/-- Homogeneous projection on actual localized cohomology, independent of
the Laurent representative. -/
def project (h : Quadratic D) (s : Finset ι) (q : ℤ) : Local D s →+ Local D s :=
  AddMonoidHom.mk' (fun y => (project_exists h q y).choose) (by
    intro y z
    obtain ⟨x,hx⟩ := rep_of_local D y
    obtain ⟨w,hw⟩ := rep_of_local D z
    have hyz := (project_exists h q (y+z)).choose_spec _ (hx.add hw)
    rw [map_add] at hyz
    exact hyz.unique (((project_exists h q y).choose_spec _ hx).add
      ((project_exists h q z).choose_spec _ hw)))

theorem Rep.project (h : Quadratic D) (hr : Rep D s x y) (q : ℤ) :
    Rep D s (part q x) (project h s q y) :=
  (project_exists h q y).choose_spec _ hr

theorem project_hom (h : Quadratic D) (s : Finset ι) (q : ℤ) (y : Local D s) :
    LocalHom D s q (project h s q y) := by
  obtain ⟨x,hr⟩ := rep_of_local D y
  exact (hr.project h q).hom (pure_part q x)

theorem LocalHom.project_eq (h : Quadratic D) (hy : LocalHom D s q y) (p : ℤ) :
    project h s p y = if p = q then y else 0 := by
  obtain ⟨x,hr,hx⟩ := localHom_iff.mp hy
  have hb := hr.project h p
  rw [hx.part_eq] at hb
  split at hb <;> rename_i hp
  · rw [ite_eq_left hp]
    exact hb.unique hr
  rw [ite_eq_right hp]
  exact hb.unique (rep_zero D s)

theorem project_change (h : Quadratic D) (hst : s ⊆ t) (q : ℤ) (y : Local D s) :
    project h t q (Cover.change (squareClass D) hst y) =
      Cover.change (squareClass D) hst (project h s q y) := by
  obtain ⟨x,hr⟩ := rep_of_local D y
  exact ((hr.change hst).project h q).unique ((hr.project h q).change hst)

end CharTwo.Vertex
