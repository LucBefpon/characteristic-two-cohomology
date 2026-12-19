import CharTwo.BarJacobsonBasic

/-!
# Degree by successive splittings

For commuting square-zero partial derivatives dual to elements of a field,
admitting one more variable doubles the common kernel over the constant field.
This works without an a priori finite extension or any perfectness assumption.
-/

namespace CharTwo.Jacobson

noncomputable section
set_option autoImplicit false

variable {ι : Type*} {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- A system of normalized commuting, square-zero derivations whose constants
are precisely the given ground field. -/
structure Partials (E : Type*) [Field E] [Algebra E F] (d : ι → F →+ F)
    (x : ι → F) : Prop where
  deriv : ∀ i, Leibniz (d i)
  base : ∀ z, z ∈ Set.range (algebraMap E F) ↔ ∀ i, d i z = 0
  self : ∀ i, d i (x i) = 1
  other : ∀ i j, i ≠ j → d i (x j) = 0
  square : ∀ i z, d i (d i z) = 0
  commute : ∀ i j z, d i (d j z) = d j (d i z)

namespace Partials

variable {d : ι → F →+ F} {x : ι → F} (p : Partials E d x)

/-- Only the variables indexed by `s` may have nonzero partial derivative. -/
def space (s : Finset ι) : Submodule E F where
  carrier := {z | ∀ i, i ∉ s → d i z = 0}
  zero_mem' := by intro i _; exact map_zero _
  add_mem' := by
    intro z w hz hw i hi
    rw [map_add, hz i hi, hw i hi, add_zero]
  smul_mem' := by
    intro c z hz i hi
    rw [Algebra.smul_def, p.deriv i, hz i hi,
      (p.base _).mp (Set.mem_range_self c) i, mul_zero, mul_zero, add_zero]

/-- The initial common kernel is the field of constants. -/
def baseEquiv : E ≃ₗ[E] p.space ∅ :=
  LinearEquiv.ofBijective
    ((Algebra.linearMap E F).codRestrict (p.space ∅) (fun c i _ =>
      (p.base _).mp (Set.mem_range_self c) i)) (by
        constructor
        · intro a b h
          exact (algebraMap E F).injective (congrArg Subtype.val h)
        · intro z
          obtain ⟨a, ha⟩ := (p.base z.val).mpr (fun i => z.property i (Finset.notMem_empty i))
          exact ⟨a, Subtype.ext ha⟩)

theorem space_univ [Fintype ι] : p.space Finset.univ = ⊤ := by
  apply top_unique
  intro z _
  exact fun i hi => (hi (Finset.mem_univ i)).elim

variable [DecidableEq ι]

theorem step_mem (s : Finset ι) (i : ι) (a b : p.space s) :
    a.val + x i * b.val ∈ p.space (insert i s) := by
  intro j hj
  obtain ⟨hne, hjs⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
  rw [map_add, p.deriv j, a.property j hjs, b.property j hjs, p.other j i hne]
  simp

/-- The two terms of the expansion with respect to the variable `x i`. -/
def stepMap (s : Finset ι) (i : ι) :
    p.space s × p.space s →ₗ[E] p.space (insert i s) where
  toFun v := ⟨v.1.val + x i * v.2.val, p.step_mem s i _ _⟩
  map_add' := by
    intro v w
    apply Subtype.ext
    change (v.1.val + w.1.val) + x i * (v.2.val + w.2.val) =
      (v.1.val + x i * v.2.val) + (w.1.val + x i * w.2.val)
    ring
  map_smul' := by
    intro c v
    apply Subtype.ext
    change c • (v.1.val) + x i * (c • (v.2.val)) = c • (v.1.val + x i * v.2.val)
    simp only [Algebra.smul_def]
    ring

theorem stepMap_injective (s : Finset ι) (i : ι) (hi : i ∉ s) :
    Function.Injective (p.stepMap s i) := by
  intro v w heq
  have h : v.1.val + x i * v.2.val = w.1.val + x i * w.2.val := congrArg Subtype.val heq
  have h' := congrArg (d i) h
  rw [map_add, map_add, p.deriv i, p.deriv i, v.1.property i hi, v.2.property i hi,
    w.1.property i hi, w.2.property i hi, p.self] at h'
  simp only [zero_add, mul_zero, mul_one] at h'
  rw [h'] at h
  exact Prod.ext (Subtype.ext (add_right_cancel h)) (Subtype.ext h')

theorem derivative_mem (s : Finset ι) (i : ι) (z : p.space (insert i s)) :
    d i z.val ∈ p.space s := by
  intro j hj
  by_cases h : j = i
  · subst j
    exact p.square i _
  · rw [p.commute, z.property j (mt Finset.mem_insert.mp (not_or.mpr ⟨h, hj⟩)), map_zero]

variable [CharP F 2]

theorem remainder_mem (s : Finset ι) (i : ι) (z : p.space (insert i s)) :
    z.val + x i * d i z.val ∈ p.space s := by
  intro j hj
  have h := p.derivative_mem s i z j hj
  rw [map_add, p.deriv j, h, mul_zero, zero_add]
  by_cases he : j = i
  · subst j
    rw [p.self, mul_one, CharTwo.add_self_eq_zero]
  · rw [p.other j i he, mul_zero, add_zero]
    exact z.property j (mt Finset.mem_insert.mp (not_or.mpr ⟨he, hj⟩))

theorem stepMap_surjective (s : Finset ι) (i : ι) :
    Function.Surjective (p.stepMap s i) := by
  intro z
  refine ⟨(⟨_, p.remainder_mem s i z⟩, ⟨_, p.derivative_mem s i z⟩), ?_⟩
  apply Subtype.ext
  change (z.val + x i * d i z.val) + x i * d i z.val = z.val
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

def splitEquiv (s : Finset ι) (i : ι) (hi : i ∉ s) :
    (p.space s × p.space s) ≃ₗ[E] p.space (insert i s) :=
  LinearEquiv.ofBijective (p.stepMap s i) ⟨p.stepMap_injective s i hi, p.stepMap_surjective s i⟩

theorem size (s : Finset ι) :
    Module.Finite E (p.space s) ∧ Module.finrank E (p.space s) = 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Module.Finite.of_surjective p.baseEquiv.toLinearMap p.baseEquiv.surjective, ?_⟩
    rw [← p.baseEquiv.finrank_eq, Module.finrank_self, Finset.card_empty, pow_zero]
  | @insert i s hi ih =>
    obtain ⟨hfin, hr⟩ := ih
    let e := p.splitEquiv s i hi
    refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
    rw [← e.finrank_eq, Module.finrank_prod, hr, Finset.card_insert_of_notMem hi, pow_succ, mul_two]

include p in
theorem degree [Fintype ι] :
    Module.Finite E F ∧ Module.finrank E F = 2 ^ Fintype.card ι := by
  obtain ⟨hfin, hr⟩ := p.size Finset.univ
  let e : p.space Finset.univ ≃ₗ[E] F := LinearEquiv.ofTop _ p.space_univ
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  rw [← e.finrank_eq, hr, Finset.card_univ]

end Partials

end

end CharTwo.Jacobson
