import CharTwo.IndexedAlgebra

/-! # Associated graded algebra for an increasing integer filtration -/
namespace CharTwo
noncomputable section
set_option autoImplicit false

structure Increasing (K B : Type) [Field K] [CommRing B] [Algebra K B]
    extends IndexedAlgebra K B ℤ where
  mono : Monotone space
  exhaustive : ∀ x : B, ∃ m, x ∈ space m

namespace Increasing
variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (J : Increasing K B)

abbrev rees := J.toIndexedAlgebra.sums

/-- At height m quotient by the classes of height at most m-1. -/
def shift : Ideal J.rees where
  carrier := {a | ∀ i : ℤ, a.val.coeff i ∈ J.space (i-1)}
  zero_mem' i := (J.space (i-1)).zero_mem
  add_mem' {x y} hx hy i := by
    change (x.val+y.val).coeff i ∈ _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (J.space _).add_mem (hx i) (hy i)
  smul_mem' a x hx i := by
    change (a.val*x.val).coeff i ∈ _
    apply IndexedAlgebra.mul_mem J.space (fun j => J.space (j-1)) (fun j => J.space (j-1))
        _ a.property hx i
    intro j k b c hb hc
    rw [add_sub_assoc]
    exact J.mul hb hc

abbrev Gr := J.rees ⧸ J.shift

def proj : J.rees →ₐ[K] J.Gr := Ideal.Quotient.mkₐ K J.shift

theorem proj_surjective : Function.Surjective J.proj := Ideal.Quotient.mkₐ_surjective _ _

def term (m : ℤ) : J.space m →ₗ[K] J.Gr :=
  J.proj.toLinearMap.comp (J.toIndexedAlgebra.incl m)

def grade (m : ℤ) : Submodule K J.Gr := LinearMap.range (J.term m)

theorem term_zero_iff {m : ℤ} (x : J.space m) :
    J.term m x = 0 ↔ x.val ∈ J.space (m-1) := by
  change J.proj (J.toIndexedAlgebra.incl m x) = 0 ↔ _
  rw [proj, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  change (∀ i, (AddMonoidAlgebra.single m x.val).coeff i ∈ J.space (i-1)) ↔ _
  rw [AddMonoidAlgebra.coeff_single]
  refine ⟨fun h => by simpa only [Finsupp.single_eq_same] using h m, fun h i => ?_⟩
  by_cases he : i = m
  · subst i; rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne he]; exact (J.space _).zero_mem

theorem term_eq_iff {m : ℤ} (x y : J.space m) :
    J.term m x = J.term m y ↔ x.val - y.val ∈ J.space (m-1) := by
  rw [← sub_eq_zero, ← map_sub, term_zero_iff]
  rfl

theorem term_mul {m n : ℤ} (x : J.space m) (y : J.space n) :
    J.term m x * J.term n y = J.term (m+n) ⟨x.val*y.val, J.mul x.property y.property⟩ := by
  exact (map_mul J.proj _ _).symm.trans (congrArg J.proj (J.toIndexedAlgebra.incl_mul x y))

theorem term_one : J.term 0 ⟨1, J.one⟩ = 1 :=
  (congrArg J.proj J.toIndexedAlgebra.incl_unit).trans (map_one _)

@[elab_as_elim] theorem induction {P : J.Gr → Prop} (a : J.Gr)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) (hom : ∀ i x, P (J.term i x)) : P a := by
  obtain ⟨b, rfl⟩ := J.proj_surjective a
  induction b using J.toIndexedAlgebra.induction with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | hom i x => exact hom i x

/-- The projection singles out a height of the associated graded algebra. -/
def component (m : ℤ) : J.Gr →ₗ[K] J.Gr :=
  Submodule.liftQ (J.shift.restrictScalars K)
    ((J.term m).comp (J.toIndexedAlgebra.component m)) (by
      intro a ha
      exact (J.term_zero_iff (J.toIndexedAlgebra.component m a)).mpr (ha m))

theorem component_term (m : ℤ) (x : J.space m) : J.component m (J.term m x) = J.term m x := by
  change J.term m (J.toIndexedAlgebra.component m (J.toIndexedAlgebra.incl m x)) = _
  rw [IndexedAlgebra.component_incl]

theorem component_other {m n : ℤ} (h : m ≠ n) (x : J.space n) :
    J.component m (J.term n x) = 0 := by
  change J.term m (J.toIndexedAlgebra.component m (J.toIndexedAlgebra.incl n x)) = _
  rw [IndexedAlgebra.component_other _ h, map_zero]

theorem component_ext {x y : J.Gr} (h : ∀ i, J.component i x = J.component i y) : x = y := by
  obtain ⟨a, ha⟩ := J.proj_surjective (x-y)
  apply sub_eq_zero.mp
  rw [← ha]
  change Ideal.Quotient.mk J.shift a = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro i
  have hz : J.component i (J.proj a) = 0 := by rw [ha, map_sub, h i, sub_self]
  exact (J.term_zero_iff (J.toIndexedAlgebra.component i a)).mp hz

end Increasing
end
end CharTwo
