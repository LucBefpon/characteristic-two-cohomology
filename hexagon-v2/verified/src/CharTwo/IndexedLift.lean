import CharTwo.Increasing

/-! # Multiplicative families on direct sums and increasing filtrations -/
namespace CharTwo
noncomputable section
set_option autoImplicit false
variable {K B C ι : Type} [Field K] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [AddCommMonoid ι]

namespace IndexedAlgebra
variable (E : IndexedAlgebra K B ι) (f : ∀ i, E.space i →ₗ[K] C)

theorem component_zero {a : E.sums} {i : ι} (hi : i ∉ a.val.coeff.support) :
    E.component i a = 0 := Subtype.ext (Finsupp.notMem_support_iff.mp hi)

theorem sum_on {a : E.sums} {S : Finset ι} (h : a.val.coeff.support ⊆ S) :
    ∑ i ∈ a.val.coeff.support, f i (E.component i a) = ∑ i ∈ S, f i (E.component i a) :=
  Finset.sum_subset h fun i _ hn => by rw [E.component_zero hn, map_zero]

/-- Linear extension of a family of maps from the summands. -/
def extend : E.sums →ₗ[K] C where
  toFun a := ∑ i ∈ a.val.coeff.support, f i (E.component i a)
  map_add' a b := by
    classical
    have h : (a+b).val.coeff.support ⊆ a.val.coeff.support ∪ b.val.coeff.support := by
      change (a.val+b.val).coeff.support ⊆ _
      rw [AddMonoidAlgebra.coeff_add]
      exact Finsupp.support_add
    rw [E.sum_on f h, E.sum_on f (a := a) (Finset.subset_union_left (s₂ := b.val.coeff.support)),
      E.sum_on f (a := b) (Finset.subset_union_right (s₁ := a.val.coeff.support))]
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c a := by
    have h : (c • a).val.coeff.support ⊆ a.val.coeff.support := by
      change (c • a.val).coeff.support ⊆ _
      rw [AddMonoidAlgebra.coeff_smul]
      exact Finsupp.support_smul
    rw [E.sum_on f h, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, map_smul]

theorem extend_incl (i : ι) (x : E.space i) : E.extend f (E.incl i x) = f i x := by
  classical
  change ∑ j ∈ (E.incl i x).val.coeff.support, f j (E.component j (E.incl i x)) = _
  rw [Finset.sum_eq_single i, component_incl]
  · exact fun j _ h => by rw [E.component_other h, map_zero]
  · intro h
    rw [E.component_zero h, map_zero]

/-- The algebra map from a unital multiplicative family. -/
def lift (one : f 0 ⟨1, E.one⟩ = 1)
    (mul : ∀ i j (x : E.space i) (y : E.space j),
      f (i+j) ⟨x.val*y.val, E.mul x.property y.property⟩ = f i x * f j y) :
    E.sums →ₐ[K] C :=
  AlgHom.ofLinearMap (E.extend f)
    (by rw [← E.incl_unit, E.extend_incl, one]) (by
      intro a b
      induction a using E.induction with
      | zero => rw [zero_mul, map_zero, zero_mul]
      | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
      | hom i x =>
        induction b using E.induction with
        | zero => rw [mul_zero, map_zero, mul_zero]
        | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
        | hom j y => rw [incl_mul, extend_incl, extend_incl, extend_incl, mul])

theorem lift_incl (one mul) (i : ι) (x : E.space i) :
    E.lift f one mul (E.incl i x) = f i x := E.extend_incl _ _ _

end IndexedAlgebra

namespace Increasing
variable (J : Increasing K B) (f : ∀ i, J.space i →ₗ[K] C)
  (one : f 0 ⟨1, J.one⟩ = 1)
  (mul : ∀ i j (x : J.space i) (y : J.space j),
    f (i+j) ⟨x.val*y.val, J.mul x.property y.property⟩ = f i x * f j y)
  (prev : ∀ i (x : J.space i), x.val ∈ J.space (i-1) → f i x = 0)

/-- A multiplicative family which vanishes one step down descends through
the shift ideal. -/
def descend : J.Gr →ₐ[K] C :=
  Ideal.Quotient.liftₐ J.shift (J.toIndexedAlgebra.lift f one mul) (by
    intro a ha
    change ∑ i ∈ a.val.coeff.support, f i (J.toIndexedAlgebra.component i a) = _
    exact Finset.sum_eq_zero fun i _ => prev i _ (ha i))

theorem descend_term (i : ℤ) (x : J.space i) :
    J.descend f one mul prev (J.term i x) = f i x :=
  J.toIndexedAlgebra.extend_incl _ _ _

theorem component_mem (m : ℤ) (z : J.Gr) : J.component m z ∈ J.grade m := by
  obtain ⟨a,rfl⟩ := J.proj_surjective z
  exact ⟨J.toIndexedAlgebra.component m a,rfl⟩

theorem mem_grade_iff {m : ℤ} {z : J.Gr} : z ∈ J.grade m ↔ J.component m z = z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact J.component_term m x
  · intro h
    exact h ▸ J.component_mem m z

end Increasing
end
end CharTwo
