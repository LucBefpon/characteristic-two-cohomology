import CharTwo.Cohomology
import CharTwo.VertexLaurent

/-!
# The degree-one property of a quadratic differential

The cohomology used throughout is the quotient of the algebra of cycles by
the ideal of boundaries. Homogeneous representatives and primitives are
obtained by projecting ordinary polynomials onto the required degree.
-/

noncomputable section

namespace CharTwo.Vertex

open MvPolynomial

set_option autoImplicit false

variable {ι K : Type} [Field K] {D : Differential K (Poly ι K)}

/-- The only condition on generators needed to make the polynomial
differential homogeneous of degree one. -/
def Quadratic (D : Differential K (Poly ι K)) : Prop :=
  ∀ i : ι, (D.d (X i)).IsHomogeneous 2

theorem Quadratic.monomial (h : Quadratic D) (a : ι →₀ ℕ) (r : K) :
    (D.d (MvPolynomial.monomial a r)).IsHomogeneous (Finsupp.degree a + 1) := by
  induction a using Finsupp.induction₂ with
  | zero =>
    rw [monomial_zero', C_eq_algebraMap, Derivation.map_algebraMap]
    exact isHomogeneous_zero _ _ _
  | add_single i m b _ _ ih =>
    clear * - h i m b ih
    induction m with
    | zero => simpa only [Finsupp.single_zero, add_zero] using ih
    | succ m hm =>
      let a := b + Finsupp.single i m
      have hx : MvPolynomial.monomial (b + Finsupp.single i (m+1)) r =
          MvPolynomial.monomial a r * X i := by
        rw [X, monomial_mul_monomial, mul_one, Finsupp.single_add, ← add_assoc]
      rw [hx, D.product, Finsupp.single_add, ← add_assoc, map_add, Finsupp.degree_single]
      apply IsHomogeneous.add
      · exact (isHomogeneous_monomial r (d := a) rfl).mul (h i)
      · rw [mul_comm]
        exact hm.mul (isHomogeneous_X K i)

theorem Quadratic.graded (h : Quadratic D) {n : ℕ} {x : Poly ι K}
    (hx : x.IsHomogeneous n) : (D.d x).IsHomogeneous (n+1) := by
  have hx' := hom_nat.mpr hx
  rw [x.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro a ha
  have he : Finsupp.degree a = n := Int.natCast_inj.mp (hx' (mem_support_iff.mp ha))
  rw [← he]
  exact h.monomial a _

theorem Quadratic.hom (h : Quadratic D) {q : ℤ} {x : Poly ι K} (hx : Hom q x) :
    Hom (q+1) (D.d x) := by
  by_cases hn : q < 0
  · rw [hx.eq_zero hn, map_zero]
    exact hom_zero _
  rw [show q = (q.toNat : ℤ) by omega] at hx ⊢
  simpa only [Nat.cast_add, Nat.cast_one] using hom_nat.mpr (h.graded (hom_nat.mp hx))

/-- Projection to an integer degree, with negative components equal to zero. -/
def component (q : ℤ) : Poly ι K →ₗ[K] Poly ι K :=
  if q < 0 then 0 else homogeneousComponent q.toNat

@[simp] theorem component_nat (n : ℕ) :
    component (n : ℤ) (K := K) (ι := ι) = homogeneousComponent n := by
  simp [component]

theorem component_hom (q : ℤ) (x : Poly ι K) : Hom q (component q x) := by
  by_cases h : q < 0
  · rw [component, ite_eq_left h, LinearMap.zero_apply]
    exact hom_zero _
  rw [show q = (q.toNat : ℤ) by omega, component_nat]
  exact hom_nat.mpr ((mem_homogeneousSubmodule _ _).mp (homogeneousComponent_mem _ _))

theorem Hom.component_eq {q : ℤ} {x : Poly ι K} (hx : Hom q x) (p : ℤ) :
    component p x = if p = q then x else 0 := by
  by_cases hq : q < 0
  · simp [hx.eq_zero hq]
  by_cases hp : p < 0
  · rw [component, ite_eq_left hp, LinearMap.zero_apply, ite_eq_right (by omega)]
  rw [show q = (q.toNat : ℤ) by omega] at hx ⊢
  rw [show p = (p.toNat : ℤ) by omega, component_nat,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hom_nat.mp hx))]
  simp only [Int.natCast_inj]

@[simp] theorem Hom.component_self {q : ℤ} {x : Poly ι K} (hx : Hom q x) :
    component q x = x := by rw [hx.component_eq, ite_eq_left rfl]

theorem Quadratic.d_component (h : Quadratic D) (q : ℤ) (x : Poly ι K) :
    D.d (component q x) = component (q+1) (D.d x) := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | monomial a r =>
    have hx := hom_nat.mpr (isHomogeneous_monomial (d := a) r rfl)
    rw [hx.component_eq, (h.hom hx).component_eq]
    simp only [add_left_inj]
    split <;> simp

theorem Quadratic.primitive (h : Quadratic D) {q : ℤ} {x : Poly ι K} (hx : Hom q x)
    (hb : ∃ y, D.d y = x) : ∃ y, Hom (q-1) y ∧ D.d y = x := by
  obtain ⟨y,hy⟩ := hb
  refine ⟨component (q-1) y, component_hom _ _, ?_⟩
  rw [h.d_component, sub_add_cancel, hy, hx.component_self]

theorem Hom.constant {x : Poly ι K} (hx : Hom 0 x) : x = C (x.coeff 0) := by
  classical
  refine MvPolynomial.ext _ _ fun a => ?_
  rw [coeff_C]
  split
  · next h => rw [h]
  · next h =>
      by_contra hn
      apply h
      exact ((Finsupp.degree_eq_zero_iff a).mp (Int.natCast_eq_zero.mp (hx hn))).symm

theorem Quadratic.component_cycle (h : Quadratic D) (q : ℤ) (z : D.cycles) :
    component q z.val ∈ D.cycles := by
  change D.d (component q z.val) = 0
  rw [h.d_component, D.d_cycle, map_zero]

theorem Quadratic.sum_cls (h : Quadratic D) (z : D.cycles) :
    ∑ n ∈ Finset.range (z.val.totalDegree + 1),
      D.cls ⟨component (n : ℤ) z.val, h.component_cycle _ z⟩ = D.cls z := by
  rw [← map_sum]
  apply congrArg D.cls
  apply Subtype.ext
  change D.cycles.val (∑ n ∈ Finset.range (z.val.totalDegree+1),
    (⟨component (n : ℤ) z.val, h.component_cycle _ z⟩ : D.cycles)) = z.val
  rw [map_sum]
  simpa only [Subalgebra.val_apply, component_nat] using sum_homogeneousComponent z.val

end CharTwo.Vertex
