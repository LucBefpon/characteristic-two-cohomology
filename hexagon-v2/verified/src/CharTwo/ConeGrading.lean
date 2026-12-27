import CharTwo.CupAction

/-!
# Grading on the reduction of the restricted nullcone

Homogeneous projection preserves the radical of the ideal of equations.
The proof first shows this for the homogeneous ideal, then commutes
projection with iterated squaring. Thus no infinitude hypothesis on the
field is needed. Under injectivity of evaluation the map reflects each
degree, without a separate gradedness assumption on the inverse.
-/
namespace CharTwo
open MvPolynomial Vertex
noncomputable section
set_option autoImplicit false
variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A]

namespace Differential
variable {D : Differential K (MvPolynomial ι K)}

theorem component_equations (h : Quadratic D) {x : MvPolynomial ι K} (hx : x ∈ D.equations)
    (q : ℤ) : component q x ∈ D.equations := by
  rw [equations_variables] at hx
  change x ∈ Submodule.span (MvPolynomial ι K) _ at hx
  have hp : ∀ c : MvPolynomial ι K, component q (c * x) ∈ D.equations := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro c
      induction c using MvPolynomial.induction_on' with
      | add x y hx hy =>
        rw [add_mul, map_add]
        exact D.equations.add_mem hx hy
      | monomial d r =>
        have hc := hom_nat.mpr (isHomogeneous_monomial (d := d) r rfl)
        rw [(hc.mul (hom_nat.mpr (h i))).component_eq]
        split
        · exact D.equations.mul_mem_left _ (Ideal.subset_span ⟨_, rfl⟩)
        · exact D.equations.zero_mem
    | zero => intro c; rw [mul_zero, map_zero]; exact D.equations.zero_mem
    | add x y _ _ hx hy =>
      intro c
      rw [mul_add, map_add]
      exact D.equations.add_mem (hx c) (hy c)
    | smul a x _ hx =>
      intro c
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa only [one_mul] using hp 1

variable [CharP K 2]

theorem component_square (x : MvPolynomial ι K) (q : ℤ) :
    component (q+q) (x ^ 2) = (component q x) ^ 2 := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy =>
    rw [AffineGroup.add_sq K, map_add, hx, hy, map_add, AffineGroup.add_sq K]
  | monomial d r =>
    have h := hom_nat.mpr (isHomogeneous_monomial (d := d) r rfl)
    rw [pow_two, (h.mul h).component_eq, h.component_eq]
    split
    · next he =>
        rw [ite_eq_left (by omega), pow_two]
    · next he =>
        rw [ite_eq_right (by omega), pow_two, zero_mul]

theorem component_square_pow (x : MvPolynomial ι K) (q : ℤ) (n : ℕ) :
    ∃ j, (component q x) ^ (2 ^ n : ℕ) = component j (x ^ (2 ^ n : ℕ)) := by
  induction n with
  | zero => exact ⟨q, by simp⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j+j, by rw [pow_succ, pow_mul, hj, pow_mul, component_square]⟩

theorem component_radical (h : Quadratic D) {x : MvPolynomial ι K}
    (hx : x ∈ D.equations.radical) (q : ℤ) : component q x ∈ D.equations.radical := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨j, hj⟩ := component_square_pow x q n
  refine ⟨2 ^ n, ?_⟩
  rw [hj]
  exact component_equations h (D.equations.pow_mem_of_pow_mem hn (Nat.lt_two_pow_self).le) j

theorem restrict_component (h : Quadratic D) {x y} (he : D.restrict x = D.restrict y) (q : ℤ) :
    D.restrict (component q x) = D.restrict (component q y) := by
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  exact component_radical h (Ideal.Quotient.eq.mp he) q

end Differential

namespace AffineGroup
variable [CharP K 2] [Algebra.FiniteType K A] (G : AffineGroup K A)

theorem evalH_degree_lift {x : G.H} {q : ℕ} (h : G.evalH x ∈ G.coneDegree q) :
    ∃ y ∈ G.Hq q, G.evalH y = G.evalH x := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨z, rfl⟩ := G.cupClass_surjective x
  rw [G.evalH_cupClass] at he ⊢
  let z' : G.polyD.cycles :=
    ⟨component (q : ℤ) z.val, G.model.quadratic.component_cycle _ z⟩
  refine ⟨G.cupClass z', ?_, ?_⟩
  · rw [← G.comparison_mem_iff, G.cupClass_compare]
    refine G.polyD.mem_piece.mpr ⟨z', ?_, rfl⟩
    change component (q : ℤ) z.val ∈ _
    rw [component_nat]
    exact homogeneousComponent_mem _ _
  · rw [G.evalH_cupClass]
    have hc := Differential.restrict_component G.model.quadratic he (q : ℤ)
    rw [(hom_nat.mpr ((mem_homogeneousSubmodule _ _).mp hp)).component_self] at hc
    exact hc.symm.trans he

theorem evalH_graded_iff (hinj : Function.Injective G.evalH) (x : G.H) (q : ℕ) :
    G.evalH x ∈ G.coneDegree q ↔ x ∈ G.Hq q := by
  refine ⟨fun h => ?_, G.evalH_graded⟩
  obtain ⟨y, hy, he⟩ := G.evalH_degree_lift h
  exact hinj he ▸ hy

end AffineGroup
end
end CharTwo
