import CharTwo.VertexSymmetricUniversal
import CharTwo.LocalBasisChange

/-!
# The polynomial cochain algebra represents linear maps out of the dual

Here coefficients and coordinates are kept separate. In particular the
universal property is verified on arbitrary test algebras and does not
identify polynomial functions with their values on the ground field.
-/

namespace CharTwo
noncomputable section
open MvPolynomial
set_option autoImplicit false

namespace Restricted

variable {K W V ι κ : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] [Fintype ι] [Fintype κ]
    (P : Restricted K W V ι)

/-- The manuscript's inclusion of the dual space as linear functions. -/
def covectors : Module.Dual K W →ₗ[K] MvPolynomial ι K where
  toFun := P.linear
  map_add' a b := by
    simp only [linear, LinearMap.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    change (∑ i, X i * C ((c • a) (P.basis i))) = c • ∑ i, X i * C (a (P.basis i))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, C_eq_algebraMap]
    exact mul_left_comm _ _ _

/-- Actual freeness of the polynomial cochains on the full dual. -/
def symmetric : SymmetricModel K (Module.Dual K W) (MvPolynomial ι K) where
  linear := P.covectors
  universal S _ _ u := by
    classical
    refine ⟨aeval (fun i => u (P.basis.coord i)), ?_, ?_⟩
    · apply P.basis.dualBasis.ext
      intro i
      have h : P.basis.dualBasis i = P.basis.coord i :=
        LinearMap.ext fun x => P.basis.dualBasis_apply i x
      rw [h]
      change aeval _ (P.linear _) = _
      rw [linear_coord, aeval_X]
    · intro f h
      apply MvPolynomial.algHom_ext
      intro i
      have hc : f (P.linear (P.basis.coord i)) = u (P.basis.coord i) :=
        LinearMap.congr_fun h _
      rw [linear_coord] at hc
      rw [aeval_X, hc]

theorem symmetric_linear (ℓ : Module.Dual K W) : P.symmetric.linear ℓ = P.linear ℓ := rfl

theorem symmetric_change (B : Restricted K W V κ) :
    (P.symmetric.change B.symmetric).toAlgHom = P.changeTo B :=
  (P.symmetric.change_unique B.symmetric _ (P.changeTo_linear B)).symm

theorem symmetric_eval (v : W) :
    P.symmetric.lift (Module.Dual.eval K W v) = P.atVector v := by
  apply P.symmetric.hom_ext
  intro ℓ
  rw [SymmetricModel.lift_linear, symmetric_linear, atVector_linear]
  rfl

theorem symmetric_monomial {q : ℕ} {a : ι →₀ ℕ} (ha : Finsupp.degree a = q) (c : K) :
    monomial a c ∈ P.symmetric.part q := by
  induction q generalizing a with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff a).mp ha, monomial_zero', SymmetricModel.part, pow_zero]
    exact Submodule.mem_one.mpr ⟨c,rfl⟩
  | succ q ih =>
    obtain ⟨i,b,rfl,hb⟩ := Local.decompose_degree ha
    have h : X i ∈ P.symmetric.part 1 := by
      rw [← P.linear_coord i]
      exact P.symmetric.linear_mem _
    have hx : monomial (Finsupp.single i 1 + b) c = X i * monomial b c := by
      rw [X, monomial_mul_monomial, one_mul]
    rw [add_comm q 1, hx]
    exact P.symmetric.mul_mem h (ih hb)

theorem symmetric_part (q : ℕ) :
    P.symmetric.part q = homogeneousSubmodule ι K q := by
  apply le_antisymm
  · induction q with
    | zero =>
      rw [SymmetricModel.part, pow_zero]
      exact Submodule.one_le.mpr ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one ι K))
    | succ q ih =>
      rw [SymmetricModel.part_add, SymmetricModel.part_one]
      apply Submodule.mul_le.mpr
      rintro x hx _ ⟨ℓ,rfl⟩
      exact (mem_homogeneousSubmodule _ _).mpr
        (((mem_homogeneousSubmodule _ _).mp (ih hx)).mul (P.linear_hom ℓ))
  · intro x hx
    have hh := Vertex.hom_nat.mpr ((mem_homogeneousSubmodule _ _).mp hx)
    rw [x.as_sum]
    exact Submodule.sum_mem _ fun a ha => P.symmetric_monomial
      (Int.natCast_inj.mp (hh (mem_support_iff.mp ha))) _

end Restricted

namespace AffineGroup

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)

/-- A realization of the symmetric algebra used as the cochain ring. -/
abbrev Cochains (R : Type) [CommRing R] [Algebra K R] :=
  SymmetricModel K (Module.Dual K G.lie) R

/-- Canonical algebra structure on the chosen coordinates. -/
abbrev polynomialModel : G.Cochains G.Q := G.model.symmetric

theorem polynomial_universal (S : Type) [CommRing S] [Algebra K S]
    (u : Module.Dual K G.lie →ₗ[K] S) :
    ∃! f : G.Q →ₐ[K] S, ∀ ℓ : Module.Dual K G.lie, f (G.model.linear ℓ) = u ℓ := by
  exact ⟨G.polynomialModel.lift u, G.polynomialModel.lift_linear u,
    fun _ h => G.polynomialModel.hom_ext fun ℓ =>
      (h ℓ).trans (G.polynomialModel.lift_linear u ℓ).symm⟩

theorem polynomial_part (q : ℕ) :
    G.polynomialModel.part q = homogeneousSubmodule G.Index K q :=
  G.model.symmetric_part q

end AffineGroup
end
end CharTwo
