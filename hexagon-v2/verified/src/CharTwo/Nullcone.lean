import CharTwo.Restricted
import CharTwo.LieFirst

/-! # The reduced restricted nullcone and evaluation on bar cohomology -/
namespace CharTwo
noncomputable section
open MvPolynomial
set_option autoImplicit false

namespace Differential
variable {ι K : Type} [Field K] (D : Differential K (MvPolynomial ι K))

/-- The zero scheme of a polynomial derivation is cut out by its values on
linear coordinates. This is equality of ideals before taking radicals. -/
theorem equations_variables :
    D.equations = Ideal.span (Set.range (fun i : ι => D.d (X i))) := by
  let I := Ideal.span (Set.range (fun i : ι => D.d (X i)))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change D.d x ∈ I
    induction x using MvPolynomial.induction_on with
    | C a => rw [C_eq_algebraMap, Derivation.map_algebraMap]; exact I.zero_mem
    | add a b ha hb => rw [map_add]; exact I.add_mem ha hb
    | mul_X a i ha =>
      rw [D.product]
      exact I.add_mem (I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)) (I.mul_mem_left _ ha)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨X i, rfl⟩

end Differential

namespace Restricted
variable {K W V ι : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] (P : Restricted K W V ι)

def squareMap (x : W) : W := P.proj (P.incl x * P.incl x)

@[simp] theorem incl_squareMap (x : W) : P.incl (P.squareMap x) = P.incl x * P.incl x := by
  obtain ⟨y, hy⟩ := P.square x
  rw [squareMap, ← hy, P.proj_incl]

def atVector (x : W) : MvPolynomial ι K →ₐ[K] K := aeval (P.basis.repr x)

@[simp] theorem atVector_X (x : W) (i : ι) : P.atVector x (X i) = P.basis.repr x i :=
  aeval_X _ _

@[simp] theorem atVector_C (x : W) (a : K) : P.atVector x (C a) = a := aeval_C _ _

variable [Fintype ι]

def linear (f : W →ₗ[K] K) : MvPolynomial ι K := ∑ i, X i * C (f (P.basis i))

@[simp] theorem atVector_linear (f : W →ₗ[K] K) (x : W) : P.atVector x (P.linear f) = f x := by
  simpa only [linear, map_sum, map_mul, atVector_X, atVector_C, map_smul, smul_eq_mul]
    using congrArg f (P.basis.sum_repr x)

@[simp] theorem linear_coord (i : ι) : P.linear (P.basis.coord i) = X i := by
  classical
  simp [linear, Module.Basis.coord_apply, Finsupp.single_apply, apply_ite C]

theorem expand (x : W) : ∑ i, P.basis.repr x i • P.v i = P.incl x := by
  simpa only [v, map_sum, map_smul] using congrArg P.incl (P.basis.sum_repr x)

variable [IsScalarTower K V V] [SMulCommClass K V V]

@[simp] theorem atVector_quad (f : V →ₗ[K] K) (x : W) :
    P.atVector x (P.quad f) = f (P.incl x * P.incl x) := by
  conv_rhs => rw [← P.expand x, Finset.sum_mul_sum]
  simp only [quad, map_sum, map_mul, atVector_X, atVector_C,
    smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [CharP K 2]

/-- The formula of the introduction as a polynomial law over the base field. -/
theorem d_linear (f : W →ₗ[K] K) :
    P.D.d (P.linear f) = P.quad (f.comp P.proj) := by
  change P.der _ = _
  rw [linear, map_sum, ← P.compatible]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.der_mul, P.der_C, mul_zero, zero_add, LinearMap.comp_apply, v, P.proj_incl, mul_comm]

@[simp] theorem atVector_d_linear (f : W →ₗ[K] K) (x : W) :
    P.atVector x (P.D.d (P.linear f)) = f (P.squareMap x) := by
  rw [d_linear, atVector_quad]
  rfl

theorem atVector_equations (x : W) :
    P.D.equations ≤ RingHom.ker (P.atVector x) ↔ P.incl x * P.incl x = 0 := by
  constructor
  · intro h
    rw [← P.incl_squareMap]
    suffices hx : P.squareMap x = 0 by rw [hx, map_zero]
    apply P.basis.ext_elem
    intro i
    rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, ← P.atVector_d_linear]
    exact h (Ideal.subset_span ⟨_, rfl⟩)
  · intro h
    rw [P.D.equations_variables]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change P.atVector x (P.der (X i)) = 0
    rw [P.der_X, P.atVector_quad, h, map_zero]

theorem atVector_cone (x : W) :
    P.D.equations.radical ≤ RingHom.ker (P.atVector x) ↔ P.incl x * P.incl x = 0 := by
  rw [← P.atVector_equations]
  refine ⟨fun h => Ideal.le_radical.trans h, ?_⟩
  rintro h a ⟨n, hn⟩
  have hv : P.atVector x (a ^ n) = 0 := h hn
  rw [map_pow] at hv
  exact IsNilpotent.eq_zero (show IsNilpotent (P.atVector x a) from ⟨n, hv⟩)

end Restricted

namespace AffineGroup
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] (G : AffineGroup K A)

/-- Restricted square in the algebra of distributions. -/
def rsq (v : G.lie) : G.lie := ⟨v.val * v.val, lie_square v.property⟩

theorem generator_rsq (v : G.lie) :
    G.generator (G.rsq v) = G.generator v * G.generator v := by
  let w := G.firstTangent.symm v
  have h : G.firstTangent ⟨w.val * w.val, lie_square w.property⟩ = G.rsq v := by
    have h' : G.firstTangent w = v := G.firstTangent.apply_symm_apply _
    exact (G.firstInclusion.tangent_sq w).trans (congrArg G.rsq h')
  apply Subtype.ext
  exact congrArg (fun x : G.firstGroup.lie => x.val) (G.firstTangent.symm_apply_eq.mpr h.symm)

/-- Concrete coordinates on the Lie algebra, with arbitrary basis. -/
def modelOf {ι : Type} (b : Module.Basis ι K G.lie) : Restricted K G.lie G.Aug ι :=
  ⟨b, G.generator, G.generator_injective, G.generator_square⟩

variable [Algebra.FiniteType K A]

abbrev Index := Fin (Module.finrank K G.lie)

def lieBasis : Module.Basis G.Index K G.lie :=
  let := G.finite_lie
  Module.finBasis K G.lie

/-- Fix coordinates once. Functoriality is formulated for the resulting
pullback maps and does not require a natural choice of bases. -/
def model : Restricted K G.lie G.Aug G.Index := G.modelOf G.lieBasis

abbrev Q := MvPolynomial G.Index K
abbrev polyD : Differential K G.Q := G.model.D
abbrev Cone := G.polyD.Cone

def coneDegree (q : ℕ) : Submodule K G.Cone :=
  (homogeneousSubmodule G.Index K q).map G.polyD.restrict.toLinearMap

theorem model_rsq (v : G.lie) : G.model.squareMap v = G.rsq v := by
  apply G.model.inj
  rw [Restricted.incl_squareMap]
  exact (G.generator_rsq v).symm

theorem polynomial_d (ℓ : G.lie →ₗ[K] K) (v : G.lie) :
    G.model.atVector v (G.polyD.d (G.model.linear ℓ)) = ℓ (G.rsq v) := by
  rw [← G.model_rsq]
  exact G.model.atVector_d_linear ℓ v

theorem cone_equations (x : G.lie) :
    G.polyD.equations.radical ≤ RingHom.ker (G.model.atVector x) ↔ G.rsq x = 0 := by
  rw [Restricted.atVector_cone, ← G.model.incl_squareMap, G.model_rsq]
  exact map_eq_zero_iff G.model.incl G.model.inj

/-- Restriction of a bar class to the reduced restricted nullcone. The
map itself uses the bar diagonal and is defined before any isomorphism. -/
def evalH : G.H →ₐ[K] G.Cone := G.polyD.eval.comp G.model.comparison

theorem evalH_graded {q : ℕ} {x : G.H} (hx : x ∈ G.Hq q) :
    G.evalH x ∈ G.coneDegree q := by
  obtain ⟨z, hz, he⟩ := G.polyD.mem_piece.mp (G.model.comparison_graded hx)
  exact ⟨z.val, hz, congrArg G.polyD.eval he⟩

theorem evalH_cls (z : Bar.cycles K G.Aug) :
    G.evalH (Bar.cls K G.Aug z) = G.polyD.restrict (Bar.diagonal G.model.v z.val) := rfl

theorem evalH_zero_iff (x : G.H) :
    G.evalH x = 0 ↔ IsNilpotent (G.model.comparison x) :=
  G.polyD.eval_eq_zero_iff _

end AffineGroup
end
end CharTwo
