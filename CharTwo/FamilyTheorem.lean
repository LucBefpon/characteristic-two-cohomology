import CharTwo.FamilyLocalization

/-!
# Strictness and the relative comparison

The comparison uses the actual extended Rees subalgebras, the fixed
representative filtration and the canonical map after base change.
Theorem A supplies the symbol isomorphism. All the assertions below
hold for every characteristic-two field. The parameter algebra may
live in a separate universe.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Family Symbol Frontier.Tate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]


variable {G : AffineGroup K A} [Algebra.FiniteType K A]

namespace Reductive
variable (h : G.Reductive)

universe v

section Origin
local instance : Algebra (Polynomial K) K := point (0 : K)

structure OriginAt : Prop where
  polynomial : ∀ x, G.polyD.d (h.adicAtZero x) = h.adicAtZero ((G.relativeComplex.change K).d x)
  lift : Function.Surjective (G.relativeComplex.includeCycle K)
  evaluation : ∀ (a : K) (x : G.tateRees),
    h.tateAtZero (a ⊗ₜ[Polynomial K] x) = a • h.specialTate x
  formula : ∀ (y : (G.relativeComplex.change K).cycles),
    G.extComparison (h.relativeAtZero ((G.relativeComplex.change K).cls y)) =
      G.polyD.cls (h.polynomialCycle y)
  initial : ∀ (q : ℕ) (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
    G.extComparison (h.specialTate (liftTerm K G.F q (Symbol.cls G.σ.toRingHom a) (cls_mem_F ha))) =
      G.polyD.cls (G.initialCycle h.smooth a ha)

theorem originAt : h.OriginAt :=
  ⟨h.adicAtZero_chain,h.origin_onto_cycles,h.tateAtZero_tmul,h.relativeAtZero_formula,
    fun _ => h.specialTate_formula⟩

end Origin

structure OpenAt (C : Type v) [CommRing C] [Algebra K C] [Algebra (Polynomial K) C]
    [IsScalarTower K (Polynomial K) C] (u : IsUnit (algebraMap (Polynomial K) C Polynomial.X)) : Prop where
  cochains : ∀ y : C ⊗[K] A, algebraMap (Polynomial K) C Polynomial.X •
      (G.relativeComplex.change C).d (G.puncturedAdic C u y) =
    G.puncturedAdic C u (y + Algebra.TensorProduct.map (AlgHom.id C C) G.σ y)
  constant : ∀ (c : C) (a : fixedRing G.σ.toRingHom),
    h.puncturedHomology C u (c ⊗ₜ[K] Symbol.cls G.σ.toRingHom a) =
      c • (G.relativeComplex.change C).cls (G.relativeComplex.includeCycle C (G.relativeCycle a))

theorem openAt (C : Type v) [CommRing C] [Algebra K C] [Algebra (Polynomial K) C]
    [IsScalarTower K (Polynomial K) C] (u : IsUnit (algebraMap (Polynomial K) C Polynomial.X)) :
    h.OpenAt C u :=
  ⟨G.puncturedAdic_transfer C u,h.puncturedHomology_class C u⟩

local instance : CommRing G.relativeComplex.H := relativeRing G.relativeComplex
local instance : CommRing (LaurentPolynomial G.T) := polynomialRing G.T

structure RelativeAt : Prop where
  differential : ∀ x i, (G.relativeComplex.d x).val.coeff i =
    x.val.coeff (i+1) + G.σ (x.val.coeff (i+1))
  product : ∀ x y, G.relativeComplex.d (x*y) =
    x*G.relativeComplex.d y + y*G.relativeComplex.d x +
    t K (adic G.m)*G.relativeComplex.d x*G.relativeComplex.d y
  squareZero : ∀ x, G.relativeComplex.d (G.relativeComplex.d x) = 0
  strict : ∀ q : ℕ, Set.range (fun x => x + G.σ x) ∩ (↑(G.m ^ (q+1)) : Set A) =
      (fun x => x + G.σ x) '' (↑(G.m ^ q) : Set A)
  saturated : ∀ n : ℕ, ∀ a : G.adicRees,
    (∃ b, G.relativeComplex.d b = t K (adic G.m) ^ n * a) ↔ ∃ b, G.relativeComplex.d b = a
  lift : ∀ (q : ℕ) (p : G.Q), p.IsHomogeneous q → G.polyD.d p = 0 →
    ∃ (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q), G.initial h.smooth a.val ha = p
  embedding : Function.Injective h.localizationMap
  image : Set.range h.localizationMap = (Rees K G.F : Set (LaurentPolynomial G.T))
  coefficients : ∀ (z : G.relativeComplex.cycles) (i : ℤ),
    (h.localizationMap (G.relativeComplex.cls z)).coeff i =
      Symbol.cls G.σ.toRingHom (G.cycleCoefficient z i)
  away :
    letI : Algebra G.relativeComplex.H (LaurentPolynomial G.T) := RingHom.toAlgebra'
      (R := G.relativeComplex.H) (S := LaurentPolynomial G.T) h.localizationMap
        (fun x y => mul_comm (h.localizationMap x) y)
    IsLocalization.Away (algebraMap (Polynomial K) G.relativeComplex.H Polynomial.X)
      (LaurentPolynomial G.T)
  finite : Algebra.FiniteType K G.tateRees
  freeAdic : Module.Free (Polynomial K) G.adicRees
  freeTate : Module.Free (Polynomial K) G.tateRees
  freeH : Module.Free (Polynomial K) G.relativeComplex.H
  baseChange : ∀ (C : Type v) [CommRing C] [Algebra (Polynomial K) C],
    Function.Bijective (G.relativeComplex.canonical C)
  zeroFiber : h.OriginAt
  punctured : ∀ (C : Type v) [CommRing C] [Algebra K C] [Algebra (Polynomial K) C]
    [IsScalarTower K (Polynomial K) C] (u : IsUnit (algebraMap (Polynomial K) C Polynomial.X)),
    h.OpenAt C u

theorem relativeAt : h.RelativeAt where
  differential := G.relative_coeff
  product x y := by
    rw [← Family.parameter_X]
    exact G.relativeComplex.product x y
  squareZero := G.relativeComplex.sq
  strict := h.strict_transfer
  saturated := h.relative_saturated
  lift _ _ := h.lift_polynomial
  embedding := h.localizationMap_injective
  image := h.localizationMap_range
  coefficients := h.localizationMap_cls
  away := h.localizationMap_away
  finite := finite_tateRees
  freeAdic := h.adic_free
  freeTate := h.tate_free
  freeH := h.homology_free
  baseChange := h.arbitrary_base_change
  zeroFiber := h.originAt
  punctured := h.openAt

end Reductive
end
end CharTwo.AffineGroup

namespace CharTwo

/-- The relative theorem of the manuscript over arbitrary fields of characteristic two. -/
theorem relativeTheorem (K : Type) [Field K] [CharP K 2]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive) : h.RelativeAt :=
  h.relativeAt

end CharTwo

#print axioms CharTwo.relativeTheorem
#print axioms CharTwo.AffineGroup.Reductive.localizationMap_unique
#print axioms CharTwo.AffineGroup.Reductive.relative_square
#print axioms CharTwo.AffineGroup.Reductive.arbitrary_base_change
#print axioms CharTwo.AffineGroup.Reductive.puncturedHomology_class
#print axioms CharTwo.AffineGroup.Reductive.relativeAtZero_formula
