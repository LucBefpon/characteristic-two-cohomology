import CharTwo.SymbolLinear
import CharTwo.Nullcone

/-!
# Dual cotangent coordinates and the polynomial presentation

For every finite-type affine group the cotangent space at the identity is
dual to the primitive distributions. The symmetric algebra on these
coordinates maps onto the associated graded. Injectivity requires
smoothness and is proved separately by lifting jets.
-/

namespace CharTwo.AffineGroup
open Symbol MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

/-- The derivative at the identity as a linear functional on the Lie algebra. -/
def jetCovector : A →ₗ[K] Module.Dual K G.lie :=
  (((Dual.equiv G).toLinearMap.comp G.lie.subtype).dualMap).comp (Module.Dual.eval K A)

@[simp] theorem jetCovector_apply (a : A) (x : G.lie) :
    G.jetCovector a x = x.val.lin a := rfl

theorem jetCovector_scalar (c : K) : G.jetCovector (algebraMap K A c) = 0 := by
  apply LinearMap.ext
  intro v
  change v.val.lin (algebraMap K A c) = 0
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ((mem_lie _).mp v.property).one, smul_zero]

theorem jetCovector_centered (a : A) : G.jetCovector (G.centered a) = G.jetCovector a := by
  rw [centered_apply, map_sub, jetCovector_scalar, sub_zero]

/-- Every functional on the space of linear symbols is a tangent direction. -/
def tangentOfSymbol (f : G.Adic →ₗ[K] K) : G.lie :=
  ⟨Dual.ofLin G (f.comp G.linearSymbol), by
    intro a b
    change f (G.linearSymbol (a*b)) = G.ε a * f (G.linearSymbol b) +
      G.ε b * f (G.linearSymbol a)
    rw [linearSymbol_product, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]⟩

theorem linearSymbol_detect {a b : A} (h : G.jetCovector a = G.jetCovector b) :
    G.linearSymbol a = G.linearSymbol b := by
  let basis := Module.Free.chooseBasis K G.Adic
  apply basis.ext_elem
  intro i
  exact LinearMap.congr_fun h (G.tangentOfSymbol (basis.coord i))

variable [CharP K 2] [Algebra.FiniteType K A]

theorem jetCovector_surjective : Function.Surjective G.jetCovector := by
  let := G.finite_lie
  apply LinearMap.dualMap_injective_iff.mp
  intro f g he
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K G.lie).surjective f
  obtain ⟨y, rfl⟩ := (Module.evalEquiv K G.lie).surjective g
  have hxy : x = y := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    exact LinearMap.congr_fun he a
  rw [hxy]

/-- A representative in the identity ideal for each dual basis coordinate. -/
def coordLift (i : G.Index) : A :=
  G.centered (Classical.choose (G.jetCovector_surjective (G.lieBasis.coord i)))

theorem coordLift_mem (i : G.Index) : G.coordLift i ∈ G.m :=
  G.centered_mem _

theorem coordLift_derivative (i : G.Index) :
    G.jetCovector (G.coordLift i) = G.lieBasis.coord i := by
  rw [coordLift, jetCovector_centered]
  exact Classical.choose_spec (G.jetCovector_surjective _)

theorem coordLift_apply (v : G.lie) (i : G.Index) :
    v.val.lin (G.coordLift i) = G.lieBasis.repr v i :=
  LinearMap.congr_fun (G.coordLift_derivative i) v

private def dualPolynomial {ι W : Type} [Fintype ι] [AddCommGroup W] [Module K W]
    (basis : Module.Basis ι K W) : Module.Dual K W →ₗ[K] MvPolynomial ι K where
  toFun f := ∑ i, X i * C (f (basis i))
  map_add' a b := by simp only [LinearMap.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    change (∑ i, X i * C ((c • a) (basis i))) = c • ∑ i, X i * C (a (basis i))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def, C_eq_algebraMap]
    exact mul_left_comm _ _ _

/-- The universal first-order part of a coordinate function. -/
def linearJet : A →ₗ[K] G.Q := (dualPolynomial G.lieBasis).comp G.jetCovector

theorem linearJet_apply (a : A) : G.linearJet a = G.model.linear (G.jetCovector a) := rfl

theorem linearJet_coordLift (i : G.Index) : G.linearJet (G.coordLift i) = X i := by
  rw [linearJet_apply, coordLift_derivative]
  exact G.model.linear_coord i

theorem linearJet_scalar (c : K) : G.linearJet (algebraMap K A c) = 0 := by
  rw [linearJet_apply, jetCovector_scalar]
  simp [Restricted.linear]

theorem linearJet_one : G.linearJet 1 = 0 := by simpa using G.linearJet_scalar 1

theorem linearJet_centered (a : A) : G.linearJet (G.centered a) = G.linearJet a := by
  rw [centered_apply, map_sub, linearJet_scalar, sub_zero]

theorem linearJet_product (a b : A) :
    G.linearJet (a*b) = G.ε a • G.linearJet b + G.ε b • G.linearJet a := by
  have h : G.jetCovector (a*b) = G.jetCovector (G.ε a • b + G.ε b • a) := by
    apply LinearMap.ext
    intro v
    rw [jetCovector_apply, jetCovector_apply, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    exact v.property a b
  rw [linearJet_apply, h, ← linearJet_apply, map_add, map_smul, map_smul]

/-- Canonical polynomial map into the identity-ideal associated graded. -/
def fromPolynomial : G.Q →ₐ[K] G.Adic :=
  aeval fun i => G.linearSymbol (G.coordLift i)

theorem fromPolynomial_X (i : G.Index) :
    G.fromPolynomial (X i) = G.linearSymbol (G.coordLift i) := aeval_X _ _

theorem fromPolynomial_linear (a : A) : G.fromPolynomial (G.linearJet a) = G.linearSymbol a := by
  let basis := Module.Free.chooseBasis K G.Adic
  apply basis.ext_elem
  intro j
  let f := basis.coord j
  let v := G.tangentOfSymbol f
  change f (G.fromPolynomial (G.linearJet a)) = f (G.linearSymbol a)
  rw [linearJet_apply, Restricted.linear, map_sum, map_sum]
  have he : ∑ i, (G.lieBasis i).val.lin a * G.lieBasis.repr v i = v.val.lin a := by
    have e := congrArg (G.jetCovector a) (G.lieBasis.sum_repr v)
    rw [map_sum] at e
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
    rw [map_smul, jetCovector_apply, smul_eq_mul, mul_comm]
  change _ = v.val.lin a
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, fromPolynomial_X, C_eq_algebraMap, AlgHom.commutes, mul_comm,
    ← Algebra.smul_def, map_smul, smul_eq_mul, ← G.coordLift_apply v i]
  rfl

/-- The algebra is generated by the degree-one symbols even without smoothness. -/
theorem fromPolynomial_surjective : Function.Surjective G.fromPolynomial := by
  have term_surj (q : ℕ) (a : A) (ha : a ∈ G.m ^ q) :
      ∃ p, G.fromPolynomial p = term (adic G.m) q a ha := by
    induction q generalizing a with
    | zero =>
      refine ⟨C (G.ε a), ?_⟩
      rw [C_eq_algebraMap, AlgHom.commutes]
      exact (G.residue_term a).symm
    | succ n ih =>
      have hm : a ∈ G.m ^ n * G.m := by rw [← pow_succ]; exact ha
      suffices ∀ (u : A) (hu : u ∈ G.m ^ n * G.m),
          ∃ p, G.fromPolynomial p = term (adic G.m) (n+1) u (by rw [adic, pow_succ]; exact hu) by
        exact this a hm
      intro u hu
      induction hu using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        obtain ⟨p, hp⟩ := ih x hx
        have hy' : y ∈ G.m ^ 1 := by simpa only [pow_one]
        exact ⟨p * G.linearJet y, by rw [map_mul, hp, G.fromPolynomial_linear,
          G.linearSymbol_mem hy', term_mul]⟩
      | add x hx y hy ix iy =>
        obtain ⟨p, hp⟩ := ix
        obtain ⟨q, hq⟩ := iy
        exact ⟨p+q, by rw [map_add, hp, hq, term_add]⟩
  intro x
  induction x using gr_induction (adic G.m) with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, by rw [map_add, ha, hb]⟩
  | hom n a ha => exact term_surj n a ha

end
end CharTwo.AffineGroup
