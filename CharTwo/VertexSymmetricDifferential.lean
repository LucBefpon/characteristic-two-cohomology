import CharTwo.VertexSymmetricPolynomial
import CharTwo.LocalEquivalence

/-!
# The restricted differential is intrinsic

The degree-one derivation is uniquely specified by the square formula.
The uniqueness proof on ground-field inputs uses only the separation of
*homogeneous quadratics*, valid even over the two-element field.
-/

namespace CharTwo
noncomputable section
open MvPolynomial
set_option autoImplicit false

namespace Differential
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (D : Differential K R) (e : R ≃ₐ[K] S)

/-- Conjugation of a differential by an algebra equivalence. -/
def alongEquiv : Differential K S where
  d := {
    toLinearMap := e.toLinearMap.comp (D.d.toLinearMap.comp e.symm.toLinearMap)
    map_one_eq_zero' := by
      change e (D.d (e.symm 1)) = 0
      rw [map_one, Derivation.map_one_eq_zero, map_zero]
    leibniz' := by
      intro x y
      change e (D.d (e.symm (x*y))) =
        x * e (D.d (e.symm y)) + y * e (D.d (e.symm x))
      rw [map_mul, D.product, map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply] }
  sq x := by
    change e (D.d (e.symm (e (D.d (e.symm x))))) = 0
    rw [AlgEquiv.symm_apply_apply, D.sq, map_zero]

theorem alongEquiv_d (x : R) : (D.alongEquiv e).d (e x) = e (D.d x) :=
  congrArg (fun y => e (D.d y)) (e.symm_apply_apply x)

end Differential

namespace AffineGroup.Cochains

variable {K A R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (U : G.Cochains R) (V : G.Cochains S)

abbrev fromQ : G.Q ≃ₐ[K] R := G.polynomialModel.change U
abbrev toQ : R ≃ₐ[K] G.Q := U.change G.polynomialModel

theorem toQ_fromQ (x : G.Q) : U.toQ (U.fromQ x) = x := U.fromQ.symm_apply_apply x

theorem fromQ_toQ (x : R) : U.fromQ (U.toQ x) = x := U.fromQ.apply_symm_apply x

theorem fromQ_linear (ℓ : Module.Dual K G.lie) :
    U.fromQ (G.model.linear ℓ) = U.linear ℓ :=
  G.polynomialModel.change_linear U ℓ

theorem toQ_linear (ℓ : Module.Dual K G.lie) :
    U.toQ (U.linear ℓ) = G.model.linear ℓ :=
  U.change_linear G.polynomialModel ℓ

theorem fromQ_mem {q : ℕ} {x : G.Q} :
    U.fromQ x ∈ U.part q ↔ x.IsHomogeneous q := by
  rw [fromQ, SymmetricModel.change_mem, G.polynomial_part, mem_homogeneousSubmodule]

theorem toQ_hom {q : ℕ} {x : R} :
    (U.toQ x).IsHomogeneous q ↔ x ∈ U.part q := by
  rw [← U.fromQ_mem, fromQ_toQ]

/-- The cochain differential in this realization. -/
def D : Differential K R := G.polyD.alongEquiv U.fromQ

theorem D_apply (x : R) : U.D.d x = U.fromQ (G.polyD.d (U.toQ x)) := rfl

theorem D_fromQ (x : G.Q) : U.D.d (U.fromQ x) = U.fromQ (G.polyD.d x) :=
  G.polyD.alongEquiv_d _ _

theorem toQ_D (x : R) : U.toQ (U.D.d x) = G.polyD.d (U.toQ x) :=
  U.toQ_fromQ _

theorem D_part {q : ℕ} {x : R} (hx : x ∈ U.part q) :
    U.D.d x ∈ U.part (q+1) := by
  rw [← U.toQ_hom, toQ_D]
  exact Local.derivation_homogeneous _ 1 G.model.quadratic (U.toQ_hom.mpr hx)

theorem D_change (x : R) : V.D.d (U.change V x) = U.change V (U.D.d x) := by
  rw [D_apply, D_apply, fromQ, fromQ, toQ, toQ, SymmetricModel.change_change,
    SymmetricModel.change_change]

def chain : Local.ChainEquiv G.polyD U.D := ⟨U.fromQ,U.D_fromQ⟩

def changeChain : Local.ChainEquiv U.D V.D := ⟨U.change V,U.D_change V⟩

/-- Evaluation of polynomials at an actual Lie vector. -/
def atLie (v : G.lie) : R →ₐ[K] K := U.lift (Module.Dual.eval K G.lie v)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem atLie_linear (v : G.lie) (ℓ : Module.Dual K G.lie) :
    U.atLie v (U.linear ℓ) = ℓ v := U.lift_linear _ _

theorem atLie_apply (v : G.lie) (x : R) :
    U.atLie v x = G.model.atVector v (U.toQ x) := by
  have h : U.atLie v = (G.model.atVector v).comp U.toQ.toAlgHom := by
    apply U.hom_ext
    intro ℓ
    rw [atLie_linear, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toQ_linear,
      Restricted.atVector_linear]
  exact DFunLike.congr_fun h x

/-- The square formula for all covectors, in every symmetric algebra. -/
theorem D_linear (v : G.lie) (ℓ : Module.Dual K G.lie) :
    U.atLie v (U.D.d (U.linear ℓ)) = ℓ (G.rsq v) := by
  rw [atLie_apply, toQ_D, toQ_linear, G.polynomial_d]

/-- Uniqueness from the manuscript formula and the degree condition.
No nilpotence or square-zero assumption on the competing derivation is needed. -/
theorem D_unique (δ : Derivation K R R)
    (hdeg : ∀ ℓ, δ (U.linear ℓ) ∈ U.part 2)
    (hsq : ∀ v ℓ, U.atLie v (δ (U.linear ℓ)) = ℓ (G.rsq v)) :
    δ = U.D.d := by
  apply U.deriv_ext
  intro ℓ
  apply U.toQ.injective
  apply G.model.vector_ext (le_refl 2) (U.toQ_hom.mpr (hdeg ℓ))
    (U.toQ_hom.mpr (U.D_part (U.linear_mem ℓ)))
  intro v
  rw [← U.atLie_apply, ← U.atLie_apply, hsq, D_linear]

theorem D_existsUnique : ∃! δ : Derivation K R R,
    (∀ q, ∀ x ∈ U.part q, δ x ∈ U.part (q+1)) ∧
    ∀ v ℓ, U.atLie v (δ (U.linear ℓ)) = ℓ (G.rsq v) :=
  ⟨U.D.d, ⟨fun _ _ hx => U.D_part hx, U.D_linear⟩,
    fun δ h => U.D_unique δ (fun ℓ => h.1 1 _ (U.linear_mem ℓ)) h.2⟩

/-- The differential constructed from any independently chosen basis equals
the uniquely specified derivation on its symmetric algebra. -/
theorem basis_d {ι : Type} [Fintype ι] (b : Module.Basis ι K G.lie) :
    (G.modelOf b).D.d = (D (G := G) (G.modelOf b).symmetric).d := by
  let P := G.modelOf b
  apply D_unique (G := G)
  · intro ℓ
    rw [Restricted.symmetric_part, mem_homogeneousSubmodule]
    exact Local.derivation_homogeneous _ 1 P.quadratic (P.linear_hom ℓ)
  · intro v ℓ
    rw [atLie, Restricted.symmetric_eval, Restricted.symmetric_linear, Restricted.atVector_d_linear]
    apply congrArg ℓ
    apply P.inj
    rw [Restricted.incl_squareMap]
    exact (G.generator_rsq v).symm

end AffineGroup.Cochains
end
end CharTwo
