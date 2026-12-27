import CharTwo.LocalFirst
import CharTwo.LocalPolynomialH

/-!
# Identification of the second page

Assume the z components of the quadratic part, restricted to v = 0,
are precisely the cochain differential on the quotient. On the first
page the only other variables are uᵢ². Their differential vanishes,
so the second page is a polynomial algebra over the quotient
cohomology algebra.
-/

namespace CharTwo.Local.Pairs
noncomputable section
open MvPolynomial

variable {I J K : Type} [Field K] [CharP K 2]
    {P : Split (Slots I J) K} {D : Differential K (Q J K)}

/-- The coordinate equations of the split linear part and the quotient
of the restricted quadratic part. -/
structure Model (P : Split (Slots I J) K) (D : Differential K (Q J K)) : Prop extends Paired P where
  quotient : ∀ j, restrict (P.d₁ (X (z j))) = C (D.d (X j))

namespace Model
variable (M : Model P D)
include M

omit [CharP K 2] in
theorem restrict_z_d (q : Q J K) : restrict (P.d₁ (rename z q)) = C (D.d q) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [rename_C, C_eq_algebraMap, C_eq_algebraMap K J, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, M.quotient, hp, restrict_z, restrict_rename, D.product, map_add, map_mul, map_mul]

variable [Finite I]

theorem first_C (q : Q J K) :
    P.induced.d (M.firstEquiv (C q)) = M.firstEquiv (C (D.d q)) := by
  rw [Paired.firstEquiv_apply, Paired.firstEquiv_apply, P.induced_cls, M.first_class_iff,
    P.onCycles_val, Paired.cycleMap_val, Paired.cycleMap_val, embed_C, embed_C,
    M.restrict_z_d, restrict_rename]

theorem first_X (i : I) : P.induced.d (M.firstEquiv (X i)) = 0 := by
  rw [Paired.firstEquiv_apply, P.induced_cls]
  have he : P.onCycles (M.cycleMap (X i)) = 0 := by
    apply Subtype.ext
    rw [P.onCycles_val, Paired.cycleMap_val, embed_X]
    exact P.second.sq_cycle _
  rw [he, map_zero]

theorem first_chain (p : Rep I J K) :
    P.induced.d (M.firstEquiv p) = M.firstEquiv ((Polynomial.extension I D).d p) := by
  induction p using MvPolynomial.induction_on with
  | C q => rw [M.first_C, Polynomial.extension_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, Differential.product, hp, M.first_X, Differential.product,
      Polynomial.extension_X, map_add, map_mul, map_mul, map_zero]

/-- First-page identification with the induced derivation. -/
def chain : ChainEquiv (Polynomial.extension I D) P.induced :=
  ⟨M.firstEquiv, M.first_chain⟩

/-- The isomorphism of algebras of the second page. -/
def equiv : P.E₂ ≃ₐ[K] MvPolynomial I D.H :=
  M.chain.symm.cohomology.trans (Polynomial.cohomEquiv I D)

theorem domain [IsDomain D.H] : IsDomain P.E₂ :=
  M.equiv.injective.isDomain _

theorem dim_eq : ringKrullDim P.E₂ = ringKrullDim (MvPolynomial I D.H) :=
  ringKrullDim_eq_of_ringEquiv M.equiv.toRingEquiv

/-- A cycle upstairs gives an ordinary polynomial with cycle coefficients. -/
def representative (x : Q (Slots I J) K) (hx : P.Closed x) : (Polynomial.extension I D).cycles :=
  M.chain.symm.mapCycles (P.rep x hx)

theorem representative_restrict (x : Q (Slots I J) K) (hx : P.Closed x) :
    double I (Q J K) (M.representative x hx).val = restrict x := by
  rw [← M.detect_firstMap]
  change M.detect (M.firstEquiv (M.firstEquiv.symm (P.cls₁ ⟨x,hx.1⟩))) = _
  rw [AlgEquiv.apply_symm_apply, Paired.detect_cls]

theorem equiv_coeff (x : Q (Slots I J) K) (hx : P.Closed x) (a : I →₀ ℕ) :
    (M.equiv (P.label x hx)).coeff a =
      D.cls (Polynomial.coefficientCycle I D (M.representative x hx) a) :=
  Polynomial.cohomEquiv_coeff I D _ a

end Model
end
end CharTwo.Local.Pairs
