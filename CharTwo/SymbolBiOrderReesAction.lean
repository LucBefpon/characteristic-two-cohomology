import CharTwo.SymbolBiOrderParameter
import CharTwo.FamilyFlat
import CharTwo.ComparisonActions

/-!
# The conjugation action on both extended Rees algebras

The adic complex is equivariant, the polynomial parameter is fixed and
the action on the Tate family factors through relative Frobenius.
-/

noncomputable section
namespace CharTwo.AffineGroup
open Family Symbol
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A) (s : G.Smooth)

include s in
theorem adicComponentStable :
    (filtration K (adic G.m)).toIndexedAlgebra.ComponentStable G.conjugation :=
  fun i _ hx u => G.conjugation_filtered s (q := (-i).toNat) hx u

include s in
theorem tateComponentStable :
    (filtration K G.F).toIndexedAlgebra.ComponentStable G.tateAction :=
  fun i _ hx u => G.tate_filtered s (q := (-i).toNat) hx u

def adicReesAction : G.AlgebraAction G.adicRees := (G.adicComponentStable s).action
def tateReesAction : G.AlgebraAction G.tateRees := (G.tateComponentStable s).action

theorem adicRees_coeff (u : G.Dual) (x : G.adicRees) (i : ℤ) :
    ((G.adicReesAction s).rep.action u x).val.coeff i =
      G.conjugation.rep.action u (x.val.coeff i) :=
  (G.adicComponentStable s).action_coeff u x i

theorem tateRees_coeff (u : G.Dual) (x : G.tateRees) (i : ℤ) :
    ((G.tateReesAction s).rep.action u x).val.coeff i =
      G.tateAction.rep.action u (x.val.coeff i) :=
  (G.tateComponentStable s).action_coeff u x i

theorem adicRees_polynomial (p : Polynomial K) :
    (G.adicReesAction s).ρ (algebraMap (Polynomial K) G.adicRees p) =
      (algebraMap (Polynomial K) G.adicRees p) ⊗ₜ[K] (1 : A) :=
  (filtration K (adic G.m)).polynomial_coaction (G.adicComponentStable s) p

theorem tateRees_polynomial (p : Polynomial K) :
    (G.tateReesAction s).ρ (algebraMap (Polynomial K) G.tateRees p) =
      (algebraMap (Polynomial K) G.tateRees p) ⊗ₜ[K] (1 : A) :=
  (filtration K G.F).polynomial_coaction (G.tateComponentStable s) p

theorem relative_action (u : G.Dual) (x : G.adicRees) :
    (G.adicReesAction s).rep.action u (G.relativeComplex.d x) =
      G.relativeComplex.d ((G.adicReesAction s).rep.action u x) := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [G.adicRees_coeff,G.relative_coeff,G.relative_coeff,G.adicRees_coeff,
    map_add,G.conjugation_sigma]

theorem relative_intertwines :
    (G.adicReesAction s).rep.Intertwines (G.adicReesAction s).rep
      (G.relativeComplex.d.restrictScalars K) :=
  (Bar.FiniteGroup.intertwines_all _ _ _).mpr (G.relative_action s)

theorem relative_test :
    Representation.TestMap (G.adicReesAction s).rep (G.adicReesAction s).rep
      (G.relativeComplex.d.restrictScalars K) :=
  (Representation.intertwines_test _ _ _).mp (G.relative_intertwines s)

theorem tateRees_factors : (G.tateReesAction s).rep.FactorsFrobenius := by
  apply (Representation.factors_iff_lie _ s).mpr
  intro x v
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [G.tateRees_coeff]
  exact G.tate_deriv_zero v (x.val.coeff i)

theorem tateRees_frobenius :
    ∃! Y : G.frobeniusTwist.AlgebraAction G.tateRees,
      (G.tateReesAction s).Over Y G.relativeFrobenius (AlgHom.id K G.tateRees) :=
  ((G.tateReesAction s).frobenius_factor_iff s).mp (G.tateRees_factors s)

end CharTwo.AffineGroup
