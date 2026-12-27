import PhaseTwo.ABRegularFinite

/-! # Exactly when the Frobenius modules in Theorem A are finite -/

namespace PhaseTwo.ABRegular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.FamilyFields
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing R]

variable [Algebra.FiniteType K A] {G : AffineGroup K A}

def eval_one (G : AffineGroup K A) : G.T →ₐ[K] K :=
  (involutionEval (1 : G.Point K) (one_pow _)).comp G.evalT

/-- Over a field of characteristic two, the stronger finite-module package
for Tate cohomology holds exactly when the ground field is F-finite. -/
theorem tate_iff (red : G.Reductive) :
    StronglyFRegular G.T ↔ (frobenius K 2).Finite := by
  let := G.T_finiteType
  exact criterion (eval_one G) (tate_splittingDomain G red)

/-- The same test for the Yoneda algebra. -/
theorem firstExt_iff (red : G.Reductive) :
    StronglyFRegular G.FirstExt ↔ (frobenius K 2).Finite := by
  let := G.T_finiteType
  let := Algebra.FiniteType.of_surjective (splitting red).symm.toAlgHom
    (splitting red).symm.surjective
  exact criterion ((eval_one G).comp (splitting red).toAlgHom) (firstExt_splittingDomain G red)

/-- The same test for the bar cohomology algebra. -/
theorem cup_iff (red : G.Reductive) :
    StronglyFRegular G.H ↔ (frobenius K 2).Finite := by
  let := G.T_finiteType
  let e := G.barExt.trans (splitting red)
  let := Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  exact criterion ((eval_one G).comp e.toAlgHom) (cup_splittingDomain G red)

theorem finite_modules (red : G.Reductive) (hk : (frobenius K 2).Finite) :
    StronglyFRegular G.FirstExt ∧ StronglyFRegular G.T :=
  ⟨(firstExt_iff red).mpr hk, (tate_iff red).mpr hk⟩

theorem finite_modules_closed [IsAlgClosed K] (red : G.Reductive) :
    StronglyFRegular G.FirstExt ∧ StronglyFRegular G.T :=
  finite_modules red finite_closed

end
end PhaseTwo.ABRegular
