import PhaseTwo.ABDimensionArbitrary

/-! # The dimension of the Yoneda, Tate and bar algebras before geometric base change -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {E : Type} [Field E] [Algebra K E]


omit [CharP K 2] in
/-- Tate cohomology has unchanged dimension even for a transcendental extension. -/
theorem tate_scalar (G : AffineGroup K A) (E : Type) [Field E] [Algebra K E] :
    ringKrullDim G.T = ringKrullDim (G.extendField E).T := by
  let := G.T_finiteType
  exact (scalar_dimension K E G.T).symm.trans (G.extendT E).toRingEquiv.ringKrullDim

theorem ext_scalar (red : G.Reductive) (E : Type) [Field E] [Algebra K E] [CharP E 2] :
    ringKrullDim G.FirstExt = ringKrullDim (G.extendField E).FirstExt := by
  let := G.T_finiteType
  let := Algebra.FiniteType.of_surjective (splitting red).symm.toAlgHom
    (splitting red).symm.surjective
  exact (scalar_dimension K E G.FirstExt).symm.trans (G.extendExt E).toRingEquiv.ringKrullDim

variable [IsAlgClosed E] {F : (G.extendField E).Flag}

/-- The dimension clause of B over the original field for every geometric flag. -/
theorem tate_dimension (red : G.Reductive) (d : F.Data) :
    ringKrullDim G.T = (d.N + d.r : ℕ) := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  exact (tate_scalar G E).trans (Direct.at_flag d (red.extendField E)).tate_dimension

theorem ext_dimension (red : G.Reductive) (d : F.Data) :
    ringKrullDim G.FirstExt = (d.N + d.r : ℕ) :=
  (splitting red).toRingEquiv.ringKrullDim.trans (tate_dimension red d)

theorem bar_dimension (red : G.Reductive) (d : F.Data) :
    ringKrullDim G.H = (d.N + d.r : ℕ) :=
  G.barExt.toRingEquiv.ringKrullDim.trans (ext_dimension red d)

/-- Independence of the geometric testing field and choice of torus and Borel. -/
theorem dimension_independent {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]
    {F' : (G.extendField L).Flag} (red : G.Reductive) (d : F.Data) (d' : F'.Data) :
    d.N + d.r = d'.N + d'.r := by
  exact Nat.cast_injective ((tate_dimension red d).symm.trans (tate_dimension red d'))

end
end PhaseTwo.ABDimension
