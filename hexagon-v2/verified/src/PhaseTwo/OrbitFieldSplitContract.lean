import PhaseTwo.OrbitFieldSplitRestriction
import PhaseTwo.OrbitFieldSplitReduced
import PhaseTwo.OrbitFieldModel

/-! # The restriction ideal of an orbit over a separable field -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A B L C : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {S : ↥X.lieInvariants →+ ↥X.lieInvariants}
open HeightField
variable {E D : Type} [Field E] [Algebra K E] [CommRing D] [Algebra E D]
    {k : B →+* D} {Z : (G.extendField E).AlgebraAction D}

/-- An orbit image pulled back to the ground algebra. Its kernel is
the contraction of the orbit ideal whether or not this single orbit
closure admits a model over K. -/
def orbitPull (w : Scalar.Extends K E k) (Z : (G.extendField E).AlgebraAction D)
    (q : D →ₐ[E] E) : B →ₐ[K] E ⊗[K] A where
  __ := (Z.orbitAt q).toRingHom.comp k
  commutes' c := by
    change Z.orbitAt q (k (algebraMap K B c)) = _
    rw [w.scalar,AlgHom.commutes,← IsScalarTower.algebraMap_apply]

theorem Simultaneous.contracted_of_reduced (h : Simultaneous X j Y S)
    [IsReduced (L ⊗[K] (E ⊗[K] A))]
    (w : Scalar.Extends K E k) (hw : FieldTest.Compatible w X Z)
    (q : D →ₐ[E] E) (x : X.lieInvariants) (hx : Z.orbitAt q (k x.val) = 0) :
    Z.orbitAt q (k (S x).val) = 0 := by
  refine h.kernel (orbitPull w Z q) ?_ x hx
  intro u b hb
  change Z.orbitAt q (k b) = 0 at hb
  change Z.orbitAt q (k (X.rep.action u b)) = 0
  rw [← HeightField.upper_action w (w.coaction_of_point X Z hw),
    ← Equivariant.on_rep (OrbitField.orbit_equivariant Z q),hb,map_zero]

variable [CharP K 2]

theorem Simultaneous.contracted_of_independent (h : Simultaneous X j Y S)
    (hE : SquareIndependent K E) (w : Scalar.Extends K E k)
    (hw : FieldTest.Compatible w X Z) (q : D →ₐ[E] E)
    (x : X.lieInvariants) (hx : Z.orbitAt q (k x.val) = 0) : Z.orbitAt q (k (S x).val) = 0 := by
  let := h.reduced
  let := hE.swap L A
  exact h.contracted_of_reduced w hw q x hx

/-- The very same operator preserves all orbit ideals contracted from
arbitrary separable algebraic extensions, including infinite ones. -/
theorem Simultaneous.contracted (h : Simultaneous X j Y S) [Algebra.IsSeparable K E]
    (w : Scalar.Extends K E k) (hw : FieldTest.Compatible w X Z)
    (q : D →ₐ[E] E) (x : X.lieInvariants) (hx : Z.orbitAt q (k x.val) = 0) :
    Z.orbitAt q (k (S x).val) = 0 :=
  h.contracted_of_independent (square_independent K E) w hw q x hx
end
end PhaseTwo.OrbitFieldSplit
