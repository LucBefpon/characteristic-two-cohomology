import IndBChartInduction
import IndBApplications

/-!
The character identity of Theorem B with the chart representations.
The weight-space comparisons use the full torus on affine tests, with
the original lattice, labels and exponents.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem weight_map {Y : G.Representation M} {Z : G.Representation N}
    {f : M →ₗ[K] N} (h : Y.Intertwines Z f) {a : F.P}
    {x : M} (hx : x ∈ d.schemeWeight Y a) : f x ∈ d.schemeWeight Z a := by
  intro R _ _ t
  have e := (Representation.intertwines_test _ _ _).mp h R
    ((Hull.incl F.T.τ.range).point ((F.T.chartEquiv R).symm t)) ((1:R) ⊗ₜ[K] x)
  rw [LinearMap.baseChange_tmul,hx R t,LinearMap.baseChange_tmul] at e
  exact e

theorem chart_finite (a : F.P) : Module.Finite K (ChartSpace d red a K) := by
  have : Module.Finite K ↥(d.nabla a) := (d.orderSectionData red).finite a
  exact Module.Finite.equiv (chartGround d red a)

def chartWeight (a b : F.P) :
    d.schemeWeight (d.costandard red a) b ≃ₗ[K]
      d.schemeWeight (chartRep d red a) b where
  toFun x := ⟨chartGround d red a x.val,weight_map d (chartRep_to d red a) x.property⟩
  invFun y := ⟨(chartGround d red a).symm y.val,weight_map d (chartRep_from d red a) y.property⟩
  left_inv x := Subtype.ext ((chartGround d red a).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((chartGround d red a).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (chartGround d red a) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (chartGround d red a) r x.val)

def chartChar (i : d.Λ) : AddMonoidAlgebra ℤ F.P :=
  d.integralCharOf (chartRep d red i.val) (chart_finite d red i.val)

theorem chart_char_eq (i : d.Λ) : chartChar d red i = d.nablaChar red i := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro b
  rw [chartChar,d.integralCharOf_coeff,d.nablaChar_coeff]
  exact congrArg (Nat.cast : ℕ → ℤ) (chartWeight d red i.val b).finrank_eq.symm

theorem theoremB_chart_character :
    Formal.sum (d.extChar red) id Formal.locallyFinite_id =
      Formal.sum (chartChar d red) d.charDegree (d.charDegree_finite red) := by
  rw [show chartChar d red = d.nablaChar red from funext (chart_char_eq d red)]
  exact (((PhaseTwo.Manuscript.theoremB K).presentations.at_group G red).2 F).2 d |>.series

#print axioms chart_finite
#print axioms chartWeight
#print axioms chart_char_eq
#print axioms theoremB_chart_character
end IndB.Borel
