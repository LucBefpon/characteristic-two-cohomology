import CharTwo.VertexDualityTensor

/-!
# The natural group action on polynomial differentials and top forms
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
open scoped TensorProduct
set_option autoImplicit false
variable {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι]
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {Y : G.AlgebraAction (PolyRing K σ ι)} (O : Volume Y) (g : G.Point K)
open AffineGroup

namespace Volume

omit [Fintype σ] [Fintype ι] in
theorem variable_action (x : linearForms K σ ι) :
    Y.act g x.val = (O.V.onPoints g x).val := by
  have h := (Representation.intertwines_test _ _ _).mpr O.onVariables
  rw [← Y.act_rep]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp h (G.pointDual g) x

theorem linear_action (x : linearForms K σ ι) :
    tensorAction Y O.V g (exteriorD K σ ι x.val) = exteriorD K σ ι (Y.act g x.val) := by
  rw [exteriorD_linear,tensorAction_tmul,map_one,O.variable_action,exteriorD_linear]

theorem derivative_action (p : PolyRing K σ ι) :
    tensorAction Y O.V g (exteriorD K σ ι p) = exteriorD K σ ι (Y.act g p) := by
  obtain ⟨q,rfl⟩ := (flatten K σ ι).surjective p
  induction q using MvPolynomial.induction_on with
  | C c =>
    have he : flatten K σ ι (C c) = algebraMap K (PolyRing K σ ι) c :=
      (flatten K σ ι).commutes c
    rw [he,AlgHom.commutes,Derivation.map_algebraMap,map_zero]
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv,map_add,map_add]
  | mul_X u i hu =>
    have hv : tensorAction Y O.V g (exteriorD K σ ι (flatten K σ ι (X i))) =
        exteriorD K σ ι (Y.act g (flatten K σ ι (X i))) :=
      O.linear_action g ⟨_,Submodule.subset_span ⟨i,rfl⟩⟩
    rw [map_mul,Derivation.leibniz,map_add,tensorAction_smul,tensorAction_smul,hv,hu,
      map_mul,Derivation.leibniz]

variable [DecidableEq σ] [DecidableEq ι]

theorem top_action (v : ι ⊕ σ → Forms K σ ι) :
    wedge K σ ι (tensorAction Y O.V g ∘ v) =
      LinearMap.det (A := PolyRing K σ ι) (M := Forms K σ ι)
        (O.V.onTest (PolyRing K σ ι) (base _ g)) * Y.act g (wedge K σ ι v) :=
  tensorAction_det O.V g (variableBasis K σ ι) v

theorem wedge_action (v : ι ⊕ σ → Forms K σ ι) :
    wedge K σ ι (tensorAction Y O.V g ∘ v) =
      LinearMap.det (A := K) (M := ↥(linearForms K σ ι)) (O.V.onPoints g) • Y.act g (wedge K σ ι v) := by
  rw [O.top_action,O.determinant_test,O.determinant,one_mul,one_smul]

include O in
theorem top_fixed :
    wedge K σ ι (fun i => exteriorD K σ ι (Y.act g (vars K σ ι i))) = 1 := by
  have e := O.wedge_action g (fun i => exteriorD K σ ι (vars K σ ι i))
  simp only [Function.comp_def,O.derivative_action,O.determinant,one_smul] at e
  rw [e,wedge_basis,map_one]

end Volume

end
end CharTwo.Canonical.Ambient
