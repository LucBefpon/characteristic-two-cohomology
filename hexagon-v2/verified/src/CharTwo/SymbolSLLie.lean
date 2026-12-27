import CharTwo.SymbolSLCone

/-!
# The Lie algebra and its restricted square over the base field
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Module
variable (K : Type) [Field K] [CharP K 2]

def lieMap : (group K).lie →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi ![(group K).jetCovector (a K),(group K).jetCovector (b K),
    (group K).jetCovector (c K)]

theorem at_jet (x : (group K).lie) (f : Coord K) :
    (group K).model.atVector x ((group K).linearJet f) = x.val.lin f :=
  (group K).model.atVector_linear _ _

theorem lieMap_tangent (x : (group K).lie) :
    lieMap K x = tangent K K ((group K).model.atVector x) := by
  funext i
  fin_cases i
  · exact (at_jet K x (a K)).symm
  · exact (at_jet K x (b K)).symm
  · exact (at_jet K x (c K)).symm

theorem lieMap_injective : Function.Injective (lieMap K) := by
  intro x y h
  rw [lieMap_tangent,lieMap_tangent] at h
  have he := (tangent K K).injective h
  apply Subtype.ext
  apply Dual.ext
  intro z
  rw [← at_jet,← at_jet,he]

theorem lieMap_surjective : Function.Surjective (lieMap K) := by
  intro y
  let p := atMatrix K y
  let x : (group K).lie := ⟨Dual.ofLin (group K) ((group K).vector p),
    (group K).vector_derives p⟩
  refine ⟨x,?_⟩
  funext i
  fin_cases i
  · exact atMatrix_h K y
  · exact atMatrix_u K y
  · exact atMatrix_v K y

def lie : (group K).lie ≃ₗ[K] (Fin 3 → K) :=
  LinearEquiv.ofBijective (lieMap K) ⟨lieMap_injective K,lieMap_surjective K⟩

theorem dimension : Module.finrank K (group K).lie = 3 :=
  (lie K).finrank_eq.trans (by simp)

theorem lie_square (x : (group K).lie) :
    lie K ((group K).rsq x) = ![(lie K x 0)^2 + lie K x 1 * lie K x 2,0,0] := by
  have hv (f : Coord K) :
      ((group K).rsq x).val.lin f =
        (group K).model.atVector x ((group K).polyD.d ((group K).linearJet f)) :=
    ((group K).polynomial_d ((group K).jetCovector f) x).symm
  funext i
  fin_cases i
  · have e := hv (a K)
    change _ = (group K).model.atVector x ((group K).polyD.d (h K)) at e
    rw [d_h,map_add,map_pow,map_mul,h,u,v,at_jet,at_jet,at_jet] at e
    exact e
  · exact (hv (b K)).trans ((congrArg ((group K).model.atVector x) (d_u K)).trans (map_zero _))
  · exact (hv (c K)).trans ((congrArg ((group K).model.atVector x) (d_v K)).trans (map_zero _))

end
end CharTwo.SL2
