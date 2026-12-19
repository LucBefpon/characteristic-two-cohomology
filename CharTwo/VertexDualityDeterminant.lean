import CharTwo.VertexDualityEquivariant
import CharTwo.VertexMatrixConeEntries
import Mathlib.LinearAlgebra.Determinant

/-!
# The determinant character on the top form

Use the determinant of the action on the actual variable space,
including the parameter variables.  The field-point character is trivial
on the center.  Its coordinate-ring identity controls the determinant
of the base changed representation over arbitrary test algebras.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open AffineGroup
set_option autoImplicit false
variable {K A S M σ ι : Type} [Field K] [CommRing A] [Algebra K A] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} [AddCommGroup M] [Module K M]
    (hd : G.separating) (hc : CharacterFree G)

theorem det_points (V : G.Representation M) (b : Module.Basis ι K M) [Fintype ι]
    [DecidableEq ι] (g : G.Point K) :
    g.eval (V.pointMatrix b A G.generic).det = LinearMap.det (V.onPoints g) := by
  rw [AlgHom.map_det,←LinearMap.det_toMatrix b]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply]
  exact V.coeff_eval (b.coord i) (G.pointDual g) (b j)

theorem det_test (V : G.Representation M) (b : Module.Basis ι K M) [Fintype ι]
    [DecidableEq ι] (g : G.Point S) :
    g.eval (V.pointMatrix b A G.generic).det = LinearMap.det (V.onTest S g) := by
  rw [AlgHom.map_det,←LinearMap.det_toMatrix (b.baseChange S),← V.pointMatrix_onTest]
  rfl

include hd in
theorem det_one_test (V : G.Representation M) (b : Module.Basis ι K M) [Fintype ι]
    (h : ∀ g, LinearMap.det (V.onPoints g) = 1) (g : G.Point S) :
    LinearMap.det (V.onTest S g) = 1 := by
  classical
  have he : (V.pointMatrix b A G.generic).det = 1 := by
    apply hd
    intro k
    rw [det_points,h,map_one]
  rw [← det_test V b,he,map_one]

structure Volume (X : G.AlgebraAction (PolyRing K σ ι)) where
  V : G.Representation (linearForms K σ ι)
  onVariables : V.TestMap X.rep (linearForms K σ ι).subtype
  determinant : ∀ g, LinearMap.det (V.onPoints g) = 1
  determinant_test : ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
    LinearMap.det (V.onTest S g) = 1

variable [Fintype ι] [Fintype σ] {X : G.AlgebraAction (PolyRing K σ ι)}

include hd hc in
theorem Linear.volume (L : Linear X) (hx : CentralTrivial X) : Nonempty (Volume X) := by
  let U := linearForms K σ ι
  have hs : Symbol.Weights.Stable X.rep.onPoints U := by
    intro g t ht
    rw [X.act_rep]
    exact L g t ht
  obtain ⟨V,⟨hV,hv⟩,_⟩ := Representation.restrict_points hd X.rep U.subtype
    U.subtype_injective hs.restrict (fun _ _ => rfl)
  let χ : G.Point K →* K := (LinearMap.det (A := K) (M := ↥U)).comp V.onPoints
  have ht (g : G.Point K) (hg : ∀ a, g*a = a*g) : χ g = 1 := by
    have he : V.onPoints g = LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rw [hv]
      change X.rep.onPoints g x.val = x.val
      rw [X.act_rep,hx g hg]
    change LinearMap.det (A := K) (M := ↥U) (V.onPoints g) = (1 : K)
    rw [he,LinearMap.det_id]
  have ho : ∀ g, LinearMap.det (A := K) (M := ↥U) (V.onPoints g) = 1 := hc χ ht
  exact ⟨⟨V,(Representation.intertwines_test _ _ _).mp hV,ho,
    fun _ _ _ => det_one_test hd V (variableBasis K σ ι) ho⟩⟩

end
end CharTwo.Canonical.Ambient
