import PhaseTwo.OrbitFieldChainObserved

/-! # Observability of the reduced geometric stabilizers on both sides -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry LineField
variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)


variable [IsAlgClosed K]

theorem observed_covered {F : G.Flag} {d : F.Data} (x : Null G)
    (h : Covered red d x.property) :
    Observed ((G.coneAction red.smooth).stabilizer (coneEval x.val x.property)) := by
  let := red.domain
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K (Coord x.property) :=
    Algebra.FiniteType.of_surjective _ (quotient_surjective x.property)
  obtain ⟨J,_,_,_,row,_⟩ := h
  have e := observed_row red.smooth row
  rw [(cone_model red.smooth x.property).stabilizer] at e
  exact e

theorem observed_cone (p : G.Cone →ₐ[K] K) :
    Observed ((G.coneAction red.smooth).stabilizer p) := by
  obtain ⟨x,rfl⟩ := (nullPoints G).surjective p
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨g,hg⟩ := Rep.exists_covered red d x
  change Observed ((G.coneAction red.smooth).stabilizer (coneEval x.val x.property))
  apply Observed.of_translate (G.separating_of_smooth red.smooth) (g := g)
  rw [← coneEval_translate red.smooth x.val x.property g (tr x g).property rfl]
  exact observed_covered red (tr x g) hg

theorem observed_group (p : G.Involutions →ₐ[K] K) :
    Observed ((G.involutionAction red.smooth).stabilizer p) := by
  obtain ⟨x,hx⟩ := (expEquiv red).surjective (G.involutionPoints p)
  have he : atE red x = p := by
    change G.involutionPoints.symm (expEquiv red x) = _
    rw [hx,Equiv.symm_apply_apply]
  rw [← he,stabilizer_pair]
  exact observed_cone red _

end
end PhaseTwo.OrbitFieldChain
