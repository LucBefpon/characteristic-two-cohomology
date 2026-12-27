import PhaseTwo.ManuscriptIdealSource

/-!
# Transport the square of an ordinary highest vector

The comparison runs through the actual bar map, the specified splitting
and the evaluation isomorphism. Untwisting the square preserves the
original weight.
-/
namespace PhaseTwo.ManuscriptIdeal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

def comparison (red : G.Reductive) :
    G.H ≃ₐ[K] (G.involutionAction red.smooth).firstInvariants :=
  (G.barExt.trans (splitting red)).trans red.tateEvaluation

abbrev into (red : G.Reductive) : G.Involutions →ₐ[K] Untwist K G.H :=
  ordinary (comparison red)

omit [IsAlgClosed K] in
theorem square_eval (red : G.Reductive) (b : G.Involutions) :
    G.evalT (splitting red (G.barExt (into red b).val)) = b ^ 2 := by
  rw [evalT_eq_tateEvaluation red]
  exact ordinary_eval (comparison red) b

theorem equiv_into (red : G.Reductive) :
    (G.involutionAction red.smooth).Equivariant (G.cupUntwist red.smooth) (into red) := by
  obtain ⟨Y,hY,e⟩ := red.tateEvaluation_rational
  apply ordinary_equivariant (comparison red) red.smooth G.cupAction (G.cup_factors red.smooth)
  refine ⟨Y,hY,rationalIso_of_equivariant (equivariant_ground
    (G.separating_of_smooth red.smooth) ?_)⟩
  intro g v
  change Y.act g (red.tateEvaluation (splitting red (G.barExt v))) = _
  rw [e.act]
  have h : G.tateAction.act g (splitting red (G.barExt v)) =
      splitting red (G.extAction.act g (G.barExt v)) :=
    Equivariant.on_act (splitting_spec red).equivariant.1 _ _
  have hb : G.extAction.act g (G.barExt v) = G.barExt (G.cupAction.act g v) :=
    Equivariant.on_act G.bar_to_ext _ _
  rw [h,hb]
  rfl

theorem into_nonzero (red : G.Reductive) {v : G.Involutions} (hn : v ≠ 0) :
    into red v ≠ 0 := by
  let := (paired_domains red).2
  intro e
  apply pow_ne_zero 2 hn
  rw [← square_eval red v,e]
  change G.evalT (splitting red (G.barExt 0)) = _
  rw [map_zero,map_zero,map_zero]

theorem restrict_nonzero (red : G.Reductive) (x : Null G) {v : G.Involutions}
    (h : groupU red x (into red v) ≠ 0) : groupRes red x v ≠ 0 := by
  intro hz
  apply h
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  change (cupG red x (into red v).val).val = 0
  rw [cupG_apply,square_eval,map_pow,hz,zero_pow (by decide)]

end
end PhaseTwo.ManuscriptIdeal
