import PhaseTwo.RepObstruction

/-!
# Centralizing second jets and the derivative of the paired orbit

The square of a Lie-orbit pullback is a group-orbit pullback.
A jet fixing the group point modulo the cube of the parameter must
therefore have velocity in the infinitesimal stabilizer on the Lie side.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.Local.Jet CharTwo.Symbol.Jets Polynomial

theorem paired_pull_square (red : G.Reductive) (x : Null G) (b : G.Cone) :
    (pull red x b)^2 = (G.involutionAction red.smooth).orbitAt
      (involutionEval (expPoint red x).val (expPoint red x).property)
      (frobPsiRingHom red b) := by
  apply G.separating_of_smooth red.smooth
  intro g
  have ht : psiPoint red (expPoint red (tr x g)) = tr x g :=
    (expEquiv red).symm_apply_apply _
  have hp : g.eval.comp ((G.involutionAction red.smooth).orbitAt
      (involutionEval (expPoint red x).val (expPoint red x).property)) =
      involutionEval (expPoint red (tr x g)).val (expPoint red (tr x g)).property := by
    apply AlgHom.ext
    intro a
    obtain ⟨f,rfl⟩ := Inversion.restrict_surjective G.σ a
    rw [← AlgHom.comp_apply,involution_orbit_test,involutionEval_restrict]
    exact congrArg (fun n : G.Point K => n.eval f) (expPoint_equivariant red g x).symm
  rw [map_pow,pull_apply,← AlgHom.comp_apply,hp,frobPsiRingHom_eval,ht]

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem jet_square_component (a : CoeffRing K) (c : K)
    (h : a ^ 2 = algebraMap K (CoeffRing K) c) : component 1 a = 0 := by
  have he := congrArg (component 2) h
  rw [sq,component_mul_two,component_scalar,ite_eq_right (by decide),
    add_left_comm,mul_comm (component 0 a),CharTwo.add_self_eq_zero,add_zero] at he
  exact mul_self_eq_zero.mp he

theorem centralizing_jet (red : G.Reductive) (x : Null G)
    {g : G.Point (CoeffRing K)} {v : G.lie} (hv : term G 1 g.eval.toLinearMap = v.val)
    (hc : g * base (CoeffRing K) (expPoint red x).val * g⁻¹ =
      base (CoeffRing K) (expPoint red x).val) :
    G.model.ad x.val v = 0 := by
  let y := expPoint red x
  let Y := G.involutionAction red.smooth
  let e := involutionEval y.val y.property
  have h : g ∈ (Y.schemeStabilizer e).points (CoeffRing K) :=
    (involution_stabilizer_test y.val y.property red.smooth g).mpr hc
  have he : g⁻¹.eval.comp (Y.orbitAt e) = (Algebra.ofId K (CoeffRing K)).comp e := by
    rw [AlgebraAction.orbitAt_comp]
    exact (Y.schemeStabilizer e).points _ |>.inv_mem h
  apply LinearMap.mem_ker.mp
  rw [← coneDifferential_ker red.smooth x.val x.property]
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro b
  rw [AlgebraAction.orbitDifferential_inverse,← hv,term_apply]
  change component 1 (g.eval (G.σ (pull red x b))) = 0
  rw [← Point.inv_eval]
  apply jet_square_component _ (e (frobPsiRingHom red b))
  rw [← map_pow,paired_pull_square]
  exact DFunLike.congr_fun he _


end PhaseTwo.Rep
