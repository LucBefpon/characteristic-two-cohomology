import CharTwo.VertexOrbitEta
import CharTwo.LocalNilOrbit

/-!
# The two orbit maps and stabilizer fibres on test algebras

The orbit at n really is g n g⁻¹. For the cone, the tangent vector is
the scalar extension of X acted on by the differential of conjugation.
The library uses the right action on test points, hence g⁻¹ in adj.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} (n : G.Point K) (hn : n^2 = 1)

def involutionEval : G.Involutions →ₐ[K] K :=
  (G.involutionPoints (R := K)).symm ⟨n,hn⟩

theorem involutionEval_restrict (a : A) :
    involutionEval n hn (Inversion.restrict G.σ a) = n.eval a := rfl

variable [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth) (x : G.lie) (hx : G.rsq x = 0)

theorem involution_orbit_test (g : G.Point S) :
    (g.eval.comp ((G.involutionAction s).orbitAt (involutionEval n hn))).comp
      (Inversion.restrict G.σ) = (g * base S n * g⁻¹).eval := by
  rw [AlgebraAction.orbitAt_comp,G.involution_point,inv_inv]
  rfl

theorem involution_stabilizer_test (g : G.Point S) :
    g ∈ ((G.involutionAction s).schemeStabilizer (involutionEval n hn)).points S ↔
      g * base S n * g⁻¹ = base S n := by
  rw [←SubgroupEquations.range,AlgebraAction.schemeStabilizer_test,←AlgebraAction.orbitAt_comp]
  constructor
  · intro h
    apply Point.ext
    rw [←involution_orbit_test n hn s g,h]
    rfl
  intro h
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  exact DFunLike.congr_fun ((involution_orbit_test n hn s g).trans (congrArg Point.eval h)) a

theorem coneEval_vector :
    G.vector (((Algebra.ofId K S).comp (coneEval x hx)).comp G.polyD.restrict) =
      G.scalarLie S x := by
  apply LinearMap.ext
  intro a
  rw [G.vector_apply,AlgHom.comp_apply,AlgHom.comp_apply,coneEval_poly,
    G.linearJet_apply,Restricted.atVector_linear]
  rfl

theorem cone_orbit_test (g : G.Point S) :
    G.vector ((g.eval.comp ((G.coneAction s).orbitAt (coneEval x hx))).comp G.polyD.restrict) =
      G.adj g⁻¹ (G.scalarLie S x) := by
  rw [AlgebraAction.orbitAt_comp,G.cone_point,coneEval_vector]

theorem cone_stabilizer_test (g : G.Point S) :
    g ∈ ((G.coneAction s).schemeStabilizer (coneEval x hx)).points S ↔
      G.adj g⁻¹ (G.scalarLie S x) = G.scalarLie S x := by
  rw [←SubgroupEquations.range,AlgebraAction.schemeStabilizer_test,
    ←AlgebraAction.orbitAt_comp,←cone_orbit_test s x hx g]
  constructor
  · intro h
    rw [h,coneEval_vector]
  intro h
  have he := G.vector_injective (h.trans (coneEval_vector x hx).symm)
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := G.polyD.restrict_surjective b
  exact DFunLike.congr_fun he a

theorem coneEval_translate (g : G.Point K) {y : G.lie} (hy : G.rsq y = 0)
    (he : localAd g x = y) :
    coneEval y hy = (coneEval x hx).comp ((G.coneAction s).act g⁻¹) := by
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := G.polyD.restrict_surjective b
  rw [coneEval_poly,AlgHom.comp_apply,G.cone_act,actN,Hom.pullN_restrict,coneEval_poly,
    Hom.pullQ_eval_atVector,←he]
  rfl

theorem Arc.coneVelocity_eq_coneEval (c : G.Arc K) :
    c.coneVelocity = coneEval c.tangent c.tangent_rsq := by
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := G.polyD.restrict_surjective b
  rw [Arc.coneVelocity_restrict,Arc.derivative_atVector,coneEval_poly]

theorem Arc.involution_translate (c : G.Arc K) (u : G.Point K)
    (he : u * c.specialize 1 * u⁻¹ = n) :
    involutionEval n hn = c.involution.comp ((G.involutionAction s).act u⁻¹) := by
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  rw [involutionEval_restrict,AlgHom.comp_apply,←AlgebraAction.orbitAt_eval,
    Arc.orbit_involution,←G.regular_apply _ u,Arc.orbit_regular,he]

end
end CharTwo.AffineGroup
