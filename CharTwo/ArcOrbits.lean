import CharTwo.HeightTransfer
import CharTwo.SymbolBigComparison

/-!
# The two orbit pullbacks of a polynomial family

The group point comes from the nonzero specialization, and the Lie point
from the first derivative. The two maps agree with the conjugacy and
velocity evaluations used in the symbol calculation.
-/
namespace CharTwo.AffineGroup.Arc
open Symbol Vertex
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  (c : G.Arc K)

def involution : G.Involutions →ₐ[K] K :=
  (G.involutionPoints (R := K)).symm
    ⟨c.specialize 1, by rw [sq, ← inv_mul_cancel (c.specialize 1), c.specialize_inv]⟩

theorem involution_restrict (a : A) : c.involution (Inversion.restrict G.σ a) =
    (c.specialize 1).eval a := rfl

variable [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)

abbrev pullTate : G.T →ₐ[K] A :=
  (G.involutionAction s).pullOrbit c.involution (G.evalTFirst s)

abbrev pullCup : G.H →ₐ[K] A := (G.coneAction s).pullOrbit c.coneVelocity (G.evalHFirst s)

theorem orbit_involution (a : A) :
    (G.involutionAction s).orbitAt c.involution (Inversion.restrict G.σ a) =
      orbitValue (c.specialize 1) a := by
  let p := (Algebra.ofId K A).comp c.involution
  have he := DFunLike.congr_fun (G.involution_point s p G.generic⁻¹) a
  rw [inv_inv] at he
  exact he

theorem pullTate_cls (a : Frontier.Tate.fixedRing G.σ.toRingHom) :
    c.pullTate s (cls _ a) = orbitValue (c.specialize 1) a.val :=
  c.orbit_involution s _

theorem pullTate_eval (x : G.T) : c.pullTate s x = (c.orbit.evaluate x).eval 1 := by
  obtain ⟨a,rfl⟩ := cls_surjective _ x
  exact (c.pullTate_cls s a).trans (c.orbit_one _).symm

theorem mem_stabilizer_involution (g : G.Point K) :
    g ∈ (G.involutionAction s).stabilizer c.involution ↔
      g⁻¹ * c.specialize 1 * g = c.specialize 1 := by
  have he (a : A) :
      (c.involution.comp ((G.involutionAction s).act g)) (Inversion.restrict G.σ a) =
        (g⁻¹ * c.specialize 1 * g).eval a := by
    rw [G.involution_act, AlgHom.comp_apply, actI, Hom.pullI_restrict, involution_restrict]
    exact congrArg (fun x : G.Point K => x.eval a) (conjugate_point g (c.specialize 1))
  rw [AlgebraAction.mem_stabilizer]
  constructor
  · intro h
    exact Point.ext (AlgHom.ext fun a => (he a).symm.trans (DFunLike.congr_fun h _))
  · intro h
    apply AlgHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ a
    rw [he,h,involution_restrict]

variable [IsReduced A]

theorem orbit_cone [IsAlgClosed K] :
    (G.coneAction s).orbitAt c.coneVelocity = c.orbit.coneVelocity := by
  apply AlgHom.ext
  intro p
  apply G.separating_of_reduced
  intro g
  rw [AlgebraAction.orbitAt_eval,G.cone_act, ← c.cone_point,inv_inv]

theorem pullCup_compare [IsAlgClosed K] (x : G.H) :
    c.pullCup s x = c.orbit.polyEv (G.comparison x) := by
  rw [pullCup, AlgebraAction.pullOrbit_apply,c.orbit_cone]
  rfl

theorem tangent_stabilizer {g : G.Point K} (hg : (conjugate g).tangent c.tangent = c.tangent) :
    g ∈ (G.coneAction s).stabilizer c.coneVelocity := by
  rw [AlgebraAction.mem_stabilizer,G.cone_act]
  apply AlgHom.ext
  intro p
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective p
  rw [AlgHom.comp_apply,← c.cone_point, coneVelocity_restrict, derivative_point, hg,
    coneVelocity_restrict,derivative_atVector]

theorem cone_dense [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    (h : DenseBorel d.boundedWeights c.tangent) :
    (G.coneAction s).BorelOrbit c.coneVelocity F := by
  intro p hz
  rw [c.orbit_cone] at hz
  exact h.detect p hz

variable [IsAlgClosed K] {Λ : Type} {W : Weights K (G.Point K) Λ} {r : Doubled W}

omit [IsReduced A] in
theorem tate_injective {b : TwoSided r} (h : b.At (c.specialize 1)) :
    Function.Injective (c.pullTate s) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a,rfl⟩ := cls_surjective _ x
  rw [pullTate_cls] at hx
  exact (cls_eq_zero_iff a).mpr
    (h.detect (fun _ => IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)) (c.specialize_inv 1) a hx)

omit [IsReduced A] [IsAlgClosed K] in
theorem tate_level (b : TwoSided r) (u : W.Split G.regularL) {n : ℕ} {x : G.T}
    (hx : x ∈ b.source n) : c.pullTate s x ∈ u.level (heightCut n) := by
  obtain ⟨a,ha,rfl⟩ := (b.mem_source n x).mp hx
  rw [pullTate_cls]
  exact b.diag.level_map u (orbitValue (c.specialize 1)).toLinearMap
    (orbitValue_left _) (b.tower.level _ ha)

end
end CharTwo.AffineGroup.Arc
