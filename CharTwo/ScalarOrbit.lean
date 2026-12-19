import CharTwo.ScalarArc
import CharTwo.ScalarPoints

/-!
# Descent of geometric reducedness from dense conjugacy families

For a transportable arc the factorization test on the two dense
families follows by evaluating at one and by taking the coefficient
of degree one, respectively. The families may have nontrivial
stabilizers and the group action need not be separable.
-/
namespace CharTwo.Scalar
open AffineGroup Polynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [IsReduced (L ⊗[K] A)]
    {c : (G.extendField L).Arc L} (h : Transportable (G := G) c)
    {R : Type} [CommRing R] [Nontrivial R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (g : L →ₐ[K] R) (hg : ∀ t, g t - algebraMap L R t ∈ nilradical R)

namespace Transportable

include h hg in
theorem involution (x : (G.extendField L).Point L) :
    Factors g (G.scalarIPoint L (x.eval.comp c.orbit.involutionAtOne)) := by
  obtain ⟨S,_,_,_,b,u,hb⟩ := h R g hg x
  refine G.scalarI_factors L _ g b.involutionAtOne u ?_
  intro a
  rw [b.involutionAtOne_restrict,AlgHom.comp_apply,c.involutionAtOne_point]
  have he := congrArg (fun p : R[X] => p.eval 1) (hb a)
  exact (eval_map_one u.toRingHom _).symm.trans (he.trans (eval_map_one g.toRingHom _))

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] (s : G.Smooth)

include h hg in
theorem cone (x : (G.extendField L).Point L) :
    Factors g (G.scalarConePoint L s (x.eval.comp c.orbit.coneVelocity)) := by
  obtain ⟨S,_,_,_,b,u,hb⟩ := h R g hg x
  refine G.scalarCone_factors L s _ g b.coneVelocity u ?_
  intro a
  rw [b.coneVelocity_linear,AlgHom.comp_apply,c.coneVelocity_point]
  have he := congrArg (fun p : R[X] => p.coeff 1) (hb a)
  exact (coeff_map u.toRingHom 1).symm.trans (he.trans (coeff_map g.toRingHom 1))

variable [IsAlgClosed L] [Normal K L]

include h s in
theorem reduced (hc : Function.Injective c.orbit.coneVelocity)
    (hi : Function.Injective c.orbit.involutionAtOne) :
    IsReduced (L ⊗[K] G.Cone) ∧ IsReduced (L ⊗[K] G.Involutions) := by
  have sep := (G.extendField L).separating_of_reduced
  let q := fun x : (G.extendField L).Point L => x.eval.comp c.orbit.coneVelocity
  let p := fun x : (G.extendField L).Point L => x.eval.comp c.orbit.involutionAtOne
  have hq : ∀ a, (∀ x, q x a = 0) → a = 0 := fun _ ha =>
    hc (sep fun x => (ha x).trans (by rw [map_zero,map_zero]))
  have hp : ∀ a, (∀ x, p x a = 0) → a = 0 := fun _ ha =>
    hi (sep fun x => (ha x).trans (by rw [map_zero,map_zero]))
  constructor
  · refine reduced_of_dense _ (G.scalarCone_dense L s q hq) ?_
    intro R _ _ _ _ _ g hg x
    exact h.cone g hg s x
  refine reduced_of_dense _ (G.scalarI_dense L p hp) ?_
  intro R _ _ _ _ _ g hg x
  exact h.involution g hg x

end Transportable
end
end CharTwo.Scalar
