import CharTwo.CascadeProduct
import CharTwo.LocalAd

/-! # Root vectors in the distribution Lie algebra -/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {α : F.P} [Infinite K] [CharP K 2]

namespace Parameter
variable (p : F.Parameter α)

def arc : G.Arc K := p.path.toArc (by rw [p.path_at,p.zero])
  (fun t => by rw [p.path_at,p.involution])

theorem arc_at (x : K) : p.arc.specialize x = p.u x := p.path_at x

def vector : G.lie := p.arc.tangent

theorem vector_apply (a : A) : p.vector.val.lin a = (p.path.eval a).coeff 1 := p.arc.tangent_apply a

theorem vector_weight : F.T.Weight α p.vector := by
  intro t
  apply Subtype.ext
  apply Dual.ext
  intro a
  let g := F.T.τ t
  have he : p.arc.family ((conjugate g⁻¹).pull a) =
      (p.arc.family a).comp (C (character α t : K) * X) := by
    apply Polynomial.funext
    intro x
    rw [eval_comp,eval_mul,eval_C,eval_X,← p.arc.specialize_eval,← p.arc.specialize_eval]
    change ((conjugate g⁻¹).point (p.arc.specialize x)).eval a = _
    rw [conjugate_point, p.arc_at,p.arc_at]
    change (g⁻¹⁻¹ * p.u x * g⁻¹).eval a = _
    rw [inv_inv]
    exact congrArg (fun u : G.Point K => u.eval a) (p.scales t x)
  change ((conjugate g⁻¹).tangent p.arc.tangent).val.lin a =
    (character α t : K) * p.arc.tangent.val.lin a
  rw [Hom.tangent_apply,Arc.tangent_apply,Arc.tangent_apply,he,Arc.coeff_one_comp_mul]

theorem vector_square [Algebra.FiniteType K A] : G.rsq p.vector = 0 := p.arc.tangent_rsq

theorem vector_in {B : Subgroup (G.Point K)} (h : ∀ x, p.u x ∈ B) :
    p.vector ∈ subgroupLie B := by
  intro a ha
  have he : p.arc.family a = 0 := by
    apply Polynomial.funext
    intro x
    rw [← p.arc.specialize_eval,p.arc_at,ha _ (h x),eval_zero]
  rw [vector,Arc.tangent_apply,he,coeff_zero]

end Parameter

namespace Data.RootGroups
variable {d : F.Data} (p : d.RootGroups)

def vectors (a : F.P) : G.lie :=
  if h : a ∈ d.roots then (p.root a h).minus.vector else 0

theorem vectors_eq {a : F.P} (ha : a ∈ d.roots) :
    p.vectors a = (p.root a ha).minus.vector := dite_eq_left ha

end Data.RootGroups
end
end CharTwo.AffineGroup.Flag
