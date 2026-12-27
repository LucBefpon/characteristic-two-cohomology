import CharTwo.VertexHaarOperator

/-!
# Reversing the infinitesimal product under inversion

At the identity inversion reverses a word of invariant vector fields.
The sign disappears in characteristic two, and the order independence
of the full positive product gives its two-sided evaluation formula.
-/

noncomputable section
namespace CharTwo.AffineGroup

open CharTwo.AffineGroup.Cartier CharTwo.Lattice Symbol
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {r : d.RootGroups}

namespace Cartier

omit [IsAlgClosed K] in
theorem tangent_inv (v : G.lie) (x : A) : v.val.lin (G.σ x) = v.val.lin x := by
  have he := ((mem_lie _).mp v.property).op_pow 1 (G.transfer_mem_sq x)
  rw [pow_one,G.mem_m,Dual.op_counit,transfer_apply,map_add] at he
  exact add_left_cancel (he.trans (twice K (v.val.lin x)).symm)

omit [CharP K 2] [IsAlgClosed K] in
theorem field_counit (sep : G.separating) (v : G.lie) (x : A) :
    G.ε (field G v x) = v.val.lin x := by
  rw [← G.regular_one,value sep,inv_one,map_one,one_apply_eq_self]

omit [CharP K 2] [IsAlgClosed K] in
theorem field_intertwine (sep : G.separating) (T : Module.End K A)
    (h : ∀ g x, T (G.regularR g x) = G.regularR g (T x)) (v : G.lie) (x : A) :
    field G v (T x) = T (field G v x) := by
  apply sep
  intro g
  let U := G.rightRegular.rep
  let f := g.eval.toLinearMap
  have he : U.coeff f (T x) = U.coeff (f.comp T) x := by
    apply sep
    intro t
    change (G.pointDual t).lin _ = (G.pointDual t).lin _
    rw [Representation.coeff_eval,Representation.coeff_eval,LinearMap.comp_apply]
    change f (G.rightRegular.rep.action _ _) = f (T (G.rightRegular.rep.action _ _))
    rw [point_action,point_action,h]
  have hh := congrArg v.val.lin he
  rw [Representation.coeff_eval,Representation.coeff_eval] at hh
  exact hh

end Cartier

namespace Flag.Data.RootGroups

def reverseP (r : d.RootGroups) (l : List ↥d.roots) : Module.End K A :=
  G.σ.toLinearMap.comp ((r.P l).comp G.σ.toLinearMap)

theorem reverseP_apply (r : d.RootGroups) (l : List ↥d.roots) (x : A) :
    r.reverseP l x = G.σ (r.P l (G.σ x)) := rfl

theorem reverseP_right (r : d.RootGroups) (sep : G.separating) (l : List ↥d.roots)
    (g : G.Point K) (x : A) : r.reverseP l (G.regularR g x) = G.regularR g (r.reverseP l x) := by
  rw [reverseP_apply,reverseP_apply,G.regular_inv',r.P_left sep,G.regular_inv]

theorem reverseP_counit (r : d.RootGroups) (sep : G.separating) (l : List ↥d.roots) (x : A) :
    G.ε (r.reverseP l x) = G.ε (r.P l.reverse x) := by
  induction l generalizing x with
  | nil =>
    rw [reverseP_apply,G.counit_inv]
    exact G.counit_inv x
  | cons i l ih =>
    rw [reverseP_apply,G.counit_inv,List.reverse_cons,r.P_snoc]
    change G.ε (field G (r.rootE i) (r.P l (G.σ x))) = G.ε (r.P l.reverse (r.E i x))
    rw [field_counit sep,← tangent_inv (r.rootE i),← r.reverseP_apply,
      ← field_counit sep,field_intertwine sep _ (r.reverseP_right sep l),ih]
    rfl

theorem reverseP_at (r : d.RootGroups) (sep : G.separating) (l : List ↥d.roots)
    (g : G.Point K) (x : A) :
    G.regular (r.reverseP l x) g = G.ε (r.P l.reverse (G.regularR g x)) := by
  rw [← r.reverseP_counit sep,r.reverseP_right sep,← G.regular_one,G.regular_right,one_mul]

variable [Algebra.FiniteType K A]

theorem RootSpaces.trace_inv (h : r.RootSpaces) (sep : G.separating) (g : G.Point K) (x : A) :
    G.regular (G.σ (r.traceOp (G.σ x))) g = G.ε (r.traceOp (G.regularR g x)) := by
  let l := (Finset.univ : Finset ↥d.roots).toList
  have he : r.P l.reverse = r.traceOp := h.trace_order
    (by rw [List.nodup_reverse];exact Finset.nodup_toList _) (by simp [l])
  change G.regular (r.reverseP l x) g = _
  rw [r.reverseP_at sep,he]

end Flag.Data.RootGroups

namespace Flag.Data.SectionData
variable [Algebra.FiniteType K A] (q : d.SectionData) (h : q.parameters.RootSpaces)

include h

theorem bothTrace_middle (x : A) (t : TorusPoints K F.rank) :
    G.regular (q.bothTrace x) ((F.T.τ t)⁻¹ * q.representative.n) =
      (character d.rootSum t : K) * G.regular (q.doubleRight x) (F.T.τ t)⁻¹ := by
  rw [bothTrace,h.trace_inv q.separates,map_mul,mul_apply_eq_comp,RootGroups.trace_torus,
    map_smul,smul_eq_mul,← G.regular_one,G.regular_right,one_mul,doubleRight_apply]

theorem bothTrace_left {u : G.Point K} (hu : u ∈ F.U) (x : A) :
    q.bothTrace (G.regularL u x) = G.regularL u (q.bothTrace x) := by
  rw [bothTrace,bothTrace,RootGroups.trace_left _ q.separates,G.regular_inv,
    h.trace_upper hu,G.regular_inv']

theorem bothTrace_right {v : G.Point K} (hv : v ∈ F.U) (x : A) :
    q.bothTrace (G.regularR v x) = G.regularR v (q.bothTrace x) := by
  rw [bothTrace,bothTrace,h.trace_upper hv,G.regular_inv',
    RootGroups.trace_left _ q.separates,G.regular_inv]

end Flag.Data.SectionData
end CharTwo.AffineGroup
