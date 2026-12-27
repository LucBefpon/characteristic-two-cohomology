import PhaseTwo.OrbitFieldVertexDegree
import PhaseTwo.OrbitFieldLength

/-! # The identified origins really are paired, including over finite fields -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open CharTwo.AffineGroup.OrbitRank

namespace Forms

theorem mark_iff (p : G.Cone ⧸ I →ₐ[K] K) (q : G.Involutions ⧸ J →ₐ[K] K) :
    Paired red (p.comp (Presentation.restriction K I)) (q.comp (Presentation.restriction K J)) ↔
      ∀ a : f.cone.ring, p a.val = q (f.equiv a).val := by
  constructor
  · intro h a
    obtain ⟨b,rfl⟩ := f.cone.onto a
    rw [f.equiv_apply]
    exact h b
  intro h b
  have he := h (f.cone.fromExt b)
  rw [f.equiv_apply] at he
  exact he

theorem vertex_pair :
    Paired red (f.cone.origin.comp (Presentation.restriction K I))
      (f.group.identity.comp (Presentation.restriction K J)) := by
  let r := red.extendField L
  let z : Null (G.extendField L) := ⟨0,(G.extendField L).local_rsq_zero⟩
  have h : Paired r ((Span.lieOrigin r x).comp (quotient x.property))
      ((Span.groupOne r x).comp (Orbit.groupRes r x)) := by
    have he : (Span.lieOrigin r x).comp (quotient x.property) = coneEval z.val z.property := by
      apply AlgHom.ext
      intro b
      obtain ⟨p,rfl⟩ := (G.extendField L).polyD.restrict_surjective b
      exact Span.lieOrigin_apply r x p
    have hi : (Span.groupOne r x).comp (Orbit.groupRes r x) =
        involutionEval (expPoint r z).val (expPoint r z).property := by
      apply AlgHom.ext
      intro b
      obtain ⟨a,rfl⟩ := Inversion.restrict_surjective (G.extendField L).σ b
      rw [involutionEval_restrict,show (expPoint r z).val = 1 from expPoint_zero r]
      exact Span.groupOne_apply r x a
    rw [he,hi]
    exact exponential r z
  intro a
  apply (algebraMap K L).injective
  rw [AlgHom.comp_apply,AlgHom.comp_apply,← ConeForm.origin_base,← GroupForm.identity_base,
    Presentation.base_res,Presentation.base_res,cone_field,group_field]
  exact h _

theorem vertex_equal : Multiplicity.EqualAt f.group.identity f.cone.origin := by
  let := f.cone.prime
  let e := Multiplicity.reducedVertexTangent f.vertex_surj f.vertex_graded
  refine ⟨⟨(Multiplicity.reducedCongr (GroupForm.identity_ker f.group)).trans
    ((f.reduction.trans e.symm).trans (Multiplicity.reducedCongr f.origin_ker.symm))⟩,
    f.differential.finrank_eq,?_⟩
  exact (OrbitFieldLength.local_invariants f f.vertex_pair).2.2

end Forms
end
end PhaseTwo.OrbitField
