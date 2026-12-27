import PhaseTwo.OrbitFieldLengthLift
import PhaseTwo.OrbitFieldRational
import PhaseTwo.SpanOrbit

/-! # Paired rational marks lift to paired geometric marks -/

namespace PhaseTwo.OrbitFieldLength
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField _root_.PhaseTwo.Span
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x) {p : (G.Cone ⧸ I) →ₐ[K] K} {q : (G.Involutions ⧸ J) →ₐ[K] K}
    (h : Paired red (p.comp (Ideal.Quotient.mkₐ K I)) (q.comp (Ideal.Quotient.mkₐ K J)))


include h in
theorem marks :
    ∃ x₀ : Null (G.extendField L),
      (lift f.group.presentation.scalar_quotient q).comp (groupRestrict (red.extendField L) x) =
        (expPoint (red.extendField L) x₀).val.eval ∧
      (lift f.cone.presentation.scalar_quotient p).comp (lieRestrict x) =
        (G.extendField L).model.atVector x₀.val := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  let r := red.extendField L
  let u := lift f.cone.presentation.scalar_quotient p
  let v := lift f.group.presentation.scalar_quotient q
  have he : Paired r (u.comp (quotient x.property)) (v.comp (groupRes r x)) := by
    apply (paired_base red L _ _).mpr
    have hp : (G.scalarCone_extends L red.smooth).point (u.comp (quotient x.property)) =
        (Algebra.ofId K L).comp (p.comp (Ideal.Quotient.mkₐ K I)) :=
      AlgHom.ext fun b => lift_apply f.cone.presentation.scalar_quotient p (Ideal.Quotient.mkₐ K I b)
    have hq : (G.scalarI_extends L).point (v.comp (groupRes r x)) =
        (Algebra.ofId K L).comp (q.comp (Ideal.Quotient.mkₐ K J)) :=
      AlgHom.ext fun b => lift_apply f.group.presentation.scalar_quotient q (Ideal.Quotient.mkₐ K J b)
    rw [hp,hq]
    exact h.map (Algebra.ofId K L)
  obtain ⟨x₀,hx⟩ := (nullPoints (G.extendField L)).surjective (u.comp (quotient x.property))
  change atNull x₀ = u.comp (quotient x.property) at hx
  rw [← hx] at he
  have hy : atE r x₀ = v.comp (groupRes r x) := (exponential r x₀).right he
  refine ⟨x₀,AlgHom.ext fun b => ?_,AlgHom.ext fun a => ?_⟩
  · change (v.comp (groupRes r x)) (Inversion.restrict _ b) = _
    rw [← hy]
    rfl
  change (u.comp (quotient x.property)) ((G.extendField L).polyD.restrict a) = _
  rw [← hx]
  rfl

end
end PhaseTwo.OrbitFieldLength
