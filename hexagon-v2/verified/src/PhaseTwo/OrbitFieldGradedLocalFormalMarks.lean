import PhaseTwo.OrbitFieldGradedLocalFormal

/-! # Formal local consequences over arbitrary fields, including imperfect fields -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField _root_.PhaseTwo.Span
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x) {p : (G.Cone ⧸ I) →ₐ[K] K} {q : (G.Involutions ⧸ J) →ₐ[K] K}
    (h : Paired red (p.comp (Ideal.Quotient.mkₐ K I)) (q.comp (Ideal.Quotient.mkₐ K J)))
include f h

theorem formal_marks
    (ht : Regular p ∨ Regular q ∨ ∃ e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I, Integrates red e) :
    LocalIso q p ∧ GeometricDomain K (Tangent (RingHom.ker q)) ∧
      ∃ s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p), Formal s := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  rw [regular_iff f h,← or_assoc,or_self] at ht
  rcases ht with hp | ⟨e,he⟩
  · obtain ⟨s,hs⟩ := regular_graded f h hp
    have hr := regular_formal ((regular_iff f h).mpr hp) hp hs
    exact ⟨hr.2.1.localIso,regular_domain f h hp,s,hr⟩
  have hr := formal_equiv (he.marks.mp h)
  exact ⟨hr.2.1.localIso,he.domain f h,_,hr⟩

theorem dense_formal
    (hd : Orbit.ideal (G.coneAction red.smooth) (p.comp (Ideal.Quotient.mkₐ K I)) = I ∨
          Orbit.ideal (G.involutionAction red.smooth) (q.comp (Ideal.Quotient.mkₐ K J)) = J) :
    LocalIso q p ∧ GeometricDomain K (Tangent (RingHom.ker q)) ∧
    (∀ e : piece K (RingHom.ker q) 1 ≃ₗ[K] piece K (RingHom.ker p) 1,
       ∃! s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p),
         Formal s ∧ ∀ a : piece K (RingHom.ker q) 1, s a.val = (e a).val) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  have hp := dense_regular f h hd
  have hq := (regular_iff f h).mpr hp
  obtain ⟨hl,ht,_⟩ := formal_marks f h (.inl hp)
  refine ⟨hl,ht,fun e => ?_⟩
  obtain ⟨s,⟨hs,hse⟩,k⟩ := linear_iso hq hp e
  exact ⟨s,⟨regular_formal hq hp hs,hse⟩,fun t hu => k t ⟨hu.1.1,hu.2⟩⟩

/-- Pointwise integration on the extended closure, with no descent
assumption on the given geometric isomorphism. -/
theorem geometric_formal (M : Type) [Field M] [Algebra K M] [CharP M 2] [IsAlgClosed M]
    (hM : ∃ e : ((G.extendField M).Involutions ⧸ (J.map (G.scalarI M))) ≃ₐ[M]
      ((G.extendField M).Cone ⧸ (I.map (G.scalarCone M red.smooth))),
        PointIntegration (red.extendField M) e.toAlgHom) :
    ∃! e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I,
      Integrates red e ∧ RationalIso f.group.presentation.action f.cone.presentation.action e ∧
      ∃ he : p.comp e.toAlgHom = q, Formal (gradedIso he) ∧
        GeometricDomain K (Tangent (RingHom.ker q)) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  obtain ⟨e,he,k⟩ := (geometric_integration_iff f M).mp hM
  let hm := he.marks.mp h
  exact ⟨e,⟨he,he.rational f,hm,formal_equiv hm,he.domain f h⟩,fun t ht => k t ht.1⟩

end
end PhaseTwo.OrbitFieldGradedLocal
