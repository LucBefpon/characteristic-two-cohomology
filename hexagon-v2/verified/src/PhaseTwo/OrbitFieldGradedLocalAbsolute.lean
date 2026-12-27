import PhaseTwo.OrbitFieldGradedLocalIso

/-! # Canonical homogeneous isomorphisms over K under the criterion of Theorem D -/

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


variable {e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I}

theorem Integrates.full (he : Integrates red e) :
    Cone.Comparison (gradedArrow (he.marks.mp h)) ∧
      Function.Bijective (gradedArrow (he.marks.mp h)) := by
  have := (profile f h).domain
  have ht := graded_bijective (he.marks.mp h)
  exact ⟨⟨gradedIso_preserves (he.marks.mp h),ht.surjective,inferInstance,fun x hx => by
    rw [ht.injective (hx.trans (map_zero _).symm),zero_pow (by decide : (2:ℕ) ≠ 0)]⟩,ht⟩

theorem Integrates.scalar (he : Integrates red e) (M : Type) [Field M] [Algebra K M] :
    Comparison (scaleIso M (gradedIso (he.marks.mp h))).toAlgHom := by
  have := (profile_scalar f h M).domain
  let s := scaleIso M (gradedIso (he.marks.mp h))
  exact ⟨s.surjective,inferInstance,fun x hx => by
    rw [s.injective (hx.trans (map_zero s).symm),zero_pow (by decide : (2:ℕ) ≠ 0)],
    scaleIso_graded (he.marks.mp h),s.injective.injOn⟩

theorem Integrates.domain (he : Integrates red e) :
    GeometricDomain K (Tangent (RingHom.ker q)) := by
  intro M _ _
  have := (profile_scalar f h M).domain
  let s := scaleIso M (gradedIso (he.marks.mp h))
  exact s.injective.isDomain s

/-- The marked integration, every finite-order neighborhood and the entire
graded tangent ring over K. The comparison here is an isomorphism before reduction. -/
theorem absolute_graded (ha : DerivedCover.Absolute red) :
    ∃! e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I,
      Integrates red e ∧ RationalIso f.group.presentation.action f.cone.presentation.action e ∧
      ∃ he : p.comp e.toAlgHom = q,
        (∀ r, gradedIso he '' (piece K (RingHom.ker q) r : Set _) =
          (piece K (RingHom.ker p) r : Set _)) ∧
        (∀ r, ∃ t : Jets q r ≃ₐ[K] Jets p r, ∀ a, t (jet q r a) = jet p r (e a)) ∧
        GeometricDomain K (Tangent (RingHom.ker q)) := by
  obtain ⟨e,⟨he,hr⟩,_⟩ := integration f ha
  let hm := he.marks.mp h
  exact ⟨e,⟨he,hr,hm,gradedIso_image hm,jet_equiv hm,he.domain f h⟩,
    fun _ hu => hu.1.unique he f.cone.prime⟩

end
end PhaseTwo.OrbitFieldGradedLocal
