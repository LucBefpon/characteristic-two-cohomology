import PhaseTwo.OrbitFieldGradedLocalSmoothForm
import PhaseTwo.OrbitFieldGradedLocalAbsolute

/-! # Ground-field comparison of the full graded tangent rings at regular marks -/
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

theorem regular_iff : Regular q ↔ Regular p := by
  unfold Regular
  rw [(OrbitFieldLength.local_invariants f h).2.1,OrbitFieldLength.tangent f h]

theorem regular_graded (hp : Regular p) :
    Cone.Equivalent K (RingHom.ker q) (RingHom.ker p) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := (point_rational q).finite_piece 1
  let := (point_rational p).finite_piece 1
  have hd := (Cone.first_rank q).trans ((OrbitFieldLength.tangent f h).trans (Cone.first_rank p).symm)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd
  obtain ⟨u,hu,_⟩ := linear_iso ((regular_iff f h).mpr hp) hp e
  exact ⟨u,hu.1⟩

theorem regular_domain (hp : Regular p) : GeometricDomain K (Tangent (RingHom.ker q)) := by
  intro M _ _
  have := (profile_scalar f h M).domain
  obtain ⟨u,_⟩ := regular_graded f h hp
  exact (scaleIso M u).injective.isDomain (scaleIso M u)

theorem dense_regular
    (hd : Orbit.ideal (G.coneAction red.smooth) (p.comp (Ideal.Quotient.mkₐ K I)) = I ∨
          Orbit.ideal (G.involutionAction red.smooth) (q.comp (Ideal.Quotient.mkₐ K J)) = J) :
    Regular p := by
  have sep := (G.extendField L).separating_of_smooth (red.extendField L).smooth
  rcases hd with hd | hd
  · let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
    let := lie_finite (red.extendField L) x
    let := coord_domain (red.extendField L) x
    exact regular_form sep f.cone.presentation p hd
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := group_finite (red.extendField L) x
  let := group_domain (red.extendField L) x
  exact (regular_iff f h).mp (regular_form sep f.group.presentation q hd)

theorem dense_graded
    (hd : Orbit.ideal (G.coneAction red.smooth) (p.comp (Ideal.Quotient.mkₐ K I)) = I ∨
          Orbit.ideal (G.involutionAction red.smooth) (q.comp (Ideal.Quotient.mkₐ K J)) = J) :
    Cone.Equivalent K (RingHom.ker q) (RingHom.ker p) ∧
      GeometricDomain K (Tangent (RingHom.ker q)) :=
  ⟨regular_graded f h (dense_regular f h hd),regular_domain f h (dense_regular f h hd)⟩

end
end PhaseTwo.OrbitFieldGradedLocal
