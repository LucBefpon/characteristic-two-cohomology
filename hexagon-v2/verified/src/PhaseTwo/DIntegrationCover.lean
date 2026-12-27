import PhaseTwo.IntegrationCoverFunctor

/-!
# A common finite equivariant cover carrying the universal additive line

The three arrows are finite universal homeomorphisms. This space represents
the functor of integrated families on reduced algebras. Its formation
commutes even with inseparable extension of the ground field.
-/
namespace PhaseTwo.IntegrationCover
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)

structure Projection {B : Type} [CommRing B] [Algebra K B] (X : G.AlgebraAction B)
    (i : B →ₐ[K] Coord red) : Prop where
  equivariant : X.Equivariant (action red) i
  injective : Function.Injective i
  finite : i.Finite
  universal : SquareCover.Universal i.toRingHom
  square : ∀ z : Coord red, ∃ a, i a = z^2

def ScalarCompatible : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2],
    letI := Algebra.compHom (Coord (red.extendField L)) (algebraMap K L)
    letI := IsScalarTower.of_compHom K L (Coord (red.extendField L))
    ∃ h : Scalar.Extends K L (scalar red L).toRingHom,
      FieldTest.Compatible h (action red) (action (red.extendField L)) ∧
      (∀ a, scalar red L (projection red a) = projection (red.extendField L)
        (G.scalarCone L red.smooth a)) ∧
      (∀ b, scalar red L (evaluation red b) = evaluation (red.extendField L) (G.scalarI L b)) ∧
      (∀ a, scalar red L (quotient red a) = quotient (red.extendField L) (G.scalarExt L a)) ∧
      ∀ b, (polynomial red b).map (scalar red L).toRingHom =
        polynomial (red.extendField L) (G.scalarI L b)

theorem scalar_all : ScalarCompatible red := by
  intro L _ _ _
  let := Algebra.compHom (Coord (red.extendField L)) (algebraMap K L)
  let := IsScalarTower.of_compHom K L (Coord (red.extendField L))
  exact ⟨scalar_extends red L,scalar_compatible red L,scalar_projection red L,
    scalar_evaluation red L,scalar_quotient red L,scalar_polynomial red L⟩

structure Statement : Prop where
  finiteType : Algebra.FiniteType K (Coord red)
  domain : IsDomain (Coord red)
  geometricallyReduced : ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R],
    IsReduced (R ⊗[K] Coord red)
  lie : Projection red (G.coneAction red.smooth) (projection red)
  group : Projection red (G.involutionAction red.smooth) (evaluation red)
  fixed : Projection red G.extAction (quotient red)
  paired : Paired red (projection red) (evaluation red)
  line : LineRing.Integrates red (projection red) (polynomial red)
  equivariant : ∀ (R : Type) [CommRing R] [Algebra K R] (p : Coord red →ₐ[K] R)
    (g : G.Point R) (t : R), atTime red ((action red).point p g) t =
      (G.involutionAction red.smooth).point (atTime red p t) g
  represents : ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R],
    Function.Bijective (family red (R := R))
  perfect : ∀ (R : Type) [CommRing R] [Algebra K R] [IsReduced R] [PerfectRing R 2],
    Function.Bijective (fun u : Coord red →ₐ[K] R => u.comp (projection red)) ∧
    Function.Bijective (fun u : Coord red →ₐ[K] R => u.comp (evaluation red)) ∧
    ∀ p : Coord red →ₐ[K] R, p.comp (evaluation red) = points red R (p.comp (projection red))
  base : ScalarCompatible red
  criterion : List.TFAE [DerivedCover.Absolute red, Function.Bijective (projection red),
    Function.Bijective (evaluation red), ∃! q, LineRing.Integrates red (AlgHom.id K G.Cone) q]

end
end PhaseTwo.IntegrationCover

namespace PhaseTwo
open CharTwo CharTwo.AffineGroup IntegrationCover
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem theoremD_integration_cover (red : G.Reductive) : IntegrationCover.Statement red := by
  refine ⟨finite_type red,domain red,fun R _ _ _ => tensor_reduced red R,
    ⟨projection_equivariant red,injective red,IntegrationCover.finite red,universal red,exponent red⟩,
    ⟨evaluation_equivariant red,evaluation_injective red,finite_evaluation red,
      universal_evaluation red,fun z => ⟨_,evaluation_sq red z⟩⟩,
    ⟨quotient_equivariant red,quotient_injective red,finite_quotient red,
      universal_quotient red,fun z => ⟨_,quotient_sq red z⟩⟩,
    match_pair red,polynomial_spec red,fun _ _ _ => atTime_equivariant red,
    fun _ _ _ _ => represents red,
    fun _ _ _ _ _ => ⟨first_perfect red,second_perfect red,image red⟩,scalar_all red,?_⟩
  let := G.polyD.cone_reduced
  tfae_have 2 ↔ 1 := trivial_iff red
  tfae_have 3 ↔ 1 := evaluation_iff red
  tfae_have 2 ↔ 4 := LineRing.trivial_iff red (AlgHom.id K G.Cone)
  tfae_finish

end PhaseTwo
