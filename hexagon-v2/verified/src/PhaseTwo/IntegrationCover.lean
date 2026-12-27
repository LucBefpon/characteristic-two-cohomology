import PhaseTwo.LineRingBase

/-!
# A finite parameter space of geometric integration

The point of the cone is allowed to vary, and the whole polynomial,
including every coefficient, must be defined over its parameter algebra.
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

abbrev Coord := LineRing.Cover red (AlgHom.id K G.Cone)
def projection : G.Cone →ₐ[K] Coord red := LineRing.toCover red (AlgHom.id K G.Cone)

theorem finite : (projection red).Finite := LineRing.finite red _

theorem injective : Function.Injective (projection red) :=
  letI := G.polyD.cone_reduced
  LineRing.injective red _

theorem exponent (z : Coord red) : ∃ a, projection red a = z^2 :=
  LineRing.exponent red _ z

theorem universal : SquareCover.Universal (projection red).toRingHom :=
  LineRing.universal red _

theorem domain : IsDomain (Coord red) :=
  letI := (domains red).1
  RootExtension.domain K _

theorem universal_property [IsReduced R] (p : G.Cone →ₐ[K] R) :
    (∃! w : Coord red →ₐ[K] R, w.comp (projection red) = p) ↔
      ∃! q, LineRing.Integrates red p q :=
  LineRing.universal_property red _ p

theorem lift_iff [IsReduced R] (p : G.Cone →ₐ[K] R) :
    (∃! w : Coord red →ₐ[K] R, w.comp (projection red) = p) ↔
      ∃! q, Paired red (LineRing.ray p) q :=
  (universal_property red p).trans (LineRing.unique_iff red p)

theorem unique [IsReduced R] {w u : Coord red →ₐ[K] R}
    (h : w.comp (projection red) = u.comp (projection red)) : w = u :=
  RootExtension.unique _ h

theorem lifts [IsReduced R] {p : G.Cone →ₐ[K] R} {q : G.Involutions →ₐ[K] R[X]}
    (h : Paired red (LineRing.ray p) q) :
    ∃! w : Coord red →ₐ[K] R, w.comp (projection red) = p :=
  (lift_iff red p).mpr ⟨q,h,fun _ hy => hy.right h⟩

theorem line : ∃! q, LineRing.Integrates red (projection red) q :=
  letI := G.polyD.cone_reduced
  LineRing.cover_line red (AlgHom.id K _)

def polynomial : G.Involutions →ₐ[K] (Coord red)[X] := (line red).exists.choose

theorem polynomial_spec : LineRing.Integrates red (projection red) (polynomial red) :=
  (line red).exists.choose_spec

theorem paired : Paired red (LineRing.ray (projection red)) (polynomial red) :=
  letI := domain red
  (LineRing.integrates_iff red _ _).mp (polynomial_spec red)

theorem trivial_iff : Function.Bijective (projection red) ↔ DerivedCover.Absolute red := by
  let := (domains red).1
  change Function.Bijective (LineRing.toCover red (AlgHom.id K G.Cone)) ↔ _
  rw [LineRing.trivial_iff,LineRing.unique_iff]
  constructor
  · rintro ⟨q,h,_⟩
    have e := h.map (LineRing.sample (AlgHom.id K G.Cone) 1)
    rw [LineRing.ray_one] at e
    exact (all_forward_iff red).mp fun _ _ _ _ p =>
      ⟨_,e.map p,fun _ hw => hw.right (e.map p)⟩
  exact fun h => all_forward red h _ _

end
end PhaseTwo.IntegrationCover
