import PhaseTwo.IntegrationCoverNatural

/-! # Representation of the functor of integrated families on reduced algebras -/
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

abbrev Integrated (R : Type) [CommRing R] [Algebra K R] :=
  {v : (G.Cone →ₐ[K] R) × (G.Involutions →ₐ[K] R[X]) //
    LineRing.Integrates red v.1 v.2}

def family (p : Coord red →ₐ[K] R) : Integrated red R :=
  ⟨⟨p.comp (projection red),(mapAlgHom p).comp (polynomial red)⟩,scaled red p⟩

theorem family_natural (p : Coord red →ₐ[K] R) (u : R →ₐ[K] S) :
    (family red (u.comp p)).val =
      (u.comp (family red p).val.1,(mapAlgHom u).comp (family red p).val.2) := by
  refine Prod.ext rfl (AlgHom.ext fun b => ?_)
  change (polynomial red b).map (u.comp p).toRingHom =
    ((polynomial red b).map p.toRingHom).map u.toRingHom
  rw [Polynomial.map_map]
  rfl

variable [IsReduced R]

theorem represents : Function.Bijective (family red (R := R)) := by
  refine ⟨fun _ _ h => unique red (congrArg (fun z : Integrated red R => z.val.1) h),?_⟩
  rintro ⟨⟨p,q⟩,h⟩
  have hp := (LineRing.integrates_iff red p q).mp h
  obtain ⟨w,hw,_⟩ := lifts red hp
  have hm := LineRing.mapped red _ (paired red) w
  rw [hw] at hm
  exact ⟨w,Subtype.ext (Prod.ext hw (hm.right hp))⟩

theorem image [PerfectRing R 2] (p : Coord red →ₐ[K] R) :
    p.comp (evaluation red) = points red R (p.comp (projection red)) :=
  ((points_iff red _ _).mpr ((match_pair red).map p)).symm

theorem first_perfect [PerfectRing R 2] :
    Function.Bijective (fun u : Coord red →ₐ[K] R => u.comp (projection red)) := by
  refine ⟨fun _ _ h => unique red h,fun p =>
    ((lift_iff red p).mpr (LineRing.perfect red p)).exists⟩

theorem second_perfect [PerfectRing R 2] :
    Function.Bijective (fun u : Coord red →ₐ[K] R => u.comp (evaluation red)) := by
  simp only [image]
  exact (points red R).bijective.comp (first_perfect red)

end
end PhaseTwo.IntegrationCover
