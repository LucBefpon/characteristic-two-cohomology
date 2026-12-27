import PhaseTwo.ManuscriptLateProduct
import PhaseTwo.ManuscriptLateEtaleGroup

/-! # Theorem 12.6, the square-one scheme of a direct product -/
namespace PhaseTwo.ManuscriptLate.Product
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] (G : AffineGroup K A) (H : AffineGroup K B)

def points (R : Type) [CommRing R] [Algebra K R] :
    (prodGroup G H).Point R ≃* G.Point R × H.Point R :=
  (prodCoordinates G H).points R

theorem point_ext {x y : (prodGroup G H).Point R}
    (h : (fstHom G H).point x = (fstHom G H).point y)
    (h' : (sndHom G H).point x = (sndHom G H).point y) : x = y :=
  (points G H R).injective (Prod.ext h h')

theorem group_pair : Pairing (fstHom G H).pull (sndHom G H).pull := by
  intro S _ _ a b
  obtain ⟨u,hu⟩ := (points G H S).surjective (⟨a⟩,⟨b⟩)
  refine ⟨u.eval,⟨congrArg (fun z => z.1.eval) hu,congrArg (fun z => z.2.eval) hu⟩,?_⟩
  rintro p ⟨ha,hb⟩
  apply congrArg Point.eval (a₁ := (⟨p⟩ : (prodGroup G H).Point S))
  apply (points G H S).injective
  rw [hu]
  exact Prod.ext (Point.ext ha) (Point.ext hb)

theorem group_test (p : A ⊗[K] B →ₐ[K] R) :
    Inversion.equations (prodGroup G H).σ ≤ RingHom.ker p ↔
      Inversion.equations G.σ ≤ RingHom.ker (p.comp (fstHom G H).pull) ∧
        Inversion.equations H.σ ≤ RingHom.ker (p.comp (sndHom G H).pull) := by
  let x : (prodGroup G H).Point R := ⟨p⟩
  change Inversion.equations (prodGroup G H).σ ≤ RingHom.ker x.eval ↔
    Inversion.equations G.σ ≤ RingHom.ker ((fstHom G H).point x).eval ∧
    Inversion.equations H.σ ≤ RingHom.ker ((sndHom G H).point x).eval
  rw [raw_group_test,raw_group_test,raw_group_test,← map_pow,← map_pow]
  exact ⟨fun h => by rw [h,map_one,map_one]; exact ⟨rfl,rfl⟩,
    fun h => point_ext G H (h.1.trans (map_one _).symm) (h.2.trans (map_one _).symm)⟩

theorem group_reduced_iff [IsAlgClosed K] [Algebra.FiniteType K B] :
    IsReduced ((A ⊗[K] B) ⧸ Inversion.equations (prodGroup G H).σ) ↔
      IsReduced (A ⧸ Inversion.equations G.σ) ∧ IsReduced (B ⧸ Inversion.equations H.σ) := by
  obtain ⟨u,v,hp⟩ := quotient_pair (group_pair G H) (fun p => group_test G H p)
  exact pair_reduced hp (EtalePower.evaluate (x := (1 : (prodGroup G H).Point K)) (one_pow _))

end
end PhaseTwo.ManuscriptLate.Product
