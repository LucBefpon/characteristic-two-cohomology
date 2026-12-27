import PhaseTwo.ManuscriptPicardJacobianLocus

/-! # The upper bound on dimension follows from one point of full rank -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}
namespace Depth

open OrbitRank OrbitFieldGradedLocal Module Multiplicity

variable {r : ℕ}

theorem affine_tangent_bound [IsAlgClosed K] [Algebra.FiniteType K B] [IsDomain B] (x : B →ₐ[K] K) :
    ringKrullDim B ≤ finrank K (tangentSpace x) := by
  let := RingHom.ker_isMaximal_of_surjective x (point_surj x)
  let := (point_rational x).finite_piece 1
  let b := finBasis K (piece K (RingHom.ker x) 1)
  have h := local_le_tangent x
  rw [Local.closed_point_dim K] at h
  refine h.trans ((ringKrullDim_le_of_surjective (evaluate x b).toRingHom
    (evaluate_surjective x b)).trans_eq ?_)
  rw [ABDimension.polynomial_dimension,Nat.card_fin,Cone.first_rank]

def gradient (χ : Fin r → A) (x : A →ₐ[K] K) : tangentSpace x →ₗ[K] (Fin r → K) where
  toFun v i := v.val (χ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fibre_injection {q : A →ₐ[K] B} (hq : Function.Surjective q) (x : B →ₐ[K] K)
    {χ : Fin r → A} (he : ∀ i, q (χ i) = 0) :
    ∃ d : tangentSpace x →ₗ[K] (gradient χ (x.comp q)).ker, Function.Injective d := by
  let d : tangentSpace x →ₗ[K] (gradient χ (x.comp q)).ker :=
    (differential q x).codRestrict _ (by
      intro v
      apply LinearMap.mem_ker.mpr
      funext i
      change v.val (q (χ i)) = 0
      rw [he,map_zero])
  refine ⟨d,?_⟩
  intro v w h
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := hq b
  exact congrArg (fun z : (gradient χ (x.comp q)).ker => z.val.val a) h

theorem rank_inequality {V W U : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U]
    [Module.Finite K V] [Module.Finite K W] (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    ∀ d : U →ₗ[K] f.ker, Function.Injective d → finrank K W + finrank K U ≤ finrank K V := by
  intro d hd
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at h
  exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hd) _).trans_eq h

theorem fibre_bound [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain B]
    (G : AffineGroup K A) {q : A →ₐ[K] B} (hq : Function.Surjective q) (x : B →ₐ[K] K)
    {χ : Fin r → A} (he : ∀ i, q (χ i) = 0) (hr : FullRank χ (x.comp q)) :
    (r : WithBot ℕ∞) + ringKrullDim B ≤ finrank K G.lie := by
  let := Algebra.FiniteType.of_surjective q hq
  let := finite_tangent (x.comp q)
  obtain ⟨d,hd⟩ := fibre_injection hq x he
  have ht : Function.Surjective (gradient χ (x.comp q)) := by
    intro c
    obtain ⟨v,hv⟩ := hr c
    exact ⟨v,funext hv⟩
  have h := rank_inequality (K := K) (V := tangentSpace (x.comp q)) (W := Fin r → K)
    (U := tangentSpace x) (gradient χ (x.comp q)) ht d hd
  rw [finrank_pi,Fintype.card_fin] at h
  rw [(tangentTranslate (⟨x.comp q⟩ : G.Point K)).finrank_eq]
  refine (add_le_add_right (affine_tangent_bound x) _).trans ?_
  rw [←Nat.cast_add]
  exact Nat.cast_le.mpr h

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
