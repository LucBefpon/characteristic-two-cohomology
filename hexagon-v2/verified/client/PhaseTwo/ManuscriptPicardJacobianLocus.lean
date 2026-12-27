import PhaseTwo.ManuscriptPicardJacobianOpen

/-! # The bad locus may be estimated using only failures of differential rank -/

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

theorem quotient_bound {I J : Ideal A} (h : J ≤ I.radical) :
    ringKrullDim (A ⧸ I) ≤ ringKrullDim (A ⧸ J) := by
  let q := Ideal.Quotient.mk I
  let s := Ideal.Quotient.mk J
  have hk (P : PrimeSpectrum (A ⧸ I)) : RingHom.ker s ≤ P.asIdeal.comap q := by
    rw [Ideal.mk_ker]
    refine h.trans ?_
    have hi : I ≤ P.asIdeal.comap q := by
      intro a ha
      change q a ∈ P.asIdeal
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr ha : q a = 0).symm ▸ P.asIdeal.zero_mem
    exact (Ideal.radical_mono hi).trans_eq (Ideal.IsPrime.radical inferInstance)
  let F (P : PrimeSpectrum (A ⧸ I)) : PrimeSpectrum (A ⧸ J) :=
    ⟨(P.asIdeal.comap q).map s,Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hk P)⟩
  have he (P) : (F P).asIdeal.comap s = P.asIdeal.comap q :=
    (Ideal.comap_map_of_surjective s Ideal.Quotient.mk_surjective _).trans (sup_eq_left.mpr (hk P))
  apply Order.krullDim_le_of_strictMono F
  apply Monotone.strictMono_of_injective
  · exact fun _ _ hab => Ideal.map_mono (Ideal.comap_mono hab)
  intro P Q hh
  apply PrimeSpectrum.ext_iff.mpr
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  rw [←he,←he,hh]

variable {r : ℕ}

/-- Reduced closed locus where the differentials of the equations are dependent. -/
def critical (K : Type) [Field K] [Algebra K A] (χ : Fin r → A) :
    Ideal (A ⧸ Ideal.span (Set.range χ)) :=
  ⨅ y : {y : A ⧸ Ideal.span (Set.range χ) →ₐ[K] K //
    ¬ FullRank χ (y.comp (Ideal.Quotient.mkₐ K _))}, RingHom.ker y.val

theorem critical_bound [IsAlgClosed K] [Algebra.FiniteType K A] (G : AffineGroup K A)
    (hs : Rep.InfSmooth K A) (χ : Fin r → A) :
    ringKrullDim ((A ⧸ Ideal.span (Set.range χ)) ⧸ bad K (A ⧸ Ideal.span (Set.range χ))) ≤
    ringKrullDim ((A ⧸ Ideal.span (Set.range χ)) ⧸ critical K χ) := by
  apply quotient_bound
  intro a ha
  apply (Vertex.vanishes_iff_radical K _ _).mp
  intro y hy
  rw [critical,Submodule.mem_iInf] at ha
  exact ha ⟨y,fun h => jacobian_open G hs χ y h hy⟩

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
