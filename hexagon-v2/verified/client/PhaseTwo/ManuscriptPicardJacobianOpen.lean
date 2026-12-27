import PhaseTwo.ManuscriptPicardJacobianStep

/-!
# Smoothness on the locus of independent derivatives

This uses the lifting property over every square-zero extension.
-/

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

open Chart Rep OrbitFieldGradedLocal CharTwo.ExtensionA204.IntegrationDischarge

variable {r : ℕ}

theorem jacobian_smooth (hs : InfSmooth K A) (χ : Fin r → A) (D : Fin r → Derivation K A A) :
    InfSmooth K (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range χ))
      (Jacobian χ D).det)) := by
  let I := Ideal.span (Set.range χ)
  let q := Ideal.Quotient.mkₐ K I
  let t := q (Jacobian χ D).det
  change InfSmooth K (Localization.Away t)
  intro R S _ _ _ _ p hp h f
  let y := f.comp (loc K t)
  have hu : IsUnit (y t) := (loc_unit K t).map f
  obtain ⟨g,hg⟩ := hs p hp h (y.comp q)
  have hu' : IsUnit (g (Jacobian χ D).det) := by
    apply unit_small hp h
    rw [←AlgHom.comp_apply,hg]
    exact hu
  have hb (i : Fin r) : p (g (χ i)) = 0 := by
    rw [←AlgHom.comp_apply,hg,AlgHom.comp_apply,show q (χ i) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)),map_zero]
  obtain ⟨z,hz,hi⟩ := solve_jacobian h g χ D hu' hb
  let w := Ideal.Quotient.liftₐ I z (fun _ ha => hi ha)
  have hw : p.comp w = y := by
    apply AlgHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    exact DFunLike.congr_fun (hz.trans hg) a
  have ht : IsUnit (w t) := unit_small hp h (by rw [← AlgHom.comp_apply,hw]; exact hu)
  exact ⟨awayLiftAlgHom w ht,loc_ext (by rw [AlgHom.comp_assoc,loc_eval]; exact hw)⟩

theorem jacobian_open (G : AffineGroup K A) (hs : InfSmooth K A)
    (χ : Fin r → A) (y : A ⧸ Ideal.span (Set.range χ) →ₐ[K] K)
    (h : FullRank χ (y.comp (Ideal.Quotient.mkₐ K _))) :
    ¬ bad K (A ⧸ Ideal.span (Set.range χ)) ≤ RingHom.ker y := by
  obtain ⟨D,hD⟩ := invertible_jacobian G h
  intro hh
  exact one_ne_zero (hD.symm.trans (hh (Ideal.subset_span (jacobian_smooth hs χ D))))

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
