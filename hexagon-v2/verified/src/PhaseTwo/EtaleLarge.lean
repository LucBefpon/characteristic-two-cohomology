import PhaseTwo.EtaleSmall

/-!
# Lifting over nilpotent ideals in every universe
-/
namespace PhaseTwo.Etale
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 680000

universe u
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    {B : Type u} [CommRing B] [Algebra R B]

theorem enlarge
    (small : ∀ ⦃U : Type⦄ [CommRing U] [Algebra R U] (J : Ideal U), IsNilpotent J →
      Function.Bijective ((Ideal.Quotient.mkₐ R J).comp : (S →ₐ[R] U) → S →ₐ[R] U ⧸ J))
    (I : Ideal B) (hn : IsNilpotent I) :
    Function.Bijective ((Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] B) → S →ₐ[R] B ⧸ I) := by
  constructor
  · intro a b hab
    obtain ⟨U,_,_,l,hl,ha,hb⟩ := small_pair R a b
    obtain ⟨w,rfl⟩ := pull_map hl a ha
    obtain ⟨v,rfl⟩ := pull_map hl b hb
    obtain ⟨g,hg,he⟩ := quotient_pull l I
    have hv : w = v := by
      apply (small _ (pull_nil hl hn)).injective
      apply AlgHom.ext
      intro s
      apply hg
      have h (u : U) : g (Ideal.Quotient.mkₐ R (I.comap l) u) =
          Ideal.Quotient.mkₐ R I (l u) := DFunLike.congr_fun he u
      rw [AlgHom.comp_apply,AlgHom.comp_apply,h,h]
      exact DFunLike.congr_fun hab s
    rw [hv]
  intro a
  choose b hb using fun s => Ideal.Quotient.mkₐ_surjective R I (a s)
  obtain ⟨U,_,_,l,hl,ha,_⟩ := small_pair R b b
  obtain ⟨g,hg,he⟩ := quotient_pull l I
  have hr (s : S) : a s ∈ g.range := by
    obtain ⟨u,hu⟩ := ha s
    refine ⟨Ideal.Quotient.mkₐ R (I.comap l) u,(DFunLike.congr_fun he u).trans ?_⟩
    change l u = b s at hu
    rw [AlgHom.comp_apply,hu,hb]
  obtain ⟨w,hw⟩ := pull_map hg a hr
  obtain ⟨v,hv⟩ := (small _ (pull_nil hl hn)).surjective w
  exact ⟨l.comp v, by rw [← AlgHom.comp_assoc,← he,AlgHom.comp_assoc,hv,hw]⟩

theorem Certificate.bijective {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {f : R →ₐ[K] S} (H : Certificate f) :
    letI := f.toRingHom.toAlgebra
    ∀ ⦃B : Type u⦄ [CommRing B] [Algebra R B] (I : Ideal B), IsNilpotent I →
      Function.Bijective ((Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] B) → S →ₐ[R] B ⧸ I) := by
  let := f.toRingHom.toAlgebra
  intro B _ _ I hI
  exact enlarge (Lifts.relative H.lifts) I hI


end
end PhaseTwo.Etale

