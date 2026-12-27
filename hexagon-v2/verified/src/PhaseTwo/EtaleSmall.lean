import PhaseTwo.EtalePresentation

/-!
# Reducing arbitrary test rings to the universe of the source
-/
namespace PhaseTwo.Etale
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 680000

universe u
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    {B : Type u} [CommRing B] [Algebra R B]

theorem quotient_embedding (l : T →ₐ[R] B) (J : Ideal T) (h : J = RingHom.ker l) :
    ∃ g : (T ⧸ J) →ₐ[R] B, Function.Injective g ∧ g.comp (Ideal.Quotient.mkₐ R J) = l := by
  subst J
  let g := Ideal.Quotient.liftₐ (RingHom.ker l) l (fun _ hx => hx)
  refine ⟨g,(RingHom.injective_iff_ker_eq_bot _).mpr ?_,rfl⟩
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ x
  exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

theorem small_pair (R : Type) [CommRing R] [Algebra R B] {X : Type} (a b : X → B) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra R U) (l : U →ₐ[R] B), Function.Injective l ∧
      (∀ x, a x ∈ l.range) ∧ (∀ x, b x ∈ l.range) := by
  let e : MvPolynomial (X ⊕ X) R →ₐ[R] B := MvPolynomial.aeval (Sum.elim a b)
  obtain ⟨l,hl,he⟩ := quotient_embedding e _ rfl
  refine ⟨_,_,_,l,hl,fun x => ⟨Ideal.Quotient.mkₐ R _ (MvPolynomial.X (.inl x)),?_⟩,
    fun x => ⟨Ideal.Quotient.mkₐ R _ (MvPolynomial.X (.inr x)),?_⟩⟩
  · change (l.comp (Ideal.Quotient.mkₐ R (RingHom.ker e))) (MvPolynomial.X (.inl x)) = a x
    rw [he]
    dsimp only [e]
    rw [MvPolynomial.aeval_X]
    rfl
  change (l.comp (Ideal.Quotient.mkₐ R (RingHom.ker e))) (MvPolynomial.X (.inr x)) = b x
  rw [he]
  dsimp only [e]
  rw [MvPolynomial.aeval_X]
  rfl

theorem pull_nil {l : T →ₐ[R] B} (hl : Function.Injective l) {I : Ideal B}
    (hn : IsNilpotent I) : IsNilpotent (I.comap l) := by
  obtain ⟨n,hn⟩ := hn
  refine ⟨n,(Ideal.map_eq_bot_iff_of_injective hl).mp ?_⟩
  rw [Ideal.map_pow]
  exact le_bot_iff.mp ((Ideal.pow_right_mono (Ideal.map_comap_le (f := l) (K := I)) n).trans hn.le)

theorem quotient_pull (l : T →ₐ[R] B) (I : Ideal B) :
    ∃ g : (T ⧸ I.comap l) →ₐ[R] B ⧸ I, Function.Injective g ∧
      g.comp (Ideal.Quotient.mkₐ R (I.comap l)) = (Ideal.Quotient.mkₐ R I).comp l := by
  apply quotient_embedding
  ext t
  change l t ∈ I ↔ Ideal.Quotient.mk I (l t) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]

theorem pull_map {l : T →ₐ[R] B} (hl : Function.Injective l) (v : S →ₐ[R] B)
    (hv : ∀ s, v s ∈ l.range) : ∃ w : S →ₐ[R] T, l.comp w = v := by
  let e := AlgEquiv.ofInjective l hl
  let u := v.codRestrict _ hv
  exact ⟨e.symm.toAlgHom.comp u, AlgHom.ext fun s =>
    congrArg Subtype.val (e.apply_symm_apply (u s))⟩


end
end PhaseTwo.Etale

