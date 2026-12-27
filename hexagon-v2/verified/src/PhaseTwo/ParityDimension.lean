import PhaseTwo.ParityCut
import CharTwo.FamilyFieldsSplitting
import Mathlib.RingTheory.FiniteStability
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Dimension of an affine domain with a principal maximal ideal

Extend scalars to an algebraic closure and choose a component over
the generic point. Incomparability bounds the lengths of local chains
on this component. The affine dimension theorem over the closure
now gives the global bound, also over the original imperfect field.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false

variable {A B : Type} [CommRing A] [CommRing B]

theorem principal_height [IsNoetherianRing A] (t : A)
    (hm : (Ideal.span {t}).IsPrime) (p q : Ideal A) [p.IsPrime] [q.IsPrime]
    (hp : p < q) (hq : q < Ideal.span {t}) : False := by
  have h : t ∉ q := fun ht => hq.not_ge ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  apply hp.not_ge
  apply Local.height_one hp.le hq.le t h
  rw [sup_eq_right.mpr (hp.le.trans hq.le)]
  exact ⟨⟨hm,le_rfl⟩,fun _ H _ => H.2⟩

theorem component_dimension [IsNoetherianRing A] [Algebra A B] [Algebra.IsIntegral A B]
    (t : A) (hm : (Ideal.span {t}).IsPrime)
    (M : Ideal B) [M.IsPrime] (he : Ideal.under A M = Ideal.span {t}) :
    ¬ (↑(2 : ℕ) ≤ ringKrullDim (Localization.AtPrime M)) := by
  intro h
  obtain ⟨p,hp,hl⟩ := (Local.le_at_dim_iff M).mp h
  let i : Fin (p.length + 1) := ⟨1,by omega⟩
  have h₀ : p.head < p i := p.strictMono (show (0 : ℕ) < i.val from Nat.zero_lt_one)
  have h₁ : p i < p.last := p.strictMono (show i.val < p.length from by unfold i; simp [hp])
  have f := Ideal.IsIntegral.under_lt_under (R := A)
    (I := p.head.asIdeal) (J := (p i).asIdeal) h₀
  have g := Ideal.IsIntegral.under_lt_under (R := A)
    (I := (p i).asIdeal) (J := M) (lt_of_lt_of_le h₁ hl)
  rw [he] at g
  exact principal_height t hm _ _ f g

theorem dimension_maximal [IsDomain B] (hd : ¬ (↑(2 : ℕ) ≤ ringKrullDim B))
    (Q : Ideal B) [hQ : Q.IsPrime] (hq : Q ≠ ⊥) : Q.IsMaximal := by
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  by_cases he : Q = M
  · rwa [he]
  let p : LTSeries (PrimeSpectrum B) := RelSeries.singleton _ ⟨M,inferInstance⟩
  let q : LTSeries (PrimeSpectrum B) := p.cons ⟨Q,hQ⟩ (lt_of_le_of_ne hle he)
  have l : (⟨⊥,inferInstance⟩ : PrimeSpectrum B) < q.head := by
    rw [show q.head = _ from RelSeries.head_cons _ _ _]
    exact (show (⊥ : Ideal B) < Q from bot_lt_iff_ne_bot.mpr hq)
  exact (hd (Order.le_krullDim_iff.mpr ⟨q.cons _ l,rfl⟩)).elim

theorem component_maximal (E : Type) [Field E] [IsAlgClosed E]
    [IsNoetherianRing A] (B : Type) [CommRing B] [IsDomain B] [Algebra E B]
    [Algebra.FiniteType E B] [Algebra A B] [Algebra.IsIntegral A B]
    (hB : Ideal.under A (⊥ : Ideal B) = ⊥)
    (t : A) (hm : (Ideal.span {t}).IsMaximal)
    (P : Ideal A) [P.IsPrime] (hp : P ≠ ⊥) : P.IsMaximal := by
  obtain ⟨M,_,hM,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {t})
    (⊥ : Ideal B) (by rw [hB]; exact bot_le)
  let : M.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) M (he.symm ▸ hm)
  have hd := component_dimension t hm.isPrime M he
  rw [Local.closed_point_dim E M] at hd
  obtain ⟨Q,_,hQ,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P
    (⊥ : Ideal B) (by rw [hB]; exact bot_le)
  let : Q.IsMaximal := dimension_maximal hd Q (by intro h; rw [h,hB] at hq; exact hp hq.symm)
  rw [← hq]
  exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q

/-- Over any field, a principal maximal ideal in an affine domain
forces all nonzero primes to be maximal. -/
theorem affine_maximal (F : Type) [Field F] [Algebra F A] [Algebra.FiniteType F A] [IsDomain A]
    (t : A) (hm : (Ideal.span {t}).IsMaximal)
    (P : Ideal A) [P.IsPrime] (hp : P ≠ ⊥) : P.IsMaximal := by
  let := Algebra.FiniteType.isNoetherianRing F A
  let E := AlgebraicClosure F
  let B := E ⊗[F] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let h : A ⊗[F] E →ₐ[A] B := {
    (Algebra.TensorProduct.comm F A E).toRingHom with
    commutes' := fun a => Algebra.TensorProduct.comm_tmul F a (1 : E) }
  let : Algebra.IsIntegral A B := Algebra.IsIntegral.of_surjective h
    (Algebra.TensorProduct.comm F A E).surjective
  let : Algebra.FiniteType E B := Algebra.FiniteType.baseChange E
  have hinj : Function.Injective (algebraMap A B) := FamilyFields.includeRight_injective F E A
  have hbot : Ideal.under A (⊥ : Ideal B) ≤ ⊥ :=
    fun x hx => (map_eq_zero_iff (algebraMap A B) hinj).mp hx
  obtain ⟨Q,_,hQ,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal A)
    (⊥ : Ideal B) hbot
  let : Algebra.IsIntegral A (B ⧸ Q) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ A Q)
      (Ideal.Quotient.mkₐ_surjective A Q)
  apply component_maximal E (B ⧸ Q) _ t hm P hp
  ext x
  rw [← hq]
  change algebraMap A (B ⧸ Q) x = 0 ↔ algebraMap A B x ∈ Q
  exact Ideal.Quotient.eq_zero_iff_mem

end
end PhaseTwo.Parity
