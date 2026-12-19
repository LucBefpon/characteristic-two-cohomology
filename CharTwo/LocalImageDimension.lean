import CharTwo.LocalSpectrum
import CharTwo.FiberDescent

/-!
# Geometric injectivity gives an image-dimension bound

If all geometric fibers have at most one point, primes contract
strictly. We apply rational Frobenius descent on the quotient by the
lower prime. This handles inseparable parametrizations, including
the square maps in the Borel orbit calculation.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]

def PointInjective (f : R →ₐ[K] A) : Prop :=
  Function.Injective (fun x : A →ₐ[K] K => x.comp f)

namespace PointInjective
variable {f : R →ₐ[K] A} (h : PointInjective f)
include h

theorem quotient (P : Ideal A) : PointInjective ((Ideal.Quotient.mkₐ K P).comp f) := by
  intro x y he
  have he' : x.comp (Ideal.Quotient.mkₐ K P) = y.comp (Ideal.Quotient.mkₐ K P) := h he
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K P z
  exact DFunLike.congr_fun he' a

theorem range : PointInjective f.range.val := by
  intro x y he
  refine h (AlgHom.ext (fun b => ?_))
  exact DFunLike.congr_fun he (f.rangeRestrict b)

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem power [IsDomain A] (a : A) :
    ∃ (n : ℕ) (x y : R), f y ≠ 0 ∧ f x = a^(2^n : ℕ) * f y := by
  obtain ⟨n,x,y,hy,he⟩ := Fiber.descend f.range.val a Subtype.val_injective
    (fun p q hpq => DFunLike.congr_fun (h.range hpq) a)
  obtain ⟨b,hb⟩ := AlgHom.mem_range f |>.mp x.property
  obtain ⟨c,hc⟩ := AlgHom.mem_range f |>.mp y.property
  refine ⟨n,b,c,?_,?_⟩
  · rw [hc]
    exact fun hz => hy (Subtype.ext hz)
  · rw [hb,hc]
    exact he

theorem strict : StrictMono (PrimeSpectrum.comap f.toRingHom) := by
  intro P Q hPQ
  refine lt_of_le_not_ge (Ideal.comap_mono (f := f.toRingHom) hPQ.le) fun he => hPQ.not_ge ?_
  intro a ha
  obtain ⟨n,x,y,hy,hx⟩ := (h.quotient P.asIdeal).power (Ideal.Quotient.mkₐ K P.asIdeal a)
  have hm : f x ∈ Q.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz := congrArg (Ideal.Quotient.factorₐ K (show P.asIdeal ≤ Q.asIdeal from hPQ.le)) hx
    rw [map_mul,map_pow,show Ideal.Quotient.factorₐ K hPQ.le (Ideal.Quotient.mkₐ K P.asIdeal a) =
      0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_pow (by simp : (2:ℕ)^n ≠ 0),zero_mul] at hz
    exact hz
  have hp : f x ∈ P.asIdeal := he hm
  have hz : ((Ideal.Quotient.mkₐ K P.asIdeal).comp f) x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hp
  rw [hz] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx.symm).resolve_right hy))

theorem dim : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ h.strict

end PointInjective

theorem kernel_of_full_chain {B : Type} [CommRing B] [IsDomain B] {f : B →+* A}
    (h : StrictMono (PrimeSpectrum.comap f)) (p : LTSeries (PrimeSpectrum A))
    (hd : ringKrullDim B ≤ ↑p.length) : RingHom.ker f = ⊥ := by
  apply bot_unique
  let q := p.map _ h
  have hz : q.head.asIdeal = ⊥ := by
    apply eq_bot_iff.mpr
    by_contra hn
    let t := q.cons ⟨⊥,inferInstance⟩ (show (⊥ : Ideal B) < q.head.asIdeal from
      lt_of_le_not_ge bot_le hn)
    have hlt : ↑(p.length+1) ≤ ringKrullDim B := Order.le_krullDim_iff.mpr
      ⟨t,show 0 + p.length + 1 = _ by rw [zero_add]⟩
    exact (Nat.not_succ_le_self _) (Nat.cast_le.mp (hlt.trans hd))
  rw [← hz, RingHom.ker_eq_comap_bot]
  change Ideal.comap f ⊥ ≤ Ideal.comap f p.head.asIdeal
  exact Ideal.comap_mono bot_le

theorem injective_of_dim [IsDomain R] [Algebra.FiniteType K R] {f : R →ₐ[K] A}
    (h : StrictMono (PrimeSpectrum.comap f.toRingHom)) (hd : ringKrullDim R ≤ ringKrullDim A) :
    Function.Injective f := by
  obtain ⟨n,hn⟩ := affine_dim K R
  obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp (hn.ge.trans hd)
  exact (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    (kernel_of_full_chain h p (by rw [hp,hn]))

end
end CharTwo.Local
