import PhaseTwo.ManuscriptSpringerMonomials

/-!
# Absence of divisorial components away from simple-root walls
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open MvPolynomial
variable [IsAlgClosed K] [Fintype ι] [Fintype σ]

omit [IsAlgClosed K] [Fintype ι] in
theorem saturated {J : Ideal (MvPolynomial ι K)} {m : MvPolynomial ι K}
    (hs : ∀ a, m*a ∈ J → a ∈ J) {b : MvPolynomial ι K}
    (hb : b ∈ J) (hb' : b ≠ 0)
    {z : MvPolynomial ι K} (hz : Prime z) (hd : z ∣ m)
    (hh : J ≤ Ideal.span {z}) : False := by
  obtain ⟨c,hc,hn⟩ := (hz.finiteMultiplicity_iff_ne_zero.mpr hb').exists_eq_pow_mul_and_not_dvd
  have hor (n : ℕ) (h : z^n*c ∈ J) : c ∈ J := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      obtain ⟨w,hw⟩ := hd
      apply ih
      apply hs
      rw [pow_succ',mul_assoc] at h
      rw [hw,mul_comm z w,mul_assoc]
      exact J.mul_mem_left _ h
  exact hn (Ideal.mem_span_singleton.mp (hh (hor _ (hc ▸ hb))))

omit [Fintype ι] in
theorem residual {f : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
    (hf : Function.Injective f) (hn : 0 < n) {m : MvPolynomial ι K} (hm : m ≠ 0)
    (hd : Descends f n (f m)) (J : Ideal (MvPolynomial ι K))
    (hs : ∀ a, m*a ∈ J → a ∈ J)
    (h : ∀ t : MvPolynomial σ K →ₐ[K] K, t (f m) ≠ 0 →
      ∃ a ∈ J, t (f a) ≠ 0) (P : Ideal (MvPolynomial ι K)) (hp : P.IsPrime)
    (hj : J ≤ P) : ¬ P.IsPrincipal := by
  intro hpr
  let z := Submodule.IsPrincipal.generator P
  have hz : Ideal.span {z} = P := Ideal.span_singleton_generator _
  rw [← hz] at hp hj
  have hh : f m ∈ (Ideal.span {f z}).radical := by
    apply (Vertex.vanishes_iff_radical K _ _).mp
    intro t ht
    by_contra hh
    obtain ⟨a,ha,hw⟩ := h t hh
    apply hw
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (hj ha)
    rw [hw,map_mul,map_mul,RingHom.mem_ker.mp (ht (Ideal.subset_span (Set.mem_singleton _))),
      zero_mul]
  obtain ⟨l,hl⟩ := hh
  have hnz : ∃ b ∈ J, b ≠ 0 := by
    by_contra! hw
    have hh : f m ∈ (⊥ : Ideal (MvPolynomial σ K)).radical := by
      apply (Vertex.vanishes_iff_radical K _ _).mp
      intro t _
      by_contra hh
      obtain ⟨b,hb,hu⟩ := h t hh
      exact hu (by rw [hw _ hb,map_zero,map_zero])
    exact hm (hf (show f m = f 0 by rw [map_zero]; exact IsNilpotent.eq_zero hh))
  obtain ⟨b,hb,hb'⟩ := hnz
  have hz' : z ≠ 0 := by
    intro he
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (hj hb)
    exact hb' (by rw [hw,he,zero_mul])
  have hz0 := (Ideal.span_singleton_prime hz').mp hp
  have ht : z^n ∣ (m^l)^n :=
    Descends.dvd hf (by rw [map_pow]; exact hd.pow l)
      (by rw [map_pow]; exact Ideal.mem_span_singleton.mp hl)
  have hu := hz0.dvd_of_dvd_pow (hz0.dvd_of_dvd_pow ((dvd_pow_self z hn.ne').trans ht))
  exact saturated hs hb hb' hz0 hu hj

end
end PhaseTwo.ManuscriptSpringer
