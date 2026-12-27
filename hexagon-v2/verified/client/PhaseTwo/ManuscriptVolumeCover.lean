import PhaseTwo.ManuscriptVolumeAtlas

/-!
# Testing the regularity of coefficients on the smooth group
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

variable {A R : Type} [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
    [IsDomain R] [Algebra R E] [IsFractionRing R E] {J : (ι → R) → R}

omit [Algebra K E] in
theorem covered [IsAlgClosed K] [Algebra.FiniteType K A]
    (u : R →ₐ[K] A) (hd : ∀ b a : R, b ≠ 0 → u b ∣ u a → b ∣ a)
    (h : ∀ g : A →ₐ[K] K, ∃ x, g (u (J x)) ≠ 0) :
    Covered E J := by
  intro z hz
  obtain ⟨a,b,hb,ha⟩ := Jacobson.clear_square R z
  have hn := pow_ne_zero 2 hb
  suffices u (b^2) ∣ u a by
    obtain ⟨r,hr⟩ := hd _ _ hn this
    refine ⟨r,?_⟩
    apply mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hn)
    rw [mul_comm _ z,ha,hr,map_mul]
  let I : Ideal A := Submodule.comap (LinearMap.mulRight A (u a)) (Ideal.span {u (b^2)})
  have hm (t : A) : t ∈ I ↔ u (b^2) ∣ t * u a := by
    change t * u a ∈ Ideal.span {u (b^2)} ↔ _
    rw [Ideal.mem_span_singleton]
  by_contra hnot
  have he : I ≠ ⊤ := fun he => hnot (by
    have ht := (hm 1).mp (he.symm ▸ (show (1:A) ∈ (⊤ : Ideal A) from Submodule.mem_top))
    rwa [one_mul] at ht)
  obtain ⟨M,hM,hI⟩ := Ideal.exists_le_maximal I he
  obtain ⟨g,hg⟩ := Vertex.maximal_character K M
  obtain ⟨x,hx⟩ := h g
  have hx' : J x ≠ 0 := fun h₀ => hx (by rw [h₀,map_zero,map_zero])
  obtain ⟨n,c,hc⟩ := hz x hx'
  have h₁ : J x ^ n * a = b^2 * c := by
    apply IsFractionRing.injective R E
    rw [map_mul,map_mul,map_pow (algebraMap R E) (J x),←hc,←ha]
    ring
  have h₂ : u (J x) ^ n ∈ I := by
    rw [hm,←map_pow,←map_mul,h₁,map_mul]
    exact dvd_mul_right _ _
  have h₃ := hM.isPrime.mem_of_pow_mem n (hI h₂)
  rw [←hg] at h₃
  exact hx h₃

end
end PhaseTwo.ManuscriptVolume
