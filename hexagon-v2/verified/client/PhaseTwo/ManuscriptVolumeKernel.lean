import PhaseTwo.ManuscriptVolumeAtlas

/-!
# The top coefficient test on the integral generators of the generic fiber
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
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [IsDomain B] [IsDomain R] [Algebra R E] [IsFractionRing R E]
    [Algebra B K] [IsFractionRing B K] [Algebra B E] [IsScalarTower B R E]
    [IsScalarTower B K E]

variable [Fintype ι] {J : (ι → R) → R} {x : ι → R}
    {f : Frames K E J} {t : R →ₗ[B] B}

omit [IsDomain B] [IsDomain R] [IsFractionRing B K] in
theorem top_test (hs : Squares B R) (hx : J x ≠ 0)
    (he : ∀ a, algebraMap B E (t a) = f.localTrace x (algebraMap R E a))
    (I : Finset ι) :
    algebraMap B R (t (J x * ∏ i ∈ I, x i)) = if I = Finset.univ then J x ^ 2 else 0 := by
  obtain ⟨b,hb⟩ := hs (J x)
  apply IsFractionRing.injective R E
  rw [←IsScalarTower.algebraMap_apply B R E,he,Frames.at_frame,map_mul (algebraMap R E),←mul_assoc,←sq,
    ←map_pow,←hb,←IsScalarTower.algebraMap_apply B R E,base_scale,←map_mono,
    (f.chart x hx).top_mono]
  split <;> simp [IsScalarTower.algebraMap_apply B R E]

theorem determine (f : Frames K E J) (hs : Squares B R) (hx : J x ≠ 0)
    (g : R →ₗ[B] B) (h : ∀ I : Finset ι, g (J x * ∏ i ∈ I, x i) = 0) : g = 0 := by
  obtain ⟨u,hu,_⟩ := extend_dual (K := K) (E := E) hs g
  let j := algebraMap R E (J x)
  have hm : u.comp (LinearMap.mul K E j) = 0 := by
    apply (f.chart x hx).test f.size
    intro I
    change u (algebraMap R E (J x) * mono _ I) = 0
    rw [map_mono,← map_mul,hu,h,map_zero]
  have hn : j ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hx
  apply LinearMap.ext
  intro r
  have hh := DFunLike.congr_fun hm (algebraMap R E r / j)
  change u (j * (algebraMap R E r / j)) = 0 at hh
  rw [mul_div_cancel₀ _ hn,hu] at hh
  exact (map_eq_zero_iff _ (base_inj (K := K) (B := B) (E := E))).mp hh

end
end PhaseTwo.ManuscriptVolume
