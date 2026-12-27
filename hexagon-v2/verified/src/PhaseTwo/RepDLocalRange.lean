import PhaseTwo.RepDMaps

/-!
# The image of a principal open in a common algebra
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]

def adjoinsInv (D : Subalgebra K R) (x : R) : Prop :=
  ∃ y ∈ D, x * y = 1

variable {D : Subalgebra K R} {x y : R}

theorem adjoinsInv.mul (hx : adjoinsInv D x) (hy : adjoinsInv D y) :
    adjoinsInv D (x*y) := by
  obtain ⟨u,hu,he⟩ := hx
  obtain ⟨v,hv,hf⟩ := hy
  exact ⟨u*v,D.mul_mem hu hv,by rw [mul_mul_mul_comm,he,hf,mul_one]⟩

theorem adjoinsInv.pow (hx : adjoinsInv D x) (n : ℕ) : adjoinsInv D (x^n) := by
  obtain ⟨u,hu,he⟩ := hx
  exact ⟨u^n,D.pow_mem hu n,by rw [← mul_pow,he,one_pow]⟩

theorem adjoinsInv.left (h : adjoinsInv D (x*y)) (hy : y ∈ D) : adjoinsInv D x := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨y*u,D.mul_mem hy hu,by rw [← mul_assoc,he]⟩

theorem adjoinsInv.cancel (h : adjoinsInv D y) (hxy : x*y ∈ D) : x ∈ D := by
  obtain ⟨u,hu,he⟩ := h
  simpa only [mul_assoc,he,mul_one] using D.mul_mem hxy hu

variable {p : B →ₐ[K] R} {s : B}

theorem away_base_in (h : IsUnit (p s)) (a : B) :
    p a ∈ (awayLiftAlgHom p h).range :=
  ⟨_,awayLiftAlgHom_algebraMap p h a⟩

theorem away_inv_in (h : IsUnit (p s)) :
    adjoinsInv (awayLiftAlgHom p h).range (p s) := by
  have hu : IsUnit (algebraMap B (Localization.Away s) s) :=
    IsLocalization.Away.algebraMap_isUnit s
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨awayLiftAlgHom p h x,⟨x,rfl⟩,?_⟩
  rw [← awayLiftAlgHom_algebraMap p h s,← map_mul,hx,map_one]

theorem away_range_le (h : IsUnit (p s))
    (hb : ∀ a, p a ∈ D) (hs : adjoinsInv D (p s)) :
    (awayLiftAlgHom p h).range ≤ D := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨n,a,he⟩ := IsLocalization.Away.surj s z
  change awayLiftAlgHom p h z ∈ D
  apply (hs.pow n).cancel
  rw [← awayLiftAlgHom_algebraMap p h s,← map_pow,← map_mul,he,
    awayLiftAlgHom_algebraMap]
  exact hb a

theorem away_injective {p : B →ₐ[K] R} (hi : Function.Injective p) (hs : IsUnit (p s)) :
    Function.Injective (awayLiftAlgHom p hs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,c,hz'⟩ := IsLocalization.Away.surj s z
  have he := congrArg (awayLiftAlgHom p hs) hz'
  rw [map_mul,hz,zero_mul,awayLiftAlgHom_algebraMap] at he
  have hc := hi (he.symm.trans (map_zero p).symm)
  rw [hc,map_zero] at hz'
  have hu : IsUnit (algebraMap B (Localization.Away s) s) :=
    IsLocalization.Away.algebraMap_isUnit s
  exact (hu.pow n).mul_left_inj.mp (hz'.trans (zero_mul _).symm)

end PhaseTwo.Rep
