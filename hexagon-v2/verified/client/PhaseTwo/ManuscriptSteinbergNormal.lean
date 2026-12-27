import PhaseTwo.ManuscriptSteinbergRatio

/-! # Normality removes the positive multiple from a principal determinant -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol
namespace BigCell

omit [Algebra K A] in
theorem divide [IsDomain A] [IsIntegrallyClosed A] (x y z : A) {m : ℕ} (hm : 0 < m)
    (hy : y ≠ 0) (he : x ^ m = z * y ^ m) : ∃ w, w * y = x := by
  let L := FractionRing A
  let j := algebraMap A L
  have hi := IsFractionRing.injective A L
  have hn : j y ≠ 0 := (map_ne_zero_iff j hi).mpr hy
  have h : (j x / j y) ^ m = j z := by
    rw [div_pow,← map_pow,he,map_mul,map_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have ht : IsIntegral A (j x / j y) := IsIntegral.of_pow hm (by
    rw [h]
    exact isIntegral_algebraMap)
  obtain ⟨w,hw⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed A) ht
  exact ⟨w,hi (by rw [map_mul,hw]; exact div_mul_cancel₀ _ hn)⟩

variable [Infinite K] [Algebra.FiniteType K A] [IsDomain A] [IsIntegrallyClosed A]

theorem saturated (g : Geometry d) (a : F.P) {m : ℕ} (hm : 0 < m)
    (h : Realizes d (m • a)) : Realizes d a := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨b,⟨x,hx⟩,⟨y,hy⟩⟩ := ratio g a
  have hn : y ≠ 0 := fun h0 => one_ne_zero (hy.one.symm.trans (by rw [h0,map_zero]))
  have he : x ^ m = z * y ^ m := by
    apply sub_eq_zero.mp
    apply dense g
    intro u hu t v hv
    rw [map_sub,map_pow,map_mul,map_pow,hx u hu t v hv,hy u hu t v hv,hz u hu t v hv,
      character_add,Units.val_mul,mul_pow,← natCast_zsmul,character_smul,zpow_natCast,
      Units.val_pow_eq_pow_val,sub_self]
  obtain ⟨w,hw⟩ := divide x y z hm hn he
  refine ⟨w,fun u hu t v hv => ?_⟩
  have e := hx u hu t v hv
  rw [← hw,map_mul,hy u hu t v hv,character_add,Units.val_mul] at e
  exact mul_right_cancel₀ (Units.ne_zero _) e

theorem fundamental (g : Geometry d) (D : System d) (i : Fin F.rank)
    (h : d.Dominant (D.ω i)) : Realizes d (D.ω i) := by
  obtain ⟨_,hm,he⟩ := D.multiple i g.separating h
  exact saturated g _ hm he


end BigCell

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
