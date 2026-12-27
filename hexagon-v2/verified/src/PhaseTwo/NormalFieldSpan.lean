import PhaseTwo.NormalFieldCoefficient

/-! # Every geometric normalized function is a sum of ground normalized functions -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U} {Y' : (G.extendField L).AlgebraAction W}

variable [IsDomain B] [IsDomain U] [Algebra.IsIntegral K L]

theorem reflected {a b : B} (hb' : b ≠ 0) {z : Norm U}
    (hz : z * toNorm L U (f b) = toNorm L U (f a)) :
    ∃ x : Norm B, normMap hb x = z := by
  let y := algebraMap B (FractionRing B) a / algebraMap B (FractionRing B) b
  have hn : algebraMap U (FractionRing U) (f b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      ((map_ne_zero_iff _ hb.injective).mpr hb')
  have he : Degree.fieldMap f hb.injective y = z.val := by
    rw [show y = _ / _ from rfl,map_div₀,Degree.fieldMap_apply,Degree.fieldMap_apply]
    exact (div_eq_iff hn).mpr (congrArg Subtype.val hz).symm
  exact ⟨⟨y,integral_reflected hb y (he.symm ▸ z.property)⟩,Subtype.ext he⟩

include hb in
theorem norm_fraction_ground (z : Norm U) :
    ∃ (a : U) (b : B), b ≠ 0 ∧ z * toNorm L U (f b) = toNorm L U a := by
  obtain ⟨a,d,hd,hz⟩ := norm_fractions (K := L) z
  obtain ⟨b,w,hb',hw⟩ := denominator hb hd
  exact ⟨a*w,b,hb',by rw [← hw,map_mul,← mul_assoc,hz,map_mul]⟩

variable (hx : ∀ x, X'.ρ (f x) = hb.coactionMap A (X.ρ x)) (h : Criterion X')
include hx h

theorem norm_span (z : Norm U) : z ∈ Submodule.span L (Set.range (normMap hb)) := by
  obtain ⟨a,b,hb',hz⟩ := norm_fraction_ground hb z
  have hf := (map_ne_zero_iff _ hb.injective).mpr hb'
  have hr := (h _ _ hf).mpr ⟨z,hz⟩
  have hc (u : L →ₗ[K] K) :
      ∃ x : Norm B, normMap hb x * toNorm L U (f b) = toNorm L U (f (hb.part u a)) := by
    obtain ⟨y,hy⟩ := (h _ _ hf).mp (regular_extend hb hx (regular_part hb hx hr u))
    obtain ⟨x,hx'⟩ := reflected hb hb' hy
    exact ⟨x,hx'.symm ▸ hy⟩
  choose v hv using hc
  obtain ⟨s,hs⟩ := hb.expand a
  have he : ∑ k ∈ s, Scalar.basis K L k • normMap hb (v ((Scalar.basis K L).coord k)) = z := by
    apply mul_right_cancel₀ ((map_ne_zero_iff _ (toNorm_injective (K := L))).mpr hf)
    rw [Finset.sum_mul,hz,← hs,map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc,hv,map_smul]
  rw [← he]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

end PhaseTwo.NormalField
