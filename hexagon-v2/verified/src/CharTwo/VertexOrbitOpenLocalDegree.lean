import CharTwo.VertexOrbitOpenGeneric
import CharTwo.DegreeEquality
import CharTwo.LocalUniversal

/-!
# Degrees and height-one maps on principal opens

Localization of the source and target at corresponding elements
does not change the field degree. Every square upstairs on the
localized chart is the image of an element downstairs.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

variable {i : B →ₐ[K] A} {s : B}

theorem away_squares (hi : Local.Squares i.toRingHom) (s : B) : Local.Squares (away i s) := by
  intro x
  obtain ⟨n,z,hz⟩ := IsLocalization.Away.surj (i s) x
  obtain ⟨v,hv⟩ := (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away s)
    s n).exists_left_inv
  obtain ⟨b,hb⟩ := hi z
  change i b = z^2 at hb
  have ht := congrArg (away i s) hv
  rw [map_mul,map_pow,away_apply,map_one] at ht
  refine ⟨algebraMap B (Localization.Away s) b * v^2,?_⟩
  rw [map_mul,map_pow,away_apply,hb,map_pow,←mul_pow,←hz,mul_assoc,mul_comm _ (away _ _ _),
    ht,mul_one]

theorem away_inj [IsDomain A] (hi : Function.Injective i) (hs : s ≠ 0) :
    Function.Injective (away i s) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply bot_unique
  intro x hx
  change away i s x = 0 at hx
  obtain ⟨n,z,hz⟩ := IsLocalization.Away.surj s x
  have he := congrArg (away i s) hz
  rw [map_mul,hx,zero_mul,away_apply] at he
  have h : z = 0 := hi (away_injective ((map_ne_zero_iff i hi).mpr hs)
    (he.symm.trans (by rw [map_zero,map_zero])))
  rw [h,map_zero] at hz
  exact (IsLocalization.Away.algebraMap_pow_isUnit s n).mul_left_eq_zero.mp hz

omit [Algebra K A] in
theorem localization_degree [IsDomain A] (x : A) (hx : x ≠ 0)
    [IsDomain (Localization.Away x)] :
    Degree.degree (algebraMap A (Localization.Away x)) (away_injective hx) = 1 := by
  apply (Degree.degree_one_iff _ _).mpr
  intro z
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj x z
  exact ⟨b,x^n,pow_ne_zero n hx,by rw [map_pow];exact hb⟩

theorem away_degree [IsDomain B] [IsDomain A] (hi : Function.Injective i) (hs : s ≠ 0) :
    Degree.rank (away i s) = Degree.degree i.toRingHom hi := by
  have hc := (map_ne_zero_iff i hi).mpr hs
  let := IsLocalization.Away.isDomain (Localization.Away s) hs
  let := IsLocalization.Away.isDomain (Localization.Away (i s)) hc
  have e := Degree.degree_comp _ (away_injective hs) _ (away_inj hi hs)
  have d := Degree.degree_comp i.toRingHom hi _ (away_injective hc)
  rw [localization_degree s hs,one_mul,Degree.degree_eq_rank (away i s)] at e
  rw [localization_degree (i s) hc,mul_one] at d
  exact e.trans ((Degree.degree_congr _ _ _ (away_apply i s)).trans d.symm)

end
end CharTwo.OrbitOpen
