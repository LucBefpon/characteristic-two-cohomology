import PhaseTwo.ManuscriptLateSpinAdjoin
import PhaseTwo.ManuscriptLateSOOrdinary

/-! # Corollary 12.4, normality criterion for the central quadratic cover

Over a normal domain, clear the denominator of an integral element as
(a + b t)/h. Its square belongs to the base. A divisibility test for b
then suffices, including the case h = 0 which rules out nilpotents.
-/
namespace PhaseTwo.ManuscriptLate.Spin
noncomputable section
open CharTwo
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {R S : Type} [CommRing R] [CommRing S]

def Criterion (q : R) : Prop :=
  ∀ (a b h z : R), a^2 + b^2*q = h^2*z → h ∣ b

variable [IsDomain R] [CharP R 2] {q : R}

theorem square (q a b : R) :
    (incl q a + incl q b * t q)^2 = incl q (a^2 + b^2*q) := by
  let := charP_of_injective_algebraMap (injective q) 2
  rw [CharTwo.add_sq,mul_pow,t_sq,map_add,map_mul,map_pow,map_pow]

theorem square_base (q : R) (x : Double q) : ∃ a : R, x^2 = incl q a := by
  obtain ⟨a,b,rfl⟩ := decompose q x
  exact ⟨_,square _ _ _⟩

theorem square_zero (h : Criterion q) {x : Double q} (hx : x^2 = 0) : x = 0 := by
  obtain ⟨a,b,rfl⟩ := decompose q x
  rw [square,map_eq_zero_iff _ (injective q)] at hx
  have hb : 0 ∣ b := h a b 0 0 (by rw [hx,mul_zero])
  rw [zero_dvd_iff] at hb
  subst b
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero,
    sq_eq_zero_iff] at hx
  rw [hx,map_zero,zero_mul,add_zero]

theorem domain (h : Criterion q) : IsDomain (Double q) := by
  let := (injective q).nontrivial
  suffices NoZeroDivisors (Double q) from NoZeroDivisors.to_isDomain _
  constructor
  intro x y he
  obtain ⟨a,ha⟩ := square_base q x
  obtain ⟨b,hb⟩ := square_base q y
  have hz : a*b = 0 := injective q (by rw [map_mul,← ha,← hb,← mul_pow,he,map_zero]; simp)
  rcases mul_eq_zero.mp hz with rfl|rfl
  · exact Or.inl (square_zero h (by rw [ha,map_zero]))
  exact Or.inr (square_zero h (by rw [hb,map_zero]))

variable [IsIntegrallyClosed R]

omit [CharP R 2] in
theorem divides {F : Type} [Field F] [Algebra R F]
    (hi : Function.Injective (algebraMap R F)) {x : F} (hx : IsIntegral R x)
    {a b : R} (hb : b ≠ 0) (he : algebraMap R F a = algebraMap R F b * x) : b ∣ a := by
  let L := FractionRing R
  let j : L →ₐ[R] F := IsFractionRing.liftAlgHom (show Function.Injective (Algebra.ofId R F) from hi)
  let u := algebraMap R L a / algebraMap R L b
  have hu : j u = x := by
    rw [show u = _ from rfl,map_div₀,j.commutes,j.commutes,he,
      mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hi).mpr hb)]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff j j.injective).mp (hu.symm ▸ hx))
  refine ⟨z,hi ?_⟩
  rw [map_mul,← j.commutes z,hz,hu,he]

theorem normal (h : Criterion q) : IsIntegrallyClosed (Double q) := by
  let S := Double q
  let := domain h
  let L := FractionRing S
  let i := algebraMap S L
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R S L]
    exact hi.comp (injective q)
  let := AdjoinRoot.isIntegral_of_monic (monic q)
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective S x
  obtain ⟨d,hd⟩ := square_base q v
  have hn : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact nonZeroDivisors.ne_zero hv (sq_eq_zero_iff.mp hd)
  obtain ⟨a,b,hab⟩ := decompose q (u*v)
  have he' : i (incl q a + incl q b * t q) = i (incl q d) * x := by
    rw [← hab,← hd,map_mul,map_pow,← he]
    have hv' := (map_ne_zero_iff i hi).mpr (nonZeroDivisors.ne_zero hv)
    change i u * i v = i v ^ 2 * (i u / i v)
    field_simp
  have hsq : algebraMap R L (a^2 + b^2*q) = algebraMap R L (d^2) * x^2 := by
    rw [IsScalarTower.algebraMap_apply R S L,IsScalarTower.algebraMap_apply R S L]
    change i (incl q _) = i (incl q _) * _
    rw [← square,map_pow,he',mul_pow,map_pow,map_pow]
  obtain ⟨z,hz⟩ := divides hj (isIntegral_trans _ (hx.pow 2)) (pow_ne_zero _ hn) hsq
  have hb := h a b d z hz
  have ha : d ∣ a := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    exact (dvd_add_left ((pow_dvd_pow_of_dvd hb 2).mul_right q)).mp ⟨z,hz⟩
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  refine ⟨incl q u + incl q v * t q,?_⟩
  apply mul_left_cancel₀ ((map_ne_zero_iff i hi).mpr ((map_ne_zero_iff _ (injective q)).mpr hn))
  change i _ * i _ = _
  rw [← he',← map_mul,map_mul (incl q),map_mul (incl q),mul_add,mul_assoc]

end
end PhaseTwo.ManuscriptLate.Spin
