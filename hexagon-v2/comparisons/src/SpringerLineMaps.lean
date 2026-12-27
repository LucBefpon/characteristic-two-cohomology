import SpringerGenericFrame

/-!
# Extending maps between global sections

At any point a local section becomes the restriction of a global
one after multiplying by an element outside that prime. Every linear
map on global sections is a single rational multiplier in chosen
coordinates. This multiplier is regular as a map on every open.
-/
noncomputable section
namespace SpringerAffine.LineSheaf
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Grading
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option synthInstance.maxHeartbeats 140000

variable {R : Type} [CommRing R] [IsDomain R] {S T : LineSheaf R}
    {U V : Open R} {p : Space R} {x : F R}

abbrev Γ (S : LineSheaf R) := S.Sec ⊤

theorem ext_values (b : GenericFrame S) {s t : S.Sec U}
    (h : ∀ hu : generic R ∈ U, b.value hu s = b.value hu t) : s = t := by
  by_cases hu : generic R ∈ U
  · exact b.injective hu (h hu)
  exact empty hu s t

theorem cancel_smul {a : R} (ha : a ≠ 0) {s t : S.Sec U} (he : a • s = a • t) : s = t := by
  apply ext_values (genericFrame S)
  intro hu
  have h := congrArg ((genericFrame S).value hu) he
  rw [map_smul,map_smul,Algebra.smul_def,Algebra.smul_def] at h
  exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R (F R))).mpr ha) h

namespace GenericFrame
variable (b : GenericFrame S) (d : GenericFrame T)

def atTop : Γ S →ₗ[R] F R := b.value (U := ⊤) trivial

theorem atTop_injective : Function.Injective b.atTop := b.injective (U := ⊤) trivial

theorem coefficients (hu : generic R ∈ U) :
    x ∈ On b.fractional.global.val U ↔ ∃ s, b.value hu s = x := by
  change x ∈ On (b.fractional.space ⊤) U ↔ _
  rw [← b.fractional.recover]
  exact b.mem hu

theorem global_mem {x : F R} : x ∈ b.fractional.global.val ↔ ∃ s, b.atTop s = x :=
  b.mem (U := ⊤) trivial

theorem multiply_constant (hu : generic R ∈ U) {t : Γ S} :
    b.value hu (S.res le_top t) = b.atTop t := b.natural le_top hu t

include b in
theorem denominator (s : S.Sec U) (hp : p ∈ U) :
    ∃ a : R, a ∉ p.asIdeal ∧ ∃ t : Γ S, S.res le_top t = a • s := by
  have hu := generic_mem hp
  have hz := (b.coefficients hu).mpr ⟨s,rfl⟩
  obtain ⟨a,ha,he⟩ := hz p hp
  obtain ⟨t,ht⟩ := b.global_mem.mp he
  refine ⟨a,ha,t,b.injective hu ?_⟩
  rw [b.multiply_constant,map_smul,ht]

theorem nonzero : ∃ t, b.atTop t ≠ 0 := by
  obtain ⟨x,y,h⟩ := pair_nonzero b.fractional.global.mul_inv (algebraMap R (F R))
  rw [pair_map] at h
  obtain ⟨t,ht⟩ := b.global_mem.mp x.property
  exact ⟨t,ht ▸ left_ne_zero_of_mul h⟩

theorem multiplier (f : Γ S →ₗ[R] Γ T) :
    ∃ c : F R, ∀ s, d.atTop (f s) = c * b.atTop s := by
  obtain ⟨t,ht⟩ := b.nonzero
  refine ⟨d.atTop (f t) / b.atTop t,fun s => ?_⟩
  obtain ⟨a,r,hr,h⟩ := clear_fraction (b.atTop s / b.atTop t)
  have hr' := (map_ne_zero_iff _ (IsFractionRing.injective R (F R))).mpr hr
  have hs : r • s = a • t := by
    apply b.atTop_injective
    rw [map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]
    rw [Algebra.smul_def,← mul_div_assoc] at h
    exact (div_eq_iff ht).mp h
  have he := congrArg (d.atTop.comp f) hs
  rw [map_smul,map_smul,Algebra.smul_def,Algebra.smul_def,LinearMap.comp_apply,
    LinearMap.comp_apply] at he
  apply mul_left_cancel₀ hr'
  rw [he,← h,Algebra.smul_def,div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

theorem regular_map {c : F R} (f : Γ S →ₗ[R] Γ T)
    (hc : ∀ s, d.atTop (f s) = c * b.atTop s) (s : S.Sec U) :
    ∃ t : T.Sec U, ∀ hu : generic R ∈ U, d.value hu t = c * b.value hu s := by
  by_cases hu : generic R ∈ U
  · suffices h : c * b.value hu s ∈ On d.fractional.global.val U by
      obtain ⟨t,ht⟩ := (d.coefficients hu).mp h
      exact ⟨t,fun _ => ht⟩
    intro p hp
    obtain ⟨a,ha,t,ht⟩ := b.denominator s hp
    refine ⟨a,ha,d.global_mem.mpr ⟨f t,?_⟩⟩
    rw [hc,← b.multiply_constant hu,ht,map_smul,mul_smul_comm]
  exact ⟨0,fun h => (hu h).elim⟩

#print axioms denominator
#print axioms multiplier
#print axioms regular_map
end GenericFrame
end SpringerAffine.LineSheaf
