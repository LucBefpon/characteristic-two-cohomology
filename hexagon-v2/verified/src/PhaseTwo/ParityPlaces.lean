import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Local places and projective coordinates

View the localizations at closed points as actual subalgebras of the
function field. A tuple of rational functions over a valuation ring
has a common denominator making one of the projective coordinates 1.
-/
namespace PhaseTwo.Parity
noncomputable section
set_option autoImplicit false

variable {R : Type} [CommRing R] [IsDomain R]
    (L : Type) [Field L] [Algebra R L] [IsFractionRing R L]

abbrev Place (P : Ideal R) [P.IsPrime] : Subalgebra R L :=
  Localization.subalgebra L P.primeCompl P.primeCompl_le_nonZeroDivisors

theorem clear_place (P : Ideal R) [P.IsPrime] (x : L) (hx : x ∈ Place L P) :
    ∃ n d : R, d ∉ P ∧ x * algebraMap R L d = algebraMap R L n := by
  obtain ⟨⟨n,d⟩,he⟩ := IsLocalization.surj P.primeCompl (⟨x,hx⟩ : Place L P)
  exact ⟨n,d,d.property,congrArg Subtype.val he⟩

theorem place_unit (P : Ideal R) [P.IsPrime] (d : R) (hd : d ∉ P) :
    IsUnit (algebraMap R (Place L P) d) :=
  IsLocalization.map_units _ (⟨d,hd⟩ : P.primeCompl)

theorem maximal_principal (t : R) (P : Ideal R) [P.IsPrime] (hp : P = Ideal.span {t})
    [IsLocalRing (Place L P)] :
    IsLocalRing.maximalIdeal (Place L P) = Ideal.span {algebraMap R (Place L P) t} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
  conv_lhs => arg 2; rw [hp]
  rw [Ideal.map_span,Set.image_singleton]

theorem place_integrally_closed [IsNoetherianRing R]
    (t : R) (P : Ideal R) [P.IsPrime] (hp : P = Ideal.span {t}) :
    IsIntegrallyClosed (Place L P) := by
  let : IsLocalRing (Place L P) := IsLocalization.AtPrime.isLocalRing _ P
  let : IsNoetherianRing (Place L P) := IsLocalization.isNoetherianRing P.primeCompl _
    (inferInstance : IsNoetherianRing R)
  have h : (IsLocalRing.maximalIdeal (Place L P)).IsPrincipal :=
    ⟨⟨_,maximal_principal L t P hp⟩⟩
  have hv : ValuationRing (Place L P) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Place L P)).out 2 5).mpr h
  infer_instance

theorem nonunit_iff_vanish {O E : Type} [CommRing O] [IsLocalRing O] [Field E]
    (f : O →+* E) (hf : Function.Surjective f) (x : O) :
    ¬ IsUnit x ↔ f x = 0 := by
  rw [← mem_nonunits_iff,← IsLocalRing.mem_maximalIdeal,
    ← IsLocalRing.ker_eq_maximalIdeal f hf,RingHom.mem_ker]

variable (P : Ideal R) [P.IsMaximal]

def residue : Place L P →+* (R ⧸ P) :=
  IsLocalization.lift (g := Ideal.Quotient.mk P) (fun y : P.primeCompl => by
    let := Ideal.Quotient.field P
    exact isUnit_iff_ne_zero.mpr (fun he => y.property (Ideal.Quotient.eq_zero_iff_mem.mp he)))

theorem residue_map (x : R) :
    residue L P (algebraMap R (Place L P) x) = Ideal.Quotient.mk P x :=
  IsLocalization.lift_eq _ _

theorem residue_surjective : Function.Surjective (residue L P) := by
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_,residue_map L P y⟩

theorem residue_vanish (x : Place L P) : ¬ IsUnit x ↔ residue L P x = 0 := by
  let := Ideal.Quotient.field P
  let : IsLocalRing (Place L P) := IsLocalization.AtPrime.isLocalRing _ P
  exact nonunit_iff_vanish _ (residue_surjective L P) x

section
variable {I R : Type} [CommRing R] {L : Type} [Field L] [Algebra R L]
    (O : Subalgebra R L) [ValuationRing O] [IsFractionRing O L]

theorem inverse_of_pole {x : L} (hx : x ∉ O) : x⁻¹ ∈ O := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact (hx (hu ▸ u.property)).elim
  · exact hu ▸ u.property

theorem scale_coordinates (f : I → L) (l : Finset I) :
    ∃ w : L, w ∈ O ∧ (∀ i ∈ l, w * f i ∈ O) ∧ (w = 1 ∨ ∃ i, w * f i = 1) := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨1,O.one_mem,fun _ h => (Finset.notMem_empty _ h).elim,Or.inl rfl⟩
  | @insert i l _ ih =>
    obtain ⟨w,hw,hf,he⟩ := ih
    by_cases h : w * f i ∈ O
    · exact ⟨w,hw,fun j hj => (Finset.mem_insert.mp hj).elim
        (fun hij => hij.symm ▸ h) (hf j),he⟩
    have hn : w * f i ≠ 0 := fun hz => h (hz.symm ▸ O.zero_mem)
    have hi := inverse_of_pole O h
    have he' : (w * f i)⁻¹ * w * f i = 1 := by rw [mul_assoc,inv_mul_cancel₀ hn]
    refine ⟨(w * f i)⁻¹ * w,O.mul_mem hi hw,?_,Or.inr ⟨i,he'⟩⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [he']; exact O.one_mem
    rw [mul_assoc]
    exact O.mul_mem hi (hf j hj)

theorem projective_coordinates [Fintype I] (f : I → L) (hp : ¬ ∀ i, f i ∈ O) :
    ∃ (d : O) (y : I → O), ¬ IsUnit d ∧ (∀ i, (y i).val = d.val * f i) ∧ ∃ i, y i = 1 := by
  obtain ⟨w,hw,hf,he⟩ := scale_coordinates O f Finset.univ
  let d : O := ⟨w,hw⟩
  let y : I → O := fun i => ⟨w * f i,hf i (Finset.mem_univ _)⟩
  have hn : ¬ IsUnit d := by
    intro h
    obtain ⟨z,hz⟩ := h.exists_left_inv
    apply hp
    intro i
    have hy : (z * y i).val = f i := by
      change z.val * (d.val * f i) = _
      rw [← mul_assoc,← Subalgebra.coe_mul,hz,Subalgebra.coe_one,one_mul]
    exact hy ▸ (z * y i).property
  refine ⟨d,y,hn,fun _ => rfl,?_⟩
  rcases he with he | ⟨i,hi⟩
  · exact (hn ((show d = 1 from Subtype.ext he).symm ▸ isUnit_one)).elim
  exact ⟨i,Subtype.ext hi⟩

end
end
end PhaseTwo.Parity
