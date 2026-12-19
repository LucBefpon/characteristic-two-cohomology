import CharTwo.BarJacobsonDegree
import CharTwo.BarJacobsonExtend

/-!
# Fractions of common constants

The square-denominator argument identifies the new constants without
assuming finite generation, normality or perfection. Both the subfield
of the given fraction field and the embedding of an abstract fraction
field are exhibited.
-/

namespace CharTwo.Jacobson

noncomputable section
set_option autoImplicit false

variable {ι : Type*} {B R : Type*} [CommRing B] [CommRing R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Inclusion of the fraction field of a subring presented by an injection. -/
def incl [IsDomain B] (f : B →+* R) (hf : Function.Injective f) : FractionRing B →+* F :=
  IsFractionRing.lift (g := (algebraMap R F).comp f) ((IsFractionRing.injective R F).comp hf)

theorem incl_apply [IsDomain B] (f : B →+* R) (hf : Function.Injective f) (b : B) :
    incl F f hf (algebraMap B (FractionRing B) b) = algebraMap R F (f b) :=
  IsFractionRing.lift_algebraMap (g := (algebraMap R F).comp f)
    ((IsFractionRing.injective R F).comp hf) b

variable [IsDomain R] [CharP R 2]

/-- The common constants of the extended derivations inside the fraction field. -/
def extendedConstants (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i)) : Subfield F :=
  constants (extended F D hD) (extended_leibniz F D hD)

theorem mem_extendedConstants (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i)) (x : F) :
    x ∈ extendedConstants F D hD ↔ ∀ i, extended F D hD i x = 0 := Iff.rfl

theorem map_mem_extendedConstants (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i)) (a : R) :
    algebraMap R F a ∈ extendedConstants F D hD ↔ ∀ i, D i a = 0 := by
  rw [mem_extendedConstants]
  simp only [extended_map, IsFractionRing.to_map_eq_zero_iff]

/-- Every constant has a representative with constant numerator and a
nonzero square denominator. -/
theorem constant_clear_square (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i)) {x : F}
    (hx : x ∈ extendedConstants F D hD) :
    ∃ a s : R, s ≠ 0 ∧ (∀ i, D i a = 0) ∧
      x * algebraMap R F (s ^ 2) = algebraMap R F a := by
  obtain ⟨a, s, hs, he⟩ := clear_square R x
  refine ⟨a, s, hs, ?_, he⟩
  intro i
  have e := extended_scales F D hD i x a s he
  rw [(mem_extendedConstants F D hD x).mp hx i, zero_mul] at e
  exact IsFractionRing.to_map_eq_zero_iff.mp e.symm

theorem constants_div (f : B →+* R) (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hB : ∀ a, a ∈ Set.range f ↔ ∀ i, D i a = 0) (x : F) :
    x ∈ extendedConstants F D hD ↔ ∃ a b : B,
      x = algebraMap R F (f a) / algebraMap R F (f b) := by
  constructor
  · intro hx
    obtain ⟨u, s, hs, hu, he⟩ := constant_clear_square F D hD hx
    obtain ⟨a, ha⟩ := (hB u).mpr hu
    obtain ⟨b, hb⟩ := (hB (s ^ 2)).mpr (fun i => (hD i).sq s)
    exact ⟨a, b, by rw [ha, hb]; exact (eq_div_iff (denominator_ne_zero F hs)).mpr he⟩
  · rintro ⟨a, b, rfl⟩
    exact (extendedConstants F D hD).div_mem
      ((map_mem_extendedConstants F D hD _).mpr ((hB _).mp (Set.mem_range_self a)))
      ((map_mem_extendedConstants F D hD _).mpr ((hB _).mp (Set.mem_range_self b)))

/-- The given map of the ring of constants, with target restricted to the
field of constants. -/
def constantMap (f : B →+* R) (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hB : ∀ a, a ∈ Set.range f ↔ ∀ i, D i a = 0) : B →+* extendedConstants F D hD :=
  ((algebraMap R F).comp f).codRestrict (extendedConstants F D hD)
    (fun b => (map_mem_extendedConstants F D hD _).mpr ((hB _).mp (Set.mem_range_self b)))

theorem constantMap_apply (f : B →+* R) (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hB : ∀ a, a ∈ Set.range f ↔ ∀ i, D i a = 0) (b : B) :
    (constantMap F f D hD hB b : F) = algebraMap R F (f b) := rfl

/-- The actual constant subfield, with the indicated map, is a fraction field. -/
theorem constants_isFractionRing (f : B →+* R) (hf : Function.Injective f)
    (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hB : ∀ a, a ∈ Set.range f ↔ ∀ i, D i a = 0) :
    letI := (constantMap F f D hD hB).toAlgebra
    IsFractionRing B (extendedConstants F D hD) := by
  let g := constantMap F f D hD hB
  let : Algebra B (extendedConstants F D hD) := g.toAlgebra
  have hg : Function.Injective g := by
    intro a b h
    exact hf (IsFractionRing.injective R F (congrArg Subtype.val h))
  have : FaithfulSMul B (extendedConstants F D hD) :=
    (faithfulSMul_iff_algebraMap_injective B _).mpr hg
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a, b, e⟩ := (constants_div F f D hD hB x.val).mp x.property
  exact ⟨a, b, Subtype.ext e⟩

/-- Equality inside the chosen fraction field with the field range of
the canonical inclusion from the abstract fraction field. -/
theorem fieldRange_incl [IsDomain B] (f : B →+* R) (hf : Function.Injective f)
    (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hB : ∀ a, a ∈ Set.range f ↔ ∀ i, D i a = 0) :
    (incl F f hf).fieldRange = extendedConstants F D hD := by
  ext x
  rw [RingHom.mem_fieldRange, constants_div F f D hD hB]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B x
    exact ⟨a, b, by rw [map_div₀, incl_apply, incl_apply]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨algebraMap B (FractionRing B) a / algebraMap B (FractionRing B) b,
      by rw [map_div₀, incl_apply, incl_apply]⟩

theorem range_incl_iff [IsDomain B] (f : B →+* R) (hf : Function.Injective f)
    (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hB : ∀ a, a ∈ Set.range f ↔ ∀ i, D i a = 0) (x : F) :
    x ∈ Set.range (incl F f hf) ↔ ∀ i, extended F D hD i x = 0 := by
  change x ∈ (incl F f hf).fieldRange ↔ _
  rw [fieldRange_incl F f hf D hD hB, mem_extendedConstants]

end

end CharTwo.Jacobson
