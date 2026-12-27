import CharTwo.BarJacobsonConstants

/-!
# The degree of the field of rational functions over invariant fractions

These statements apply to a domain and any presentation of its common
constant ring by an injective ring homomorphism. We provide both the
canonical embedding of its abstract fraction field and an arbitrary
compatible choice of fraction fields.
-/

namespace CharTwo.Jacobson

noncomputable section
set_option autoImplicit false

variable {ι : Type*} {B R : Type*} [CommRing B] [CommRing R] [IsDomain R] [CharP R 2]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

theorem extended_degree (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    [Module.Finite F (operators (extended F D hD))] :
    Module.Finite (extendedConstants F D hD) F ∧
      Module.finrank (extendedConstants F D hD) F = 2 ^ Module.finrank F (operators (extended F D hD)) := by
  let : CharP F 2 := fraction_charP R F
  exact degree _ _ (mem_extendedConstants F D hD) (extended_leibniz F D hD)
    (extended_square F D hD hsq) (extended_bracket F D hD hcomm)

/-- The degree using the canonical embedding of the fraction field of `B`. -/
theorem fraction_degree [IsDomain B] (f : B →+* R) (hf : Function.Injective f)
    (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hB : ∀ a, a ∈ Set.range f ↔ ∀ i, D i a = 0)
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    [Module.Finite F (operators (extended F D hD))] :
    letI := (incl F f hf).toAlgebra
    Module.Finite (FractionRing B) F ∧
      Module.finrank (FractionRing B) F = 2 ^ Module.finrank F (operators (extended F D hD)) := by
  let : CharP F 2 := fraction_charP R F
  let : Algebra (FractionRing B) F := (incl F f hf).toAlgebra
  exact degree_range (FractionRing B) _ (range_incl_iff F f hf D hD hB)
    (extended_leibniz F D hD) (extended_square F D hD hsq) (extended_bracket F D hD hcomm)

/-- A compatible pair of fraction fields, with the given map between them. -/
theorem fraction_degree_of_map (E : Type*) [Field E] [Algebra B E] [IsFractionRing B E]
    [Algebra E F] (f : B →+* R)
    (hmap : ∀ b, algebraMap E F (algebraMap B E b) = algebraMap R F (f b))
    (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hB : ∀ a, a ∈ Set.range f ↔ ∀ i, D i a = 0)
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    [Module.Finite F (operators (extended F D hD))] :
    Module.Finite E F ∧ Module.finrank E F = 2 ^ Module.finrank F (operators (extended F D hD)) := by
  let : CharP F 2 := fraction_charP R F
  apply degree_range E _ _ (extended_leibniz F D hD)
    (extended_square F D hD hsq) (extended_bracket F D hD hcomm)
  intro x
  rw [← mem_extendedConstants, constants_div F f D hD hB]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B x
    exact ⟨a, b, by rw [map_div₀, hmap, hmap]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨algebraMap B E a / algebraMap B E b, by rw [map_div₀, hmap, hmap]⟩

section Subalgebra

variable {K : Type*} [CommRing K] [Algebra K R]

/-- A subalgebra of constants, with the map of fraction fields fixed by a
tower of algebra structures. -/
theorem subalgebra_degree (S : Subalgebra K R)
    (E : Type*) [Field E] [Algebra S E] [IsFractionRing S E]
    [Algebra E F] [IsScalarTower S E F]
    (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hS : ∀ a, a ∈ S ↔ ∀ i, D i a = 0)
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    [Module.Finite F (operators (extended F D hD))] :
    Module.Finite E F ∧ Module.finrank E F = 2 ^ Module.finrank F (operators (extended F D hD)) := by
  apply fraction_degree_of_map F E S.val.toRingHom _ D hD _ hsq hcomm
  · intro b
    exact (IsScalarTower.algebraMap_apply S E F b).symm
  · intro a
    rw [← hS]
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩

/-- A subalgebra of constants, without assuming or choosing any ambient
map from its fraction field. -/
theorem subalgebra_fraction_degree (S : Subalgebra K R)
    (D : ι → R →+ R) (hD : ∀ i, Leibniz (D i))
    (hS : ∀ a, a ∈ S ↔ ∀ i, D i a = 0)
    (hsq : ∀ i, (D i).comp (D i) ∈ operators D)
    (hcomm : ∀ i j, (D i).comp (D j) + (D j).comp (D i) ∈ operators D)
    [Module.Finite F (operators (extended F D hD))] :
    letI := (incl F S.val.toRingHom Subtype.val_injective).toAlgebra
    Module.Finite (FractionRing S) F ∧
      Module.finrank (FractionRing S) F = 2 ^ Module.finrank F (operators (extended F D hD)) := by
  apply fraction_degree F S.val.toRingHom Subtype.val_injective D hD _ hsq hcomm
  intro a
  rw [← hS]
  exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩

end Subalgebra

end

end CharTwo.Jacobson
