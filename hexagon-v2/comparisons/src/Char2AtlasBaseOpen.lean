import Char2AtlasBase

/-!
Derive the principal-open comparison from an open embedding into Spec R
and identification of the local rings in the common field.
-/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K R E Y : Type} [Field K] [CommRing R] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [TopologicalSpace Y] {L : Y → Subalgebra K E} {O : Opens Y}

theorem Base.away (K E : Type) [Field K] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (b : R) (U : Opens (PrimeSpectrum R)) (h : ∀ p, p ∈ U ↔ p ∈ basicOpen b) :
    letI := (baseOn (Base.regular K R E) (show U ≤ ⊤ from le_top)).toRingHom.toAlgebra
    IsLocalization.Away b (Sec (Base.rings K R E) U) := by
  have hu : U = (Base.chart K R E).basic (Base.iso K R E b) :=
    SetLike.ext fun p => (h p).trans (Base.mem_basic K R E p b).symm
  subst U
  let c := Base.chart K R E
  let a := Base.iso K R E b
  let := (baseOn (Base.regular K R E) (show c.basic a ≤ ⊤ from le_top)).toRingHom.toAlgebra
  let := (c.base (c.basic_le a)).toRingHom.toAlgebra
  let : IsLocalization.Away a (Sec (Base.rings K R E) (c.basic a)) := c.basic_localization a
  exact IsLocalization.of_ringEquiv_left (Base.iso K R E).toRingEquiv
    (Submonoid.map_powers (Base.iso K R E).toRingEquiv b) (fun _ => rfl)

namespace Identification
variable (o : Identification L (Base.rings K R E) O)

include o in
theorem regular : RegularBase R L O := by
  intro r y hy
  change algebraMap R E r ∈ L (⟨y, hy⟩ : O).val
  rw [o.rings]
  exact Base.regular K R E r _ (Set.mem_univ _)

theorem entire (b : R) (hb : (basicOpen b : Set (PrimeSpectrum R)) ⊆ Set.range o.pt)
    (p : PrimeSpectrum R) :
    p ∈ o.image (overBasic_le o.emb b) ↔ p ∈ basicOpen b := by
  constructor
  · rintro ⟨x, ⟨y, hy, he⟩, rfl⟩
    exact (show y = x from Subtype.ext he) ▸ (show o.pt y ∈ basicOpen b from hy)
  · intro hp
    obtain ⟨x, rfl⟩ := hb hp
    exact ⟨x, ⟨x, hp, rfl⟩, rfl⟩

def orbitOpen : OrbitOpen R L O where
  pt := o.pt
  emb := o.emb
  regular := o.regular
  principal b hb := by
    let i := overBasic_le o.emb b
    let := (baseOn (Base.regular K R E) (show o.image i ≤ ⊤ from le_top)).toRingHom.toAlgebra
    let := (baseOn o.regular i).toRingHom.toAlgebra
    let : IsLocalization.Away b (Sec (Base.rings K R E) (o.image i)) :=
      Base.away K E b _ (o.entire b hb)
    let f : Sec (Base.rings K R E) (o.image i) ≃ₐ[R] Sec L (overBasic o.emb b) :=
      AlgEquiv.ofRingEquiv (f := (o.pull i).toRingEquiv) fun _ => rfl
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers b) f

end Identification
end
end Char2Atlas
