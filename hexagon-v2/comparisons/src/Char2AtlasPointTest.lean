import Char2AtlasResidue

/-!
Agreement on ordinary closed points of the common open. No assumption
about pullback on germs or on the generic point occurs in this test.
-/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E R Y S Q A : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [TopologicalSpace Y] {L : Y → Subalgebra K E} {O : Opens Y} {T : Subalgebra K E}
    (o : Identification L (Base.rings K R E) O)

section Residue
variable [CommRing S] [Algebra K S] [Field Q] [Algebra K Q] [Algebra S Q]
  [IsScalarTower K S Q] [IsFractionRing S Q]

theorem RingedMap.pull_residue (f : RingedMap L (Base.rings K S Q))
    (p : PrimeSpectrum S) (hp : f.pt p ∈ O) (r : R) (k : K)
    (hr : r - algebraMap K R k ∈ (o.pt ⟨f.pt p, hp⟩).asIdeal)
    {a b : S} (he : (f.app O (baseOn o.regular le_rfl r)).val ⟨p, hp⟩ * algebraMap S Q b =
      algebraMap S Q a) :
    a - algebraMap K S k * b ∈ p.asIdeal := by
  have hn := mt (f.localOnGerms O p hp (baseOn o.regular le_rfl (r - algebraMap K R k)))
    ((o.residue _ _).mpr hr)
  apply Base.nonunit_mul (b := b) hn
  let x : preimage f.cont O := ⟨p, hp⟩
  change (f.app O (baseOn o.regular le_rfl (r - algebraMap K R k))).val x *
    algebraMap S Q b = algebraMap S Q _
  rw [map_sub, AlgHom.commutes, map_sub, AlgHom.commutes,
    Subalgebra.coe_sub, Pi.sub_apply, sub_mul, he, map_sub, map_mul,
    ← IsScalarTower.algebraMap_apply K S Q]
  rfl

end Residue

namespace Product
variable [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    [IsDomain (T ⊗[K] A)] (c : Affine L T) (f : RingedMap L (source T A))

def Matches (X : G.AlgebraAction R) (o : Identification L (Base.rings K R E) O)
    (c : Affine L T) (f : RingedMap L (source T A)) : Prop :=
  ∀ p : PrimeSpectrum T, p.asIdeal.IsMaximal → ∀ (hp : c.pt p ∈ O) (g : G.Point K),
    ∃ h : f.pt (over p g) ∈ O,
      o.pt ⟨_, h⟩ = (Base.action X E).move g (o.pt ⟨_, hp⟩)

local notation "ev" => AffineGroup.specialize
local notation "Q₀" => FractionRing (T ⊗[K] A)

theorem evaluate_residue [IsFractionRing T E] [∀ y, IsLocalRing (L y)]
    (hf : Matches X o c f)
    (p : PrimeSpectrum T) (hm : p.asIdeal.IsMaximal) (hp : c.pt p ∈ O)
    (g : G.Point K) (r : R) {u v : T} (hv : v ∉ p.asIdeal)
    (hu : algebraMap R E (X.act g r) * (v : E) = u) {k : K}
    (hk : u - algebraMap K T k * v ∈ p.asIdeal) {a b : T ⊗[K] A}
    (he : ∀ x : preimage f.cont O, (f.app O (baseOn o.regular le_rfl r)).val x *
      algebraMap _ Q₀ b = algebraMap _ Q₀ a) :
    ev T g a - algebraMap K T k * ev T g b ∈ p.asIdeal := by
  obtain ⟨hx, hq⟩ := hf p hm hp g
  have hr : r - algebraMap K R k ∈ (o.pt ⟨_, hx⟩).asIdeal := by
    rw [hq]
    change X.act g (r - algebraMap K R k) ∈ (o.pt ⟨_, hp⟩).asIdeal
    rw [map_sub, AlgHom.commutes]
    exact o.fraction_residue c p hp hv hu hk
  have he' := f.pull_residue o (over p g) hx r k hr (he ⟨_, hx⟩)
  change ev T g (a - algebraMap K (T ⊗[K] A) k * b) ∈ p.asIdeal at he'
  rwa [map_sub, map_mul, AlgHom.commutes] at he'

end Product
end
end Char2Atlas
