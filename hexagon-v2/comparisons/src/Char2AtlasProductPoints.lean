import Char2AtlasProduct
import Char2AtlasCenters

/-!
A local ring map over the generic coaction gives both an actual center
after specialization to g and a single tensor presentation valid at every g'.
-/
namespace Char2Atlas
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (translate)
open PhaseTwo.ManuscriptEmbedding.Atlas (Family)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : Subalgebra K E}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] [IsDomain (E ⊗[K] A)]

namespace Product
local notation "ev" => AffineGroup.specialize

/-- Regularity of the rational map on the product, expressed using local
ring maps to the actual prime localizations of the tensor ring. -/
def Extends (X : G.AlgebraAction R) (L : Y → Subalgebra K E) (T : Subalgebra K E) : Prop :=
  ∀ p : PrimeSpectrum (T ⊗[K] A), ∃ y : Y, Center (S := Localization.AtPrime p.asIdeal) L (localIn p) (rational X E) y

def over (p : PrimeSpectrum T) (g : G.Point K) : PrimeSpectrum (T ⊗[K] A) :=
  PrimeSpectrum.comap (ev T g).toRingHom p

theorem localIn_injective (p : PrimeSpectrum (T ⊗[K] A)) :
    Function.Injective (localIn p) := by
  apply (IsLocalization.lift_injective_iff (unit_chart p)).mpr
  intro u v
  exact ⟨fun e => by rw [← localIn_base p, ← localIn_base p, e],
    fun e => congrArg _ (chart_inj e)⟩

variable [∀ y, IsLocalRing (L y)]

omit [TopologicalSpace Y] in
theorem representative (p : PrimeSpectrum (T ⊗[K] A)) {y : Y}
    (h : Center (S := Localization.AtPrime p.asIdeal) L (localIn p) (rational X E) y) (z : L y) :
    ∃ a b : T ⊗[K] A, b ∉ p.asIdeal ∧
      (a ∈ p.asIdeal ↔ z ∈ IsLocalRing.maximalIdeal (L y)) ∧
      ∀ g : G.Point K, translate X E g z * (ev T g b : E) = ev T g a := by
  obtain ⟨u, hu, he⟩ := h
  let S := Localization.AtPrime p.asIdeal
  obtain ⟨a, b, hf⟩ := IsLocalization.exists_mk'_eq p.asIdeal.primeCompl (u z)
  refine ⟨a, b, b.property, ?_, ?_⟩
  · rw [← IsLocalization.AtPrime.mk'_mem_maximal_iff S p.asIdeal a b, hf]
    exact not_congr (show IsUnit (u z) ↔ IsUnit z from ⟨hu.map_nonunit z, fun h => h.map u.toRingHom⟩)
  · have hmul := IsLocalization.mk'_spec S a b
    rw [hf] at hmul
    have eq := congrArg (localIn p) hmul
    rw [map_mul, localIn_base, localIn_base, he] at eq
    exact specialize_rational eq

/-- A local map over the product point over (p,g) yields the specialized
local map, including the equality of the contracted maximal ideals. -/
theorem evaluate [IsFractionRing T E] (c : Affine L T) (p : PrimeSpectrum T) (g : G.Point K)
    {y : Y} (h : Center (S := Localization.AtPrime (over p g).asIdeal) L (localIn (over p g)) (rational X E) y) :
    Center L (L (c.pt p)).val.toRingHom (translate X E g).toRingHom y := by
  have hval (z : L y) : ∃ hz : translate X E g z ∈ L (c.pt p),
      (⟨_, hz⟩ : L (c.pt p)) ∈ IsLocalRing.maximalIdeal (L (c.pt p)) ↔
        z ∈ IsLocalRing.maximalIdeal (L y) := by
    obtain ⟨a, b, hb, ha, he⟩ := representative _ h z
    have hb' : ev T g b ∉ p.asIdeal := hb
    obtain ⟨hz, hm⟩ := (c.marked p).satisfies hb' (he g)
    exact ⟨hz, hm.trans ha⟩
  let u := ((translate X E g).comp (L y).val).codRestrict (L (c.pt p)) fun z => (hval z).choose
  refine ⟨u, ⟨fun z hz => ?_⟩, fun _ => rfl⟩
  by_contra hn
  exact ((hval z).choose_spec.mpr hn) hz

omit [TopologicalSpace Y] in
theorem identity_family (p : PrimeSpectrum T) {y : Y}
    (h : Center (S := Localization.AtPrime (over p (1 : G.Point K)).asIdeal) L (localIn (over p (1 : G.Point K))) (rational X E) y) (z : L y) :
    Family p.asIdeal (fun g => translate X E g z) := by
  obtain ⟨a, b, hb, _, he⟩ := representative _ h z
  exact ⟨a, b, hb, he⟩

theorem chart_family {ι : Type} {T : ι → Subalgebra K E}
    [PreirreducibleSpace Y] [∀ i, IsFractionRing (T i) E]
    {c : ∀ i, Affine L (T i)} (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (i : ι) (ext : Extends X L (T i)) (p : PrimeSpectrum (T i)) (t : T i) :
    Family p.asIdeal (fun g => translate X E g t) := by
  obtain ⟨y, hy⟩ := ext (over p (1 : G.Point K))
  have hh := evaluate (c i) p _ hy
  have e : (translate X E 1).toRingHom = RingHom.id E :=
    RingHom.ext fun x => PhaseTwo.ManuscriptEmbedding.ChartModel.translate_one x
  rw [e] at hh
  have he := sep.unique_center cover (j := (L ((c i).pt p)).val.toRingHom)
    Subtype.val_injective hh (Center.self _ _)
  subst y
  exact identity_family p hy ⟨t, (c i).base_mem p t⟩

end Product
end
end Char2Atlas
