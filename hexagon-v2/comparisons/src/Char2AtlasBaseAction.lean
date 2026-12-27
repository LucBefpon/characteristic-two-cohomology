import Char2AtlasBaseOpen
import Char2AtlasCanonical

/-! The action and B-canonical splitting on the base spectrum itself. -/
namespace Char2Atlas.Base
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical translate translate_base)
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K R E A : Type} [Field K] [CommRing R] [Field E] [Algebra K R] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction R} {C : R →+ R} {D : E →+ E}

theorem mem_iff (K : Type) [Field K] [Algebra K R] [Algebra K E] [IsScalarTower K R E]
    (p : PrimeSpectrum R) (z : E) : z ∈ rings K R E p ↔
      ∃ b a : R, b ∉ p.asIdeal ∧ z * algebraMap R E b = algebraMap R E a := by
  rw [mem_rings]
  have he (b : R) : iso K R E b ∉ (spectrum K R E p).asIdeal ↔ b ∉ p.asIdeal := by
    change (iso K R E).symm (iso K R E b) ∉ p.asIdeal ↔ _
    rw [AlgEquiv.symm_apply_apply]
  constructor
  · rintro ⟨b, a, hb, h⟩
    obtain ⟨t, rfl⟩ := (iso K R E).surjective b
    obtain ⟨u, rfl⟩ := (iso K R E).surjective a
    exact ⟨t, u, (he t).mp hb, h⟩
  · rintro ⟨b, a, hb, h⟩
    exact ⟨iso K R E b, iso K R E a, (he b).mpr hb, h⟩

def action (X : G.AlgebraAction R) (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] : Action X (rings K R E) where
  move g := comap (X.act g).toRingHom
  cont _ := continuous_comap _
  one p := by rw [X.act_one]; rfl
  mul g h p := by rw [X.act_mul]; rfl
  pull g p z hz := by
    obtain ⟨b, a, hb, he⟩ := (mem_iff K _ _).mp hz
    refine (mem_iff K _ _).mpr ⟨X.act g b, X.act g a, hb, ?_⟩
    have h := congrArg (translate X E g) he
    rwa [map_mul, translate_base, translate_base] at h

theorem canonical (he : Extension C D) (hd : RationalCanonical d X D) :
    (action X E).Canonical d (splitting K he) :=
  (action X E).canonical (c := fun _ : Unit => chart K R E)
    (fun y => ⟨(), cover K R E y⟩) hd (splitting_apply K he)

def self : Identification (rings K R E) (rings K R E) ⊤ where
  pt := Subtype.val
  emb := (⊤ : Opens (PrimeSpectrum R)).isOpenEmbedding'
  rings _ := rfl

end
end Char2Atlas.Base
