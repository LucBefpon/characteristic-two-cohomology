import ProjBridgeDivide
import ProjBridgeIso

/-! The effective Cartier criterion on the atlas agrees with stable
splitting for every actual invertible sheaf and nonzero section. -/
noncomputable section
namespace ProjBridge
open Char2Atlas ModSheaf CartierData
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {L M N : ModSheaf P}

def ModSheaf.Iso.trans (i : Iso L M) (j : Iso M N) : Iso L N where
  app U := (i.app U).trans (j.app U)
  natural {U V} h s := by
    change j.app V (i.app V (L.res h s)) = N.res h (j.app U (i.app U s))
    rw [i.natural, j.natural]

variable [PreirreducibleSpace Y] {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T) (i : ι)

include a i in
theorem effective_pair (hl : Invertible L) (s : L.obj ⊤) (hs : s ≠ 0) :
    ∃ I : ∀ y, Ideal (P.stalks y), EffectiveCartier I ∧
      ∃ j : Iso L (poleSheaf I), j.app ⊤ s = distinguished I := by
  obtain ⟨F⟩ := Frames.exists_of_invertible hl
  let c := a.charts i
  let y := c.pt ⊥
  obtain ⟨M,r,h⟩ := F.transition.present c
  let t : Global F.transition 1 := (F.iso a).app ⊤ s
  let z := Presentation.coeff h y 1 t
  have ht : t ≠ 0 := (map_ne_zero_iff _ ((F.iso a).app ⊤).injective).mpr hs
  have hz : z.val ≠ 0 := by
    intro he
    exact (map_ne_zero_iff _ (Presentation.coeff h y 1).injective).mpr ht (Subtype.ext he)
  exact ⟨zeroIdeal z.property, zeroIdeal_effective z.property hz,
    (F.iso a).trans (Presentation.poleIso h z hz), Presentation.sends_global h y t hz⟩

variable [CharP K 2]

include a i in
theorem stable_iff : CartierRetractions P.stalks ↔ StableAll P := by
  constructor
  · intro g L hl s hs
    obtain ⟨I,he,j,hj⟩ := effective_pair a i hl s hs
    apply split_pull j s
    rw [hj]
    obtain ⟨e,hp,hρ⟩ := g I he
    exact ⟨e,hp,(retraction_iff a I e).mp hρ⟩
  · intro g I he
    obtain ⟨e,hp,ρ,hρ⟩ := g _ (pole_invertible a I he) _ (distinguished_ne I ((a.charts i).pt ⊥))
    exact ⟨e,hp,(retraction_iff a I e).mpr ⟨ρ,hρ⟩⟩

end ProjBridge
end
