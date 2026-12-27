import Char2AtlasSheafEquiv

/-! Normality of the projective target can be tested on its individual
local rings. No normality of a homogeneous coordinate algebra is needed. -/
noncomputable section
namespace ProjBridge
open Char2Atlas
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T)

include a in
theorem normal_iff :
    (∀ y, IsIntegrallyClosed (P.stalks y)) ↔ ∀ i, IsIntegrallyClosed (T i) := by
  let := local_of_cover a.charts a.cover
  constructor
  · intro hn i
    let c := a.charts i
    apply (isIntegrallyClosed_iff E).mpr
    intro z hz
    have h (q : PrimeSpectrum (T i)) (_ : (1 : T i) ∉ q.asIdeal) : LocalIdeal q.asIdeal ⊤ z := by
      rw [localIdeal_top,← c.localRing]
      obtain ⟨_,ha,ht,hl,_,_⟩ := c.marked q
      let : IsFractionRing (P.stalks (c.pt q)) E := by
        apply IsFractionRing.of_field
        intro w
        obtain ⟨u,v,_,he⟩ := IsFractionRing.div_surjective (T i) w
        exact ⟨⟨_,c.base_mem q u⟩,⟨_,c.base_mem q v⟩,he.symm⟩
      obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff E).mp (hn (c.pt q)) hz.tower_top
      exact hb ▸ b.property
    obtain ⟨n,t,_,he⟩ := clear_on_basic h
    rw [Subalgebra.coe_one,one_pow,mul_one] at he
    exact ⟨t,he.symm⟩
  · intro hn y
    obtain ⟨i,q,rfl⟩ := a.cover y
    obtain ⟨_,ha,ht,hl,_,_⟩ := (a.charts i).marked q
    exact isIntegrallyClosed_of_isLocalization _ _ q.asIdeal.primeCompl_le_nonZeroDivisors

end ProjBridge
end
