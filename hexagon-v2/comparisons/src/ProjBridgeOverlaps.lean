import ProjBridgeProjective

/-! The standard projective overlaps are principal opens in the actual
affine charts. This suffices to recover preirreducibility. -/
noncomputable section
namespace ProjBridge.Coordinates
open TopologicalSpace Char2Atlas
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} (p : Coordinates T)

def ratioElem (i j : ι) : T i := ⟨p.x j / p.x i, p.ratio i j⟩

theorem ratio_ne (i j : ι) : p.ratioElem i j ≠ 0 := by
  intro e
  exact div_ne_zero (p.nz j) (p.nz i) (congrArg Subtype.val e)

theorem inverse_ratio (i j : ι) : (p.ratioElem i j : E) * (p.ratioElem j i : E) = 1 :=
  (div_mul_div_cancel₀ (p.nz i)).trans (div_self (p.nz j))

variable [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

theorem principal (i j : ι) (q : PrimeSpectrum (T i)) :
    (a.charts i).pt q ∈ nonvanishing (p.coordinate a j) ↔ p.ratioElem i j ∉ q.asIdeal := by
  let c := a.charts i
  rw [mem_nonvanishing_iff a _ _ i (c.mem_domain q)]
  let b := p.ratioElem i j
  change (∃ w ∈ P.stalks (c.pt q), w * (b : E) = 1) ↔ b ∉ q.asIdeal
  constructor
  · rintro ⟨w,hw,he⟩ hb
    obtain ⟨s,t,hs,ht⟩ := (c.localRing q w).mp hw
    have hst : s = b * t := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, ← ht, ← mul_assoc, mul_comm (b : E) w, he, one_mul]
    exact hs (hst.symm ▸ q.asIdeal.mul_mem_right t hb)
  · intro hb
    refine ⟨(b : E)⁻¹,(c.localRing q _).mpr ⟨b,1,hb,?_⟩,?_⟩
    · exact inv_mul_cancel₀ (div_ne_zero (p.nz j) (p.nz i))
    · exact inv_mul_cancel₀ (div_ne_zero (p.nz j) (p.nz i))

theorem locus_basic (i j : ι) :
    (a.charts i).domain ⊓ nonvanishing (p.coordinate a j) =
      (a.charts i).basic (p.ratioElem i j) := by
  apply le_antisymm
  · rintro _ ⟨⟨q,rfl⟩,hq⟩
    exact (a.charts i).mem_basic.mpr ((p.principal a i j q).mp hq)
  · rintro _ ⟨q,hq,rfl⟩
    exact ⟨(a.charts i).mem_domain q,(p.principal a i j q).mpr hq⟩

/-- Standard chart incidence. No condition on products of schemes. -/
def Overlaps : Prop :=
  ∀ i j, (a.charts i).domain ⊓ (a.charts j).domain =
    (a.charts i).basic (p.ratioElem i j)

theorem overlaps_of_diagonal [PreirreducibleSpace Y] [∀ y, IsLocalRing (P.stalks y)]
    (sep : ClosedDiagonal a.charts) : p.Overlaps a := by
  intro i j
  rw [← p.locus_basic, p.coordinate_locus a sep]

variable (h : p.Overlaps a)

include h in
theorem chart_mem (i j : ι) (q : PrimeSpectrum (T i)) :
    (a.charts i).pt q ∈ (a.charts j).domain ↔ p.ratioElem i j ∉ q.asIdeal := by
  rw [← (a.charts i).mem_basic, ← h]
  exact ⟨fun hj => ⟨(a.charts i).mem_domain q,hj⟩, fun he => he.2⟩

include h in
theorem generic_mem (i : ι) (W : Opens Y) (hw : (W : Set Y).Nonempty) :
    (a.charts i).pt ⊥ ∈ W := by
  obtain ⟨y,hy⟩ := hw
  obtain ⟨j,q,rfl⟩ := a.cover y
  have hi : (a.charts j).pt ⊥ ∈ (a.charts i).domain :=
    (p.chart_mem a h j i ⊥).mpr (fun e => p.ratio_ne j i (Ideal.mem_bot.mp e))
  have hj := (a.charts j).generic_mem q hy
  obtain ⟨z,hz⟩ := hi
  exact (a.charts i).generic_mem z (hz.symm ▸ hj)

include h in
theorem preirreducible [Nonempty ι] : PreirreducibleSpace Y := by
  let i := Classical.arbitrary ι
  constructor
  rintro u v hu hv ⟨x,_,hx⟩ ⟨y,_,hy⟩
  exact ⟨(a.charts i).pt ⊥, trivial,p.generic_mem a h i ⟨u,hu⟩ ⟨x,hx⟩,
    p.generic_mem a h i ⟨v,hv⟩ ⟨y,hy⟩⟩

end ProjBridge.Coordinates
end
