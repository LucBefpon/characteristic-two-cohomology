import PhaseTwo.ManuscriptVolumeValues

/-!
# Regularity of the representing coefficient
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [IsDomain B] [IsDomain R] [Algebra R E] [IsFractionRing R E]
    [Algebra B K] [IsFractionRing B K] [Algebra B E] [IsScalarTower B R E]
    [IsScalarTower B K E]

variable [Fintype ι] {J : (ι → R) → R} {x : ι → R}
    {k : Type} [Field k] [Infinite k] [Algebra k R] [CharP E 2]

omit [Fintype ι] [IsDomain R] [IsFractionRing R E] [CharP E 2] in
theorem map_mono (x : ι → R) (I : Finset ι) :
    mono (algebraMap R E ∘ x) I = algebraMap R E (∏ i ∈ I, x i) := by
  rw [mono,map_prod];rfl

omit [IsDomain R] in
theorem Frames.regular_multiple (f : Frames K E J) (hm : AffineIn k J)
    (hc : Covered E J) (hx : J x ≠ 0) (g : E →ₗ[K] E)
    (hg : ∀ z, g z ∈ Set.range (algebraMap K E))
    (hi : ∀ a : R, g (algebraMap R E a) ∈ Set.range (algebraMap R E)) :
    ∃ a : R, ∀ z, f.localTrace x (algebraMap R E a * z) = g z := by
  obtain ⟨w,hw,_⟩ := f.represents hx hg
  suffices w ∈ Set.range (algebraMap R E) by
    obtain ⟨a,rfl⟩ := this
    exact ⟨a,hw⟩
  apply hc
  intro y hy
  obtain ⟨v,hv,he⟩ := f.represents hy hg
  have hh := f.unique hy (u := w) (v := v) (fun z => by rw [hv,←f.same hm hx hy,hw])
  rw [hh]
  choose a ha using hi
  refine ⟨1,∑ I : Finset ι, a (∏ i ∈ I, y i) * ∏ i ∈ Finset.univ \ I, y i,?_⟩
  rw [pow_one,he,map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul,map_mono,map_mono,ha]

end
end PhaseTwo.ManuscriptVolume
