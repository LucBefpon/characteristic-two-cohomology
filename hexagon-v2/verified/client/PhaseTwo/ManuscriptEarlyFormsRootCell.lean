import PhaseTwo.ManuscriptEarlyFormsRootLines
import PhaseTwo.ManuscriptEarlyFormsRootAd
import PhaseTwo.ManuscriptEarlyFormsRootTranslate

/-! # The isolated root subgroups and torus give a cell in the fixed subgroup -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Pointwise

namespace Geometry
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {a : F.P} {η : F.Y} (p : Geometry d) (ha : a ∈ d.roots)
    (he : d.Isolates a η)

include he in
theorem span {U : Submodule K G.lie} (h₁ : velocities (F.attracting η) ≤ U)
    (h₂ : velocities (p.upper a ha) ≤ U) (h₃ : velocities F.T.τ.range ≤ U)
    (h₄ : velocities (p.lower a ha) ≤ U) (h₅ : velocities (F.attracting (-η)) ≤ U) :
    ∀ v, v ∈ U := by
  intro v
  obtain ⟨S,w,hw,rfl⟩ := ad_expansion F.T v
  refine U.sum_mem fun i hi => ?_
  obtain ⟨hv,hn⟩ := hw i hi
  by_cases h0 : i = 0
  · subst i
    exact h₃ (F.T.velocity le_rfl (p.central _ hv))
  have hs := p.support i h0 _ hn hv
  obtain ⟨q,hq⟩ := p.lift ((d.mem_signedRoots _).mpr hs) hv
  rw [← hq]
  by_cases heq : i = a
  · subst i
    exact h₂ (Parameter.root_velocity q p _)
  by_cases hneg : i = -a
  · subst i
    exact h₄ (Parameter.root_velocity q p _)
  have hf : Lattice.pair i η ≠ 0 := by
    rcases hs with hi'|hi'
    · exact he.other _ hi' heq
    have ht := he.other _ hi' (fun h => hneg (by rw [← h,neg_neg]))
    rwa [neg_pair,neg_ne_zero] at ht
  rcases lt_or_gt_of_ne hf with hm|hm
  · simpa only [one_smul] using h₅ (Parameter.repels q hm 1)
  · simpa only [one_smul] using h₁ (Parameter.attracts q hm 1)

def middle (p : Geometry d) (ha : a ∈ d.roots) : Set (G.Point K) :=
  (p.upper a ha : Set (G.Point K)) * (F.T.τ.range : Set (G.Point K)) *
    (p.lower a ha : Set (G.Point K))

omit [Algebra.FiniteType K A] in
include he in
theorem fixed {x : G.Point K} (hx : x ∈ p.middle ha) : F.LineFixed η x := by
  obtain ⟨_,⟨_,⟨P,rfl⟩,_,⟨t,rfl⟩,rfl⟩,_,⟨M,rfl⟩,rfl⟩ := hx
  exact ((P.line_fixed he.root 1).mul (LineFixed.torus η t)).mul
    (M.line_fixed (by rw [neg_pair,he.root,neg_zero]) 1)

variable [IsDomain A]
include he

theorem decompose {g : G.Point K} (hg : F.LineFixed η g) :
    ∃ x ∈ p.middle ha, ∃ y ∈ p.middle ha, g = x*y⁻¹ := by
  have hm := ((subgroup (p.upper _ ha)).mul
    (subgroup F.T.τ.range)).mul (subgroup (p.lower _ ha))
  have hu := ((subgroup (F.attracting η)).mul hm).mul
    (subgroup (F.attracting (-η)))
  have ha' := p.span ha he (U := velocities (F.attracting η) ⊔
    (velocities (p.upper _ ha) ⊔ velocities F.T.τ.range ⊔ velocities (p.lower _ ha)) ⊔
    velocities (F.attracting (-η)))
    (le_sup_left.trans le_sup_left)
    (le_sup_left.trans (le_sup_left.trans (le_sup_right.trans le_sup_left)))
    (le_sup_right.trans (le_sup_left.trans (le_sup_right.trans le_sup_left)))
    (le_sup_right.trans (le_sup_right.trans le_sup_left)) le_sup_right
  obtain ⟨_,⟨_,⟨u₁,h₁,x,hx,rfl⟩,v₁,k₁,rfl⟩,_,⟨_,⟨u₂,h₂,y,hy,rfl⟩,v₂,k₂,rfl⟩,hz⟩ :=
    translate hu ha' g
  exact ⟨x,hx,y,hy,hg.compare (p.fixed ha he hx) (p.fixed ha he hy) h₁ h₂ k₁ k₂ hz⟩

end Geometry

end
end PhaseTwo.Manuscript.Forms
