import PhaseTwo.ManuscriptOrbitTranslationVertical
import PhaseTwo.ManuscriptOrbitTranslationScheme

/-!
# The translation subgroup and the fiber at one

Every kernel point in the upper closure can be corrected to one if
the vertical tangent agrees with the Lie algebra of C₋. At each
stage the remaining displacement lies in the square of the former
ideal. No smoothness of C₋ is required.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}
open CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Span

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {redY : Y.Reductive} {y : Null Y} {t : Y.Point R}
variable [Algebra.FiniteType K C] {red : G.Reductive} {x : Null G}

namespace Mark
variable (m : Mark red redY π x y F w)
include m

theorem minus_vertical : tangent m.equations ≤ vertical redY y π := by
  intro v hv
  have h : step v ∈ minus π F w _ := step_subgroup.mp hv
  have ht := m.translate h (OnClosure.one redY y)
  rw [mul_one] at ht
  exact step_vertical.mpr ⟨ht,h.1⟩

theorem near (hl : vertical redY y π ≤ tangent m.equations)
    {I : Ideal R} (hs : ∀ r ∈ I, r^2 = 0) (l : ℕ) (hn : I^(2^l : ℕ) = ⊥)
    (ht : OnClosure redY y t) (hk : π.point t = 1) (hr : reduce I t = 1) :
    t ∈ minus π F w R := by
  induction l generalizing I t with
  | zero =>
    rw [pow_zero,pow_one] at hn
    subst I
    rw [reduce_bot (hr.trans (map_one _).symm)]
    exact (minus π F w R).one_mem
  | succ l ih =>
    obtain ⟨z,hz,he⟩ := first_vertical ht hk hr hs hl
    have hz' : z ∈ minus π F w R := hz
    have hm : π.point (z⁻¹*t) = 1 := by
      rw [map_mul,map_inv,show π.point z = 1 from hz'.1,hk,inv_one,one_mul]
    have hu : reduce (I^2) (z⁻¹*t) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    have hv := m.translate ((minus π F w R).inv_mem hz') ht
    rw [pow_succ',pow_mul] at hn
    have h := ih (fun _ ha => hs _ (Ideal.pow_le_self (by decide : 2 ≠ 0) ha)) hn hv hm hu
    have hf := (minus π F w R).mul_mem hz' h
    rwa [mul_inv_cancel_left] at hf

theorem fiber_iff : vertical redY y π = tangent m.equations ↔
    ∀ {R : Type} [CommRing R] [Algebra K R] (t : Y.Point R), OnClosure redY y t →
      π.point t = 1 → t ∈ minus π F w R := by
  constructor
  · intro hl R _ _ t ht hk
    obtain ⟨I,hs,⟨l,hn⟩,hr⟩ := kernel_nil redY F m.isogeny hk ht.square
    exact m.near hl.le hs l hn ht hk hr
  intro h
  apply le_antisymm _ m.minus_vertical
  intro v hv
  obtain ⟨ht,hk⟩ := step_vertical.mp hv
  exact step_subgroup.mpr (h (step v) ht hk)

end Mark
end PhaseTwo.ManuscriptOrbit.Translation
