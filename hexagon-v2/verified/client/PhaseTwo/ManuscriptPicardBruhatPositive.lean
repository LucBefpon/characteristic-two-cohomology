import PhaseTwo.ManuscriptPicardBruhatBig

/-!
# A representative whose inverse preserves the positive chamber belongs to the upper half
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace Bruhat

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {η θ : F.Y} {x y n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {i : d.roots}

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem move_half (g : Geometry d) (hr : d.RootRank) (hn : F.Implements n w.toLinearMap)
    (hp : ∀ a ∈ simpleRoots d.roots, w.symm a ∈ d.roots)
    (hx : x ∈ F.T.half d.twiceRho) : n⁻¹*x*n ∈ F.T.half d.twiceRho := by
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hx
  obtain ⟨v,hv,_⟩ := hn t
  have hu' : n⁻¹*u*n ∈ F.T.rising d.twiceRho := by
    refine rising_le g hr ?_ (move_rising hn hu)
    intro b hb h
    rw [dual_pair] at h
    have hm := g.support.positive_iff.mpr ⟨moved_signed g hn hb,h⟩
    have hw := moved_positive g hn.inv_equiv hp hm
    rw [w.symm_apply_apply] at hw
    exact g.support.positive _ hw
  have he : n⁻¹ * (F.T.τ t * u) * n = (n⁻¹*F.T.τ t*n) * (n⁻¹*u*n) := by
    simp only [mul_assoc,mul_inv_cancel_left]
  rw [he,hv]
  exact (F.T.half _).mul_mem (F.T.torus_half _ ⟨v,rfl⟩) (F.T.rising_half _ hu')

theorem positive [IsDomain A] (g : Geometry d) (hr : d.RootRank)
    (hn : F.Implements n w.toLinearMap)
    (hp : ∀ a ∈ simpleRoots d.roots, w.symm a ∈ d.roots) : n ∈ F.T.half d.twiceRho := by
  obtain ⟨_,⟨p,hp',q,hq,rfl⟩,_,⟨s,hs,t,ht,rfl⟩,he⟩ :=
    CrossSection.Flags.meet g.separating.geometric g n⁻¹
  dsimp only at he
  have hm := move_half g hr hn hp hs
  have hu : n⁻¹ ∈ F.T.half d.twiceRho := by
    refine big (w := w) (by rw [inv_inv];exact hn)
      ((F.T.half _).mul_mem ((F.T.half _).inv_mem hm) hp')
      ((F.T.half _).mul_mem hq ((F.T.half _).inv_mem ht)) ?_
    rw [mul_assoc,←mul_assoc p,he]
    simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_inv_cancel_left,inv_mul_cancel,mul_one]
  simpa only [inv_inv] using (F.T.half _).inv_mem hu

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
