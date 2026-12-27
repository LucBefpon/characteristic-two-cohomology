import PhaseTwo.ManuscriptPicardBruhatPin

/-!
# Multiplication across a simple wall in arbitrary characteristic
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

variable [IsAlgClosed K]

theorem through_wall (g : Geometry d) (ha : a ∈ simpleRoots d.roots)
    (r : Pin d a) : F.LineFixed (wallLine d a) r.n⁻¹ := by
  have he := on_wall g ha
  have h : F.LineFixed (wallLine d a) r.n := by
    rw [r.word]
    exact ((r.plus.line_fixed he _).mul (r.minus.line_fixed
      (by rw [neg_pair,he,neg_zero]) _)).mul (r.plus.line_fixed he _)
  intro t
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv (h t)

theorem cross (g : Geometry d) (ha : a ∈ d.roots) (r : Pin d a) {s : K} (hs : s ≠ 0) :
    ∃ t : K, ∃ z ∈ F.T.half d.twiceRho, r.plus.u s * r.n = r.minus.u t * z := by
  let t := (Units.mk0 s hs)⁻¹
  have ht : (↑(t⁻¹) : K) = s := by unfold t; rw [inv_inv]; rfl
  refine ⟨t,_,(F.T.half d.twiceRho).mul_mem
    ((F.T.half _).inv_mem (F.T.rising_half _ (root_mem r.plus (g.support.positive _ ha) s)))
    ((F.T.half _).inv_mem (F.T.torus_half _ ⟨cocharacter (d.coroot a) t,rfl⟩)),?_⟩
  rw [r.gauss,ht,←mul_assoc,mul_inv_cancel_right,mul_inv_cancel_right]

theorem split (g : Geometry d) (c : OppositeCharts d)
    (hi : i.val ∈ simpleRoots d.roots) (r : Pin d i.val) (hx : x ∈ F.T.rising d.twiceRho) :
    ∃ s : K, ∃ u ∈ F.T.rising (wallLine d i.val), x = r.plus.u s * u := by
  obtain ⟨s,hs⟩ := pin_onto g c hi r (x.eval (c.right.coord i))
  have h := root_mem r.plus (g.support.positive _ i.property) s
  have h' := (F.T.rising _).inv_mem h
  refine ⟨s,_,vanishing g c hi ((F.T.rising _).mul_mem h' hx) ?_,(mul_inv_cancel_left _ _).symm⟩
  rw [c.right.add (c.up_min g) (c.up_simple g hi) h' hx,
    c.right.neg (c.up_min g) (c.up_simple g hi) h,hs,neg_add_cancel]

theorem simple_right [Algebra.FiniteType K A] (g : Geometry d) (hr : d.RootRank)
    (c : OppositeCharts d) (hi : i.val ∈ simpleRoots d.roots) (r : Pin d i.val)
    (hx : x ∈ F.T.half d.twiceRho) :
    ∃ s : K, ∃ z ∈ F.T.half d.twiceRho, x * r.n = r.plus.u s * r.n * z := by
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hx
  obtain ⟨s,v,hv,he⟩ := split g c hi r (F.T.rising_normal _ _ ⟨t,rfl⟩ u hu)
  have ht : r.n⁻¹ * F.T.τ t * r.n ∈ F.T.τ.range := by
    obtain ⟨t',ht',_⟩ := r.implements t
    exact ⟨t',ht'.symm⟩
  have hh := ManuscriptSpringer.preserves (through_wall g hi r) hv
  rw [inv_inv] at hh
  refine ⟨s,_,(F.T.half d.twiceRho).mul_mem
    (F.T.rising_half _ (parabolic_le g hr hi hh)) (F.T.torus_half _ ht),?_⟩
  have e := congrArg (· * F.T.τ t) he
  rw [inv_mul_cancel_right] at e
  rw [e]
  simp only [mul_assoc,mul_inv_cancel_left]

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
