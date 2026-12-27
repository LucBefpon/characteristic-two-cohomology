import PhaseTwo.ManuscriptPicardBruhat

/-!
# Detecting Weyl chamber signs by simple root coordinates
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

variable [IsAlgClosed K] {c : OppositeCharts d}

def Regular (c : OppositeCharts d) (x : G.Point K) : Prop :=
  x ∈ F.T.rising d.twiceRho ∧
    ∀ i : d.roots, i.val ∈ simpleRoots d.roots → x.eval (c.right.coord i) ≠ 0

theorem Regular.move (g : Geometry d) (hx : Regular c x) (hy : y ∈ F.T.half d.twiceRho) :
    Regular c (y*x*y⁻¹) := by
  refine ⟨stable_half hy hx.1,?_⟩
  intro j hj
  obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hy
  have he : F.T.τ t * u * x * (F.T.τ t * u)⁻¹ = F.T.τ t * (u*x*u⁻¹) * (F.T.τ t)⁻¹ := by
    simp only [mul_inv_rev,mul_assoc]
  rw [he,c.right.action (c.up_min g) (c.up_simple g hj) _
    (stable_half (F.T.rising_half _ hu) hx.1),
    c.right.conjugation (c.up_min g) (c.up_simple g hj) hu hx.1]
  exact mul_ne_zero (Units.ne_zero _) (hx.2 j hj)

theorem Regular.sign (g : Geometry d) (hx : Regular c x) (hi : i.val ∈ simpleRoots d.roots)
    (hu : x ∈ F.T.rising η) : 0 < Lattice.pair i.val η := by
  by_contra! h
  obtain ⟨f,hf,he⟩ := to_limit hu (c.right.coord i)
  apply hx.2 i hi
  apply poly_nonpositive f _ h
  · exact hf.trans (c.right.identity (c.up_min g) (c.up_simple g hi))
  intro t
  rw [zpow_zero,Units.val_one,one_mul,he,c.right.action (c.up_min g) (c.up_simple g hi) _ hx.1,
    c.positive,character_pair]

theorem Regular.in_chamber (g : Geometry d) (hx : Regular c x) (hn : F.Implements n w.toLinearMap)
    (hu : n⁻¹*x*n ∈ F.T.rising d.twiceRho) :
    ∀ a ∈ simpleRoots d.roots, w.symm a ∈ d.roots := by
  intro a ha
  have hm := move_rising hn.inv_equiv hu
  rw [inv_inv,mul_assoc n⁻¹,mul_inv_cancel_left,mul_inv_cancel_right] at hm
  have hh := hx.sign (i := ⟨a,(mem_simpleRoots.mp ha).1⟩) g ha hm
  rw [dual_pair] at hh
  exact g.support.positive_iff.mpr
    ⟨moved_signed g hn.inv_equiv (g.positive (mem_simpleRoots.mp ha).1),hh⟩

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
