import PhaseTwo.ManuscriptPicardBruhatCell
import PhaseTwo.ManuscriptPicardBruhatGenerate

/-!
# Bruhat decomposition on geometric points, valid in arbitrary characteristic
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

def stabilizer (d : F.Data) : Subgroup (G.Point K) where
  carrier := {x | ∀ g, Cell d g → Cell d (g*x) ∧ Cell d (g*x⁻¹)}
  one_mem' := fun g hg => by rw [inv_one,mul_one]; exact ⟨hg,hg⟩
  mul_mem' := by
    intro a b ha hb g hg
    rw [←mul_assoc,mul_inv_rev,←mul_assoc]
    exact ⟨(hb _ (ha _ hg).1).1,(ha _ (hb _ hg).2).2⟩
  inv_mem' := fun ha g hg => by rw [inv_inv]; exact (ha _ hg).symm

theorem upper_stabilizes (d : F.Data) : F.T.half d.twiceRho ≤ stabilizer d :=
  fun _ hx _ hg => ⟨hg.right hx,hg.right ((F.T.half _).inv_mem hx)⟩

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem bruhat (g : Geometry d) (hr : d.RootRank) (x : G.Point K) : Cell d x := by
  obtain ⟨P⟩ := g.pins
  obtain ⟨c⟩ := oppositeCharts g hr
  have h : x ∈ stabilizer d := by
    apply simple_generate g P _ (upper_stabilizes d) _ x
    intro a ha hi y hy
    let r := P a ha
    have h := Cell.step (i := ⟨a,ha⟩) g hr c hi r hy
    refine ⟨h,?_⟩
    have hs : r.n⁻¹ = r.n * (F.T.τ (cocharacter (d.coroot a) (-1)))⁻¹ := by
      rw [←r.square,mul_inv_rev,mul_inv_cancel_left]
    change Cell d (y*r.n⁻¹)
    rw [hs,←mul_assoc]
    exact h.right ((F.T.half _).inv_mem (F.T.torus_half _ ⟨_,rfl⟩))
  simpa only [one_mul] using (h 1 (cell_one d)).1

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
