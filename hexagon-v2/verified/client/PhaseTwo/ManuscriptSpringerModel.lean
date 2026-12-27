import PhaseTwo.ManuscriptSpringerAction
import PhaseTwo.ManuscriptSpringerCodim
import PhaseTwo.ManuscriptSpringerFactor
import PhaseTwo.ManuscriptSpringerBig
import PhaseTwo.ManuscriptSteinbergUnipotent

/-!
# Bruhat cells and polynomial conjugation coordinates on the unipotent variety
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

namespace OppositeCharts
variable [IsAlgClosed K] (c : OppositeCharts d) (g : Geometry d) {i : d.roots}

variable [Algebra.FiniteType K A] [IsDomain A] [Fact p.Prime] [CharP K p]
open CharTwo.PhaseTwo.AC
variable (hs : SmoothConnected G) (hr : d.RootRank)

def cells (c : OppositeCharts d) (g : Geometry d) (hs : SmoothConnected G) (hr : d.RootRank) :
    Cells p G (↥d.roots) where
  borel := F.T.half d.twiceRho
  u := c.right.patch
  l := c.left.patch
  simple := simples d
  unipotent t := (CrossSection.unipotent_iff p hs g _).mpr
    ⟨1,by simpa only [inv_one,one_mul,mul_one] using c.right.word.mem t⟩
  triangulate x hx := by
    obtain ⟨y,hy⟩ := (CrossSection.unipotent_iff p hs g _).mp hx
    refine ⟨y,fun i => (y⁻¹*x*y).eval (c.right.coord i),?_⟩
    rw [c.right.covers _ hy]
    simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
  normal b hb t := by
    have h := stable_half (F := F) hb (c.right.word.mem t)
    exact ⟨_,(c.right.covers _ h).symm⟩
  big := by
    obtain ⟨a,ha,hb⟩ := big_neighborhood g
    refine ⟨a,ha,?_⟩
    intro x hx
    obtain ⟨y,hy,b,hb,h⟩ := hb _ hx
    exact ⟨_,b,hb,by rw [c.left.covers y hy,h]⟩
  factor _ hi := c.factors g hr (mem_simples.mp hi)

def parameters (m : Coweights d) {x : G.Point K} (hx : x ∈ F.T.rising d.twiceRho) :
    Parameters (c.cells (p := p) g hs hr) x (Coweights.Index d) where
  change := c.orbitPolynomial x m
  exponent := m.n
  positive := m.positive
  simple i hi := ⟨x.eval (c.right.coord i),Sum.inr ⟨i.val,mem_simples.mp hi⟩,
    c.orbit_coordinate g m hx (mem_simples.mp hi)⟩
  onto := c.all_conjugates g m hx
  orbit := c.in_orbit g m hx

end OppositeCharts

end
end PhaseTwo.ManuscriptSpringer
