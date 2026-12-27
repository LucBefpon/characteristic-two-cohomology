import PhaseTwo.ManuscriptSpringerWall

/-!
# Factoring the opposite cell along any chosen simple negative root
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

include g in
theorem last_coordinate (hi : i.val ∈ simpleRoots d.roots) (s : K) :
    ((c.lower.q i).u s).eval (c.left.coord i) = s := by
  have h := root_profile (c.lower.q i) (c.lower.degree_eq i) (c.lower.positive i) s
  rw [c.down_simple g hi] at h
  rw [c.left.read_value (c.down_min g) (c.down_simple g hi) h]
  change s * (c.lower.vec i).val.lin (c.lower.b i) = s
  rw [Frame.vec,c.lower.dual,ite_eq_left rfl,mul_one]

include g in
theorem factors [Algebra.FiniteType K A] (hr : d.RootRank) (hi : i.val ∈ simpleRoots d.roots) :
    WallFactor c.left.patch c.right.patch i := by
  refine ⟨wall c.left.patch i,fun t => ?_⟩
  let x := atPoint c.left.patch t
  let y := (c.lower.q i).u (t i)
  have hx := c.left.word.mem t
  have hy : y ∈ F.T.rising (-d.twiceRho) := by
    apply root_mem
    rw [c.lower.degree_eq]
    exact_mod_cast c.lower.positive i
  let z := x*y⁻¹
  have hz : z ∈ F.T.rising (-d.twiceRho) := (F.T.rising _).mul_mem hx ((F.T.rising _).inv_mem hy)
  have he : z.eval (c.left.coord i) = 0 := by
    rw [show z = _ from rfl,c.left.add (c.down_min g) (c.down_simple g hi) hx
      ((F.T.rising _).inv_mem hy),c.left.neg (c.down_min g) (c.down_simple g hi) hy]
    unfold y
    rw [c.left.evaluate (c.down_min g) (c.down_simple g hi),c.last_coordinate g hi,add_neg_cancel]
  obtain ⟨v,hv⟩ := wall_hit c.left.patch i (fun j => z.eval (c.left.coord j)) he
  rw [c.left.covers z hz] at hv
  refine ⟨v,y,?_,c.stable g hi hr (t i)⟩
  rw [hv,show z = x*y⁻¹ from rfl,inv_mul_cancel_right]

end OppositeCharts

end
end PhaseTwo.ManuscriptSpringer
