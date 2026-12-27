import PhaseTwo.ManuscriptSpringerChart

/-!
# The simple coordinates are additive and transform by their roots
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

variable [Infinite K] [Fintype ι]
namespace Frame
variable {e : Frame F η ι} {s u : Finset ι} {w v : Patch G ι}

namespace Chart
variable (c : e.Chart) (hm : ∀ i, 2 ≤ e.degree i) {j : ι} (hj : e.degree j = 2)
  {x y : G.Point K} {b : G.lie}

include hm in
theorem profile (hx : x ∈ F.T.rising η) :
    Profile η 2 x (e.initialVector Finset.univ 2 (fun i => x.eval (c.coord i))) := by
  have h := c.word.starts 2 (by decide) (fun i _ => hm i) (fun i => x.eval (c.coord i))
  rw [c.covers x hx] at h
  exact h

include hm hj

theorem read_value (h : Profile η 2 x b) : x.eval (c.coord j) = b.val.lin (e.b j) := by
  have he := h.unique (c.profile hm h.choose)
  rw [he]
  exact (e.read_vector _ _ (fun i => x.eval (c.coord i)) j (Finset.mem_univ _) hj).symm

theorem evaluate (t : ι → K) : (atPoint c.patch t).eval (c.coord j) = t j :=
  (c.read_value hm hj (c.word.starts 2 (by decide) (fun i _ => hm i) t)).trans
    (e.read_vector _ _ _ j (Finset.mem_univ _) hj)

theorem identity : (1 : G.Point K).eval (c.coord j) = 0 :=
  c.read_value hm hj (Profile.one _ _ (by decide))

theorem add (hx : x ∈ F.T.rising η) (hy : y ∈ F.T.rising η) :
    (x*y).eval (c.coord j) = x.eval (c.coord j) + y.eval (c.coord j) := by
  rw [c.read_value hm hj ((c.profile hm hx).mul (c.profile hm hy) (by decide)),
    c.read_value hm hj (c.profile hm hx),c.read_value hm hj (c.profile hm hy)]
  rfl

theorem neg (hx : x ∈ F.T.rising η) :
    (x⁻¹).eval (c.coord j) = -x.eval (c.coord j) := by
  rw [c.read_value hm hj ((c.profile hm hx).inv (by decide)),
    c.read_value hm hj (c.profile hm hx)]
  rfl

theorem conjugation (hx : x ∈ F.T.rising η) (hy : y ∈ F.T.rising η) :
    (x*y*x⁻¹).eval (c.coord j) = y.eval (c.coord j) := by
  rw [c.add hm hj ((F.T.rising η).mul_mem hx hy) ((F.T.rising η).inv_mem hx),
    c.add hm hj hx hy,c.neg hm hj hx]
  abel

theorem action (t : TorusPoints K F.rank) (hx : x ∈ F.T.rising η) :
    (F.T.τ t * x * (F.T.τ t)⁻¹).eval (c.coord j) =
      (character (e.weight j) t : K) * x.eval (c.coord j) := by
  conv_lhs => rw [← c.covers x hx,c.word.action]
  rw [c.evaluate hm hj]

end Chart

end Frame

end
end PhaseTwo.ManuscriptSpringer
