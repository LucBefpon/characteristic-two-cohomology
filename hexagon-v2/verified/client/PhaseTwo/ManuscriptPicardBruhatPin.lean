import PhaseTwo.ManuscriptPicardBruhatFlow

/-!
# The positive parameter in a rank-one pin is nontrivial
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

theorem pin_nonzero (g : Geometry d) (ha : a ∈ d.roots) (r : Pin d a) :
    r.plus.u 1 ≠ 1 := by
  intro hz
  have he := r.one
  rw [hz,one_mul,mul_one] at he
  have hr : r.n ∈ F.T.rising (-d.twiceRho) := by
    rw [←he]
    apply root_mem
    rw [neg_pair,pair_neg',neg_neg]
    exact g.support.positive _ ha
  have hf : F.Implements r.n 1 := by
    intro t
    obtain ⟨u,hu,_⟩ := r.implements t
    have h := (((to_limit hr).inv.mul (LineFixed.torus _ t).limit).mul (to_limit hr))
    rw [inv_one,one_mul,mul_one,hu] at h
    exact ⟨t,hu.trans (h.constant (LineFixed.torus _ u).limit),fun _ => rfl⟩
  have hh := congrArg (fun e : Module.End ℤ F.P => e a) (r.implements.unique hf)
  change d.rootReflection a a = a at hh
  rw [d.reflection_neg a ha] at hh
  have hp := g.support.positive a ha
  have hm := g.support.positive (-a) (hh.symm ▸ ha : -a ∈ d.roots)
  rw [height,neg_pair] at hm
  rw [height] at hp
  omega

theorem pin_value (g : Geometry d) (c : OppositeCharts d)
    (hi : i.val ∈ simpleRoots d.roots) (q : F.Parameter i.val) (t : K) :
    (q.u t).eval (c.right.coord i) =
      t * (PhaseTwo.Manuscript.Forms.Parameter.vector q).val.lin (c.upper.b i) := by
  have h := root_profile q (η := d.twiceRho) (n := 2)
    (g.support.height_simple g.reduced hi) (by decide) t
  rw [c.right.read_value (c.up_min g) (c.up_simple g hi) h]
  rfl

theorem vanishing (g : Geometry d) (c : OppositeCharts d)
    (hi : i.val ∈ simpleRoots d.roots) (hx : x ∈ F.T.rising d.twiceRho)
    (hz : x.eval (c.right.coord i) = 0) : x ∈ F.T.rising (wallLine d i.val) := by
  have h := c.contained g hi (fun j => x.eval (c.right.coord j)) hz
  rwa [c.right.covers _ hx] at h

theorem pin_onto (g : Geometry d) (c : OppositeCharts d)
    (hi : i.val ∈ simpleRoots d.roots) (r : Pin d i.val) (b : K) :
    ∃ t, (r.plus.u t).eval (c.right.coord i) = b := by
  have hn : (PhaseTwo.Manuscript.Forms.Parameter.vector r.plus).val.lin (c.upper.b i) ≠ 0 := by
    intro he
    have hm := vanishing g c hi (root_mem r.plus (g.support.positive _ i.property) 1)
      (by rw [pin_value g c hi,he,mul_zero])
    exact pin_nonzero g i.property r ((to_limit hm).constant (r.plus.line_fixed (on_wall g hi) 1).neg.limit)
  exact ⟨_,(pin_value g c hi _ _).trans (div_mul_cancel₀ b hn)⟩

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
