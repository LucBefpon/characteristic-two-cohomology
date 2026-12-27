import PhaseTwo.ManuscriptSpringerOpposite

/-!
# A single omitted simple-root coordinate gives the parabolic radical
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

theorem to_limit {x : G.Point K} (hx : x ∈ F.T.rising η) : F.HasLimit η x 1 := by
  intro b
  obtain ⟨f,hf,he⟩ := (show F.T.Collapses η x from hx) b
  refine ⟨f,by rw [hf,Point.one_eval,Algebra.algebraMap_self_apply],fun t => ?_⟩
  rw [he,F.T.flow_eq]

theorem preserves {x y : G.Point K} (hy : F.LineFixed η y) (hx : x ∈ F.T.rising η) :
    y*x*y⁻¹ ∈ F.T.rising η := by
  have h := (hy.limit.mul (to_limit hx)).mul hy.limit.inv
  rw [mul_one,mul_inv_cancel] at h
  intro b
  obtain ⟨f,hf,he⟩ := h b
  refine ⟨f,by rw [hf,Point.one_eval,Algebra.algebraMap_self_apply],fun t => ?_⟩
  rw [F.T.flow_eq,he]

namespace OppositeCharts
variable [IsAlgClosed K] (c : OppositeCharts d) (g : Geometry d) {i : d.roots}
  (hi : i.val ∈ simpleRoots d.roots)

include g hi

theorem contained (t : d.roots → K) (ht : t i = 0) :
    atPoint c.right.patch t ∈ F.T.rising (wallLine d i.val) := by
  apply c.right.word.positive
  intro j _ hj
  rw [c.positive]
  exact off_wall g hi j.property (fun h => hj ((congrArg t (Subtype.ext h)).symm.trans ht))

theorem vanishing [Algebra.FiniteType K A] (hr : d.RootRank) {x : G.Point K}
    (hx : x ∈ F.T.rising (wallLine d i.val)) : x.eval (c.right.coord i) = 0 := by
  obtain ⟨f,hf,he⟩ := to_limit hx (c.right.coord i)
  have hh : f = Polynomial.C (x.eval (c.right.coord i)) := by
    apply poly_units_ext
    intro z
    rw [he,eval_C,c.right.action (c.up_min g) (c.up_simple g hi) _
      (parabolic_le g hr hi hx),c.positive,character_pair,on_wall g hi,
      zpow_zero,Units.val_one,one_mul]
  rw [hh,eval_C] at hf
  exact hf.trans (c.right.identity (c.up_min g) (c.up_simple g hi))

theorem stable [Algebra.FiniteType K A] (hr : d.RootRank) (s : K) (t : d.roots → K) (ht : t i = 0) :
    ∃ v : d.roots → K, v i = 0 ∧
      (c.lower.q i).u s * atPoint c.right.patch t * ((c.lower.q i).u s)⁻¹ =
        atPoint c.right.patch v := by
  have hf : F.LineFixed (wallLine d i.val) ((c.lower.q i).u s) :=
    (c.lower.q i).line_fixed (by rw [c.negative,neg_pair,on_wall g hi,neg_zero]) s
  have h := preserves hf (c.contained g hi t ht)
  exact ⟨_,c.vanishing g hi hr h,(c.right.covers _ (parabolic_le g hr hi h)).symm⟩

end OppositeCharts

end
end PhaseTwo.ManuscriptSpringer
