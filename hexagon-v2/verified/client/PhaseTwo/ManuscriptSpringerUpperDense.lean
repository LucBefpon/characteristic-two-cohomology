import PhaseTwo.ManuscriptSpringerPoints
import PhaseTwo.ManuscriptSpringerGenerate
import PhaseTwo.ManuscriptSpringerOpposite

/-!
# The separable points in the positive unipotent subgroup are dense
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

namespace Descent
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

variable [IsAlgClosed L] [Algebra.FiniteType K A] [IsDomain (L ⊗[K] A)] [Infinite D]

theorem root_mem_closure (g : Geometry d) (hb : b ∈ d.roots) (hD : Split D F y)
    (q : F.Parameter b) (hv : PhaseTwo.Manuscript.Forms.Parameter.vector q ≠ 0) (t : L) :
    q.u t ∈ Hull.closure (subgroup D d y) := by
  obtain ⟨c,hc,hh⟩ := rational_root g hb hD q hv
  apply (Hull.mem _ _).mpr
  intro a ha
  have he : (Path.scale q.path c).eval a = 0 := by
    apply subfield_ext (D := D)
    intro z hz
    rw [← specializeAt_eval,scale_at,q.path_at]
    exact ha _ ⟨root_mem q (g.support.positive _ hb) _,hh _ hz⟩
  have hw := congrArg (eval (c⁻¹*t)) he
  rw [← specializeAt_eval,scale_at,mul_inv_cancel_left₀ hc,q.path_at,eval_zero] at hw
  exact hw

theorem upper_dense (g : Geometry d) (hD : Split D F y) :
    F.T.rising d.twiceRho ≤ Hull.closure (subgroup D d y) := by
  obtain ⟨c⟩ := oppositeCharts g (ManuscriptBound.root_rank g)
  apply c.upper.generate
  intro i z
  have hi : c.upper.weight i ∈ d.roots := by rw [c.positive];exact i.property
  apply root_mem_closure g hi hD
  intro h
  have he := c.upper.dual i i
  rw [h,ite_eq_left rfl] at he
  exact zero_ne_one he

end Descent

end
end PhaseTwo.ManuscriptSpringer
