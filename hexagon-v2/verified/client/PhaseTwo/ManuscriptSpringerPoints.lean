import PhaseTwo.ManuscriptSpringerRationalRoot

/-!
# The subgroup defined over the intermediate field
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

theorem RationalPoint.one (D : IntermediateField K L) (G : AffineGroup K A) :
    RationalPoint D (1 : (G.extendField L).Point L) := by
  intro a
  rw [Point.one_eval,Algebra.algebraMap_self_apply,G.extendField_ε]
  exact D.algebraMap_mem _

theorem RationalPoint.inv (h : RationalPoint D y) : RationalPoint D y⁻¹ := by
  intro a
  rw [Point.inv_eval,G.extendField_σ]
  exact h _

theorem RationalPoint.mul {x : (G.extendField L).Point L}
    (h : RationalPoint D x) (k : RationalPoint D y) : RationalPoint D (x*y) := by
  intro a
  rw [← G.restrictPoint_eval,map_mul,Point.mul_eval]
  generalize G.Δ a = u
  induction u using TensorProduct.inductionOn with
  | add r s hr hs => rw [map_add]; exact D.add_mem hr hs
  | tmul r s => rw [productMap_apply_tmul]; exact D.mul_mem (h r) (k s)

def subgroup (D : IntermediateField K L) (d : F.Data) (y : (G.extendField L).Point L) :
    Subgroup ((G.extendField L).Point L) where
  carrier := {u | u ∈ F.T.rising d.twiceRho ∧ RationalPoint D (y*u*y⁻¹)}
  one_mem' := ⟨(F.T.rising _).one_mem,by rw [mul_one,mul_inv_cancel];exact RationalPoint.one _ _⟩
  mul_mem' := by
    intro u v hu hv
    exact ⟨(F.T.rising _).mul_mem hu.1 hv.1,by
      simpa only [mul_assoc,inv_mul_cancel_left] using hu.2.mul hv.2⟩
  inv_mem' := by
    intro u hu
    exact ⟨(F.T.rising _).inv_mem hu.1,by
      simpa only [mul_inv_rev,inv_inv,mul_assoc] using hu.2.inv⟩

theorem subfield_ext [Infinite D] {f : L[X]} (h : ∀ x ∈ D, eval x f = 0) : f = 0 := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective D.val.injective).mono
  rintro _ ⟨x,rfl⟩
  change eval (x:L) f = Polynomial.eval (x:L) 0
  rw [h _ x.property,eval_zero]

end Descent

end
end PhaseTwo.ManuscriptSpringer
