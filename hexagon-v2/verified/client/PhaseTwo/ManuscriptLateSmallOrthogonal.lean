import PhaseTwo.ManuscriptLateSmallStable

/-! # Corollary 12.4, preservation of the quadratic forms -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

theorem fixes (g : Sp.Mat s R) :
    g.val * sympJ R s * g.val.transpose = sympJ R s := by
  have h := Sp.Mat.right g
  rw [Sp.Mat.reverse,← mul_assoc,← mul_assoc] at h
  have he := congrArg (· * sympJ R s) h
  rw [mul_assoc _ (sympJ R s),Sp.square,mul_one,one_mul] at he
  exact he

namespace Realization
variable (E : Realization n alt s R) {g h : Sp.Mat s R}

theorem unit (p : E.Stable g h) (q : E.Stable g⁻¹ h⁻¹) : IsUnit (E.action p) := by
  have ht : E.action q * E.action p = 1 := by
    have u : E.Stable (g⁻¹*g) (h⁻¹*h) := by
      rw [inv_mul_cancel,inv_mul_cancel]
      intro x
      refine ⟨x,?_⟩
      simp [Sp.Mat.one]
    have v : E.action u = 1 := by
      symm
      apply E.unique
      simp [Sp.Mat.one]
    rw [← E.mul q p u,v]
  exact ⟨⟨E.action p,E.action q,E.inverse p q,ht⟩,rfl⟩

theorem preserves [CharP R 2] [NoZeroDivisors R]
    (p : E.Stable g h) (hs : s = 1 ∨ s = 2) (hr : alt = false → g = h) :
    SO.Preserves (E.action p) := by
  constructor
  · intro i j
    have he : g = h := hr (by cases alt <;> [rfl; exact Fin.elim0 j])
    subst h
    have hx := E.acts p (Pi.single (.inr j) 1)
    rw [E.radical,fixes,← E.radical j] at hx
    have hh := E.inj hx
    rw [Matrix.mulVec_single_one] at hh
    simpa only [Matrix.col_apply,Matrix.one_apply,Pi.single_apply] using congrFun hh i
  intro x
  have he := E.norm ((E.action p).mulVec x)
  rw [E.acts,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_pow,mul_pow,determinant_square,
    determinant_square,one_mul,mul_one,E.norm] at he
  rcases hs with rfl|rfl
  · rw [mul_one] at he
    exact CharTwo.sq_injective he.symm
  rw [pow_mul,pow_mul] at he
  exact CharTwo.sq_injective (CharTwo.sq_injective he.symm)

end Realization

end
end PhaseTwo.ManuscriptLate.Small
