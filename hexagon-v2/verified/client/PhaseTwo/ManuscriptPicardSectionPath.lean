import PhaseTwo.ManuscriptPicardSectionFrame

/-! # Ordinary and toral paths in the group -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.Symbol.RationalPath
open PhaseTwo.Manuscript.Forms.Parameter

variable [Infinite K]

omit [Infinite K] in
theorem scale_first {u : K → K} {a b : K} (h : First u a b) (c : K) :
    First (fun t => u (c*t)) a (c*b) := by
  obtain ⟨P,Q,hq,hp,h⟩ := h
  refine ⟨C c*P.comp (C c*X),Q.comp (C c*X),?_,?_,fun t => ?_⟩
  · rwa [eval_comp,eval_mul,eval_X,mul_zero]
  · rw [eval_mul,eval_C,eval_comp,eval_comp,eval_mul,eval_X,mul_zero,hp]
    ring
  rw [eval_comp,eval_mul,eval_C,eval_X,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,
    h,pow_one,pow_one]
  ring

omit [Infinite K] in
theorem scale {y : K → G.Point K} (h : HasVelocity y v) (c : K) :
    HasVelocity (fun t => y (c*t)) (c • v) := fun a => scale_first (h a) c

theorem inverse {y : K → G.Point K} (h : HasVelocity y v) :
    HasVelocity (fun t => (y t)⁻¹) (-v) := by
  obtain ⟨w,hw⟩ := HasVelocity.exists_of_first (fun t => (y t)⁻¹) (by
    intro a
    have h' := h (G.σ a)
    rw [G.counit_inv] at h'
    exact ⟨_,h'⟩)
  have he : v+w = 0 := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    have hh := (h.mul hw) a
    simp only [mul_inv_cancel] at hh
    exact hh.unique (HasVelocity.one G a)
  rwa [eq_neg_of_add_eq_zero_right he] at hw

theorem path [Algebra.FiniteType K A] (g : Geometry d) (v : G.lie) :
    ∃ y : K → G.Point K, HasVelocity y v := by
  obtain ⟨S,y,hy,rfl⟩ := ad_expansion F.T v
  induction S using Finset.induction_on with
  | empty => exact ⟨_,by rw [Finset.sum_empty];exact HasVelocity.one G⟩
  | @insert i S hi ih =>
    obtain ⟨k,hk⟩ := ih (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    obtain ⟨hw,hn⟩ := hy i (Finset.mem_insert_self i S)
    rw [Finset.sum_insert hi]
    by_cases he : i = 0
    · subst i
      exact ⟨_,(F.T.line_velocity (g.central _ hw)).mul hk⟩
    obtain ⟨q,hq⟩ := g.lift ((d.mem_signedRoots i).mpr (g.support i he _ hn hw)) hw
    have hh := velocity q 1
    rw [one_smul,hq] at hh
    exact ⟨_,hh.mul hk⟩

omit [Infinite K] in
theorem substitute {u : K → K} {a : K} (h : First u 0 a) (P : K[X]) :
    First (fun t => P.eval (u t)) (P.coeff 0) (a*P.coeff 1) := by
  induction P using Polynomial.induction_on with
  | C b =>
    simp only [eval_C,coeff_C,ite_eq_right one_ne_zero,mul_zero]
    exact First.constant _
  | add p q hp hq =>
    simp only [eval_add,coeff_add,mul_add]
    exact hp.add hq
  | monomial n b ih =>
    rw [pow_succ,←mul_assoc,coeff_mul_X_zero,coeff_mul_X]
    simpa only [eval_mul,eval_X,zero_mul,mul_zero,add_zero,mul_comm _ a] using ih.mul h

theorem delta (q : F.Parameter a) (z : K) :
    HasVelocity (fun t => q.u ((↑((unitLine 1 t)⁻¹) : K)*z - z)) ((-z) • vector q) := by
  have ht := ((unitLine_inv (1:K)).mul (First.constant z)).add (First.constant (-z))
  simp only [one_mul,mul_zero,zero_sub,add_zero,add_neg_cancel,mul_neg,mul_one,
    ←sub_eq_add_neg] at ht
  intro a
  have he := substitute ht (q.path.eval a)
  simp only [coeff_zero_eq_eval_zero,←Point.specializeAt_eval,q.path_at,q.zero,
    Point.one_eval,Algebra.algebraMap_self_apply,←PhaseTwo.Manuscript.Forms.Parameter.vector_apply] at he
  exact he

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
