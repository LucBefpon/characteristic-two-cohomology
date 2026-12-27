import PhaseTwo.ManuscriptSpringerProfile

/-!
# The leading coefficient has the expected cocharacter degree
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

variable [Infinite K] {x : G.Point K}

theorem scale_arc (h : x ∈ F.T.rising η) (t : Kˣ) (b : A) :
    (arc h).eval ((conjugate (F.T.τ (cocharacter η t))⁻¹).pull b) =
      ((arc h).eval b).comp (Polynomial.C (t : K) * X) := by
  apply poly_units_ext
  intro z
  rw [eval_comp,eval_mul,eval_C,eval_X,← Units.val_mul,
    ← specializeAt_eval,← specializeAt_eval,at_unit,at_unit]
  change (F.T.flow η t (F.T.flow η z x)).eval b = _
  have he : cocharacter η (t*z) = cocharacter η t * cocharacter η z :=
    funext fun _ => mul_zpow _ _ _
  rw [F.T.flow_eq,F.T.flow_eq,F.T.flow_eq,he,map_mul]
  simp only [mul_inv_rev,mul_assoc]

theorem OrderAt.leading (h : OrderAt η n x) (hn : 0 < n) :
    ∃ v : G.lie, Profile η n x v ∧ Eigen η n v := by
  obtain ⟨hx,hf⟩ := h
  let v : G.lie := ⟨Dual.ofLin G ((lcoeff K n).comp (arc hx).eval.toLinearMap),by
    intro b c
    change ((arc hx).eval (b*c)).coeff n =
      G.ε b * ((arc hx).eval c).coeff n + G.ε c * ((arc hx).eval b).coeff n
    rw [map_mul,coeff_pair hn (hf b),initial,initial,mul_comm _ (G.ε c),add_comm]⟩
  have hv (b : A) : v.val.lin b = ((arc hx).eval b).coeff n := rfl
  refine ⟨v,⟨hx,hf,fun b => (hv b).symm⟩,fun t => ?_⟩
  apply Subtype.ext
  apply Dual.ext
  intro b
  rw [localAd,Hom.tangent_apply,hv,scale_arc hx,comp_C_mul_X_coeff,mul_comm]
  rfl

theorem OrderAt.identity (h : ∀ n : ℕ, OrderAt η n x) : x = 1 := by
  obtain ⟨hx,_⟩ := h 0
  have he : arc hx = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    rw [Point.one_eval,Polynomial.algebraMap_eq]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    change ((arc hx).eval b).coeff i = (Polynomial.C _).coeff i
    rw [coeff_C]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl,initial]
    rw [ite_eq_right hi]
    obtain ⟨_,hf⟩ := h (i+1)
    exact hf b i (by omega) (by omega)
  rw [← at_one hx,he,map_one]

end
end PhaseTwo.ManuscriptSpringer
