import PhaseTwo.ManuscriptEarlyFormsCharts

/-! # Density from rational curves in every tangent direction -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

open CharTwo.Symbol.RationalPath MvPolynomial

variable {r : ℕ}

theorem leading [Module.Finite L H.lie] (b : Module.Basis (Fin r) L H.lie)
    {n : ℕ} {z : B} (hz : z ∈ H.m ^ n) :
    ∃ p : MvPolynomial (Fin r) L, send b p = term (adic H.m) n z hz ∧
      ∀ (f : L → H.Point L) (v : H.lie), HasVelocity f v →
        Leading n (fun t => (f t).eval z) (aeval (b.equivFun v) p) := by
  induction n generalizing z with
  | zero =>
    refine ⟨C (H.ε z),?_,fun f v h => ?_⟩
    · rw [C_eq_algebraMap,AlgHom.commutes]
      exact (H.residue_term z).symm
    rw [aeval_C,Algebra.algebraMap_self_apply]
    exact (h z).leading
  | succ n ih =>
    have hm : z ∈ H.m ^ n * H.m := by rw [← pow_succ];exact hz
    suffices ∀ (x : B) (hx : x ∈ H.m ^ n * H.m),
        ∃ p : MvPolynomial (Fin r) L,
          send b p = term (adic H.m) (n+1) x (by rw [adic,pow_succ];exact hx) ∧
          ∀ (f : L → H.Point L) (v : H.lie), HasVelocity f v →
            Leading (n+1) (fun t => (f t).eval x) (aeval (b.equivFun v) p) from this z hm
    intro x hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      obtain ⟨p,hp,h⟩ := ih hx
      have hy' : y ∈ H.m ^ 1 := by simpa only [pow_one]
      refine ⟨p * linear b y,?_,fun f v hf => ?_⟩
      · rw [map_mul,hp,send_linear,H.linearSymbol_mem hy',term_mul]
      simp only [map_mul,linear_value]
      have hk := hf y
      simp only [RationalPath.First,(H.mem_m _).mp hy,sub_zero] at hk
      exact (h f v hf).mul hk
    | add x hx y hy ix iy =>
      obtain ⟨p,hp,h⟩ := ix
      obtain ⟨q,hq,k⟩ := iy
      refine ⟨p+q,by rw [map_add,hp,hq,term_add],fun f v hf => ?_⟩
      simp only [map_add]
      exact (h f v hf).add (k f v hf)

theorem dense [Infinite L] [Algebra.FiniteType L B] [IsDomain B] {S : Set (H.Point L)}
    (h : ∀ v : H.lie, ∃ f : L → H.Point L, HasVelocity f v ∧ ∀ t, f t ∈ S)
    {z : B} (hz : ∀ g ∈ S, g.eval z = 0) : z = 0 := by
  let := finiteLie H
  let := Algebra.FiniteType.isNoetherianRing L B
  have hn : H.m ≠ ⊤ := fun he => one_ne_zero
    ((H.ε.map_one).symm.trans ((H.mem_m _).mp (H.m.eq_top_iff_one.mp he)))
  apply CharTwo.adic_separated H.m hn
  intro n
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top];trivial
  | succ n ih =>
    let b := Module.finBasis L H.lie
    obtain ⟨p,hp,he⟩ := leading b ih
    have h0 : p = 0 := by
      apply Lattice.polynomial_zero
      intro x
      obtain ⟨v,rfl⟩ := b.equivFun.surjective x
      obtain ⟨f,hf,hs⟩ := h v
      exact (he f v hf).vanish (fun t => hz _ (hs t))
    rw [h0,map_zero] at hp
    exact (term_eq_zero_iff (adic H.m) ih).mp hp.symm

end
end PhaseTwo.Manuscript.Forms
