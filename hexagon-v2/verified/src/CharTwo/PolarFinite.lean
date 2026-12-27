import CharTwo.PolarWeight
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Finite polynomial maps with distinct pure leading powers -/
namespace CharTwo.Polar
open MvPolynomial
noncomputable section
set_option autoImplicit false
variable {K ι : Type} [Field K] [Fintype ι]
local notation "R" => MvPolynomial ι K

def box (m : ι → ℕ) (b : ∀ i, Fin (m i)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => b i

def boxSpan (B : Subalgebra K R) (m : ι → ℕ) : Submodule B R :=
  Submodule.span B (Set.range fun b => monomial (box m b) 1)

theorem monomial_mem (B : Subalgebra K R) (m : ι → ℕ) {u : ι →₀ ℕ}
    (hu : monomial u 1 ∈ boxSpan B m) (c : K) : monomial u c ∈ boxSpan B m := by
  have h := (boxSpan B m).smul_mem (⟨_,B.algebraMap_mem c⟩ : B) hu
  change C c * monomial u 1 ∈ _ at h
  rwa [C_mul_monomial,mul_one] at h

theorem box_mem (B : Subalgebra K R) (m : ι → ℕ) {u : ι →₀ ℕ} (hu : ∀ i, u i < m i) :
    monomial u 1 ∈ boxSpan B m := by
  let b : ∀ i, Fin (m i) := fun i => ⟨u i,hu i⟩
  have he : box m b = u := by
    apply Finsupp.equivFunOnFinite.injective
    rw [box,Equiv.apply_symm_apply]
    rfl
  exact Submodule.subset_span ⟨b,by dsimp only;rw [he]⟩

theorem finite_triangular (B : Subalgebra K R) (w : ι → ℤ) (hw : ∀ i, 0 < w i)
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (f : ι → R) (hf : ∀ i, f i ∈ B)
    (hl : ∀ i u, u ∈ (f i - X i ^ (m i)).support → degree w u < (m i : ℤ)*w i) :
    Module.Finite B R := by
  classical
  have step (n : ℕ) (u : ι →₀ ℕ) (hu : degree w u < n) :
      monomial u 1 ∈ boxSpan B m := by
    induction n generalizing u with
    | zero => exact ((degree_nonneg hw u).not_gt hu).elim
    | succ n ih =>
      by_cases hx : ∀ i, u i < m i
      · exact box_mem B m hx
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      let v := u - Finsupp.single i (m i)
      have he : Finsupp.single i (m i) + v = u :=
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)
      rw [← he,degree_add,degree_single] at hu
      have hp : 0 < (m i : ℤ)*w i := mul_pos (by exact_mod_cast hm i) (hw i)
      have ha : f i * monomial v 1 ∈ boxSpan B m :=
        (boxSpan B m).smul_mem (⟨_,hf i⟩ : B) (ih v (by omega))
      have hb : (f i - X i ^ (m i)) * monomial v 1 ∈ boxSpan B m := by
        rw [as_sum (f i - X i ^ (m i)),Finset.sum_mul]
        apply Submodule.sum_mem
        intro b h
        rw [monomial_mul_monomial,mul_one]
        apply monomial_mem
        have := hl i b h
        exact ih _ (by rw [degree_add];omega)
      have hd := (boxSpan B m).sub_mem ha hb
      rwa [sub_mul,sub_sub_cancel,X_pow_eq_monomial,monomial_mul_monomial,one_mul,he] at hd
  have ht : boxSpan B m = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [as_sum x]
    exact Submodule.sum_mem _ (fun u _ => monomial_mem B m
      (step ((degree w u).toNat+1) u (by omega)) _)
  constructor
  rw [← ht]
  exact Submodule.fg_span (Set.finite_range _)

end
end CharTwo.Polar
