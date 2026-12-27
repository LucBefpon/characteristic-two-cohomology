import CharTwo.VertexCharacters
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval

/-! # A polynomial over an extension cannot vanish on an infinite subfield box -/
namespace PhaseTwo.SeparablePoint
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MvPolynomial

variable {L R I : Type} [Field L] [CommRing R] [Algebra L R] [IsDomain R]

theorem box (p : MvPolynomial I L) (B : Set R) (hB : B.Infinite)
    (h : ∀ x : I → R, (∀ i, x i ∈ B) → aeval x p = 0)
    (S : Finset I) (y : I → R) (hy : ∀ i ∉ S, y i ∈ B) :
    aeval y p = 0 := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty => exact h y fun i => hy i (Finset.notMem_empty _)
  | @insert i s _ ih =>
    let f : I → Polynomial R := fun j => if j = i then Polynomial.X else Polynomial.C (y j)
    let g (r : R) := (Polynomial.aeval (R := R) r).restrictScalars L
    have hg (r : R) : g r (aeval f p) = aeval (Function.update y i r) p := by
      rw [comp_aeval_apply]
      congr 2
      funext j
      by_cases he : j = i
      · subst j
        change Polynomial.aeval (R := R) r (if i = i then Polynomial.X else Polynomial.C (y i)) = _
        rw [ite_eq_left rfl,Polynomial.aeval_X,Function.update_self]
      change Polynomial.aeval (R := R) r (if j = i then Polynomial.X else Polynomial.C (y j)) = _
      rw [ite_eq_right he,Polynomial.aeval_C,Algebra.algebraMap_self_apply,Function.update_of_ne he]
    have hz : aeval f p = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply hB.mono
      intro r hr
      rw [Set.mem_ofPred_eq,Polynomial.eval_zero]
      change g r (aeval f p) = 0
      rw [hg]
      apply ih
      intro j hj
      by_cases he : j = i
      · subst j
        rwa [Function.update_self]
      rw [Function.update_of_ne he]
      exact hy j (by simp [he,hj])
    simpa only [hz,map_zero,Function.update_eq_self] using (hg (y i)).symm

theorem base_point {K : Type} [Field K] [Infinite K] [Algebra K L] [Fintype I]
    {p : MvPolynomial I L} (hp : p ≠ 0) :
    ∃ x : I → K, aeval (fun i => algebraMap K L (x i)) p ≠ 0 := by
  classical
  by_contra! h
  apply hp
  let R := MvPolynomial I L
  let u := algebraMap K L
  let v := Algebra.ofId L R
  have hb : Set.Infinite (Set.range (v ∘ u)) := Set.infinite_range_of_injective
    (v.injective.comp u.injective)
  rw [← aeval_X_left_apply p]
  refine box p _ hb ?_ Finset.univ _ (fun i hi => (hi (Finset.mem_univ _)).elim)
  intro y hy
  choose x hx using hy
  have he : y = fun i => v (u (x i)) := funext fun i => (hx i).symm
  rw [he,← comp_aeval_apply (fun i => u (x i)) v]
  exact (congrArg v (h x)).trans (map_zero _)

end
end PhaseTwo.SeparablePoint
