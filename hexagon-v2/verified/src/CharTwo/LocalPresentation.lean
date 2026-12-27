import CharTwo.LocalSymbol

/-!
# An actual presentation for the finite lifting theorem

The input rings are the associated graded of cycles, the iterated
cohomology of the two homogeneous parts and the associated graded of
the representative filtration on cohomology.
-/
namespace CharTwo.Local.Split
noncomputable section
open MvPolynomial Symbol Frontier.Lift
variable {ι K : Type} [Field K] (P : Split ι K)

/-- The unique graded cycle symbol with specified leading polynomial,
when it exists. -/
def mark (_n : ℕ) (x : Q ι K) : P.CycleGr := Function.invFun P.leading x

theorem leading_mark {n : ℕ} {x : Q ι K} (hx : P.orders.Actual n x) :
    P.leading (P.mark n x) = x := by
  obtain ⟨z, hz, he⟩ := P.actual_term hx
  exact Function.invFun_eq ⟨term P.cycleFiltration n z hz, (P.leading_term hz).trans he⟩

theorem mark_term {n : ℕ} {z : P.D.cycles} (hz : z ∈ P.cycleFiltration n) :
    P.mark n (homogeneousComponent n z.val) = term P.cycleFiltration n z hz :=
  P.leading_injective ((P.leading_mark (P.term_actual hz)).trans (P.leading_term hz).symm)

theorem actualZero {n : ℕ} {x : Q ι K} (hx : P.orders.Hit n x) :
    P.ν (P.mark n x) = 0 := by
  obtain ⟨hh, y, hy⟩ := hx
  let z : P.D.cycles := ⟨P.D.d y, P.D.sq y⟩
  have hr : z.val - x ∈ origin ι K ^ (n+1) := hy
  have hz : z ∈ P.cycleFiltration n := by
    have h := (origin ι K ^ n).add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) hr)
      (homogeneous_origin (P.mem_H.mp hh))
    rwa [sub_add_cancel] at h
  have he : homogeneousComponent n z.val = x := by
    have h := high_component hr
    rw [map_sub, hom_component_self (P.mem_H.mp hh), sub_eq_zero] at h
    exact h
  rw [← he, P.mark_term hz]
  exact (grClass_zero_iff _ _ hz).mpr ⟨y, by
    change P.D.d y - P.D.d y ∈ _
    rw [sub_self]
    exact Ideal.zero_mem _⟩

variable [CharP K 2] [Finite ι]

theorem π_mark {n : ℕ} {x : Q ι K} (hx : P.orders.Actual n x) :
    P.π (P.mark n x) = P.pageClass x := by rw [π_apply, leading_mark P hx]

theorem π_proj_zero {r : P.CycleGr} (h : P.π r = 0) (n : ℕ) :
    P.π (proj P.cycleFiltration n r) = 0 := by
  have hz := P.leading_closed r
  rw [π_apply, P.pageClass_eq hz] at h
  rw [π_apply, P.leading_proj, P.pageClass_eq (P.closed_component hz n),
    P.label_zero_early _ (component_hom _ _)]
  exact P.early_component hz h n

theorem graded_kernel (S : AddSubgroup P.CycleGr)
    (hs : ∀ n x, P.orders.Actual n x → P.π (P.mark n x) = 0 → P.mark n x ∈ S) :
    ∀ r, P.π r = 0 → r ∈ S := by
  intro r hr
  obtain ⟨p, rfl⟩ := grMk_surjective P.cycleFiltration r
  rw [← sum_term P.cycleFiltration p]
  apply S.sum_mem
  intro n _
  have h := P.π_proj_zero hr n
  rw [proj_grMk] at h
  have hx := P.term_actual (coeff_mem P.cycleFiltration p n)
  rw [← P.mark_term (coeff_mem P.cycleFiltration p n)] at h ⊢
  exact hs _ _ hx h

def presentation : Presentation (Q ι K) P.CycleGr P.E₂ P.ClassGr where
  X := P.orders
  u := P.π
  v := P.ν
  mark := P.mark
  label _ := P.pageClass

/-- All hypotheses of the abstract two-step correction mechanism,
before any domain or dimension assumptions. -/
theorem compatible : P.presentation.Compatible where
  good := P.good
  onto := P.ν_surjective
  squares := P.π_squares
  represents := fun h => P.π_mark h
  earlyZero := by
    intro n x hx
    have h := P.closed_of_cycle hx
    change P.pageClass x = 0 ↔ P.orders.Early n x
    rw [P.pageClass_eq h, P.label_zero_early h (P.mem_H.mp hx.1)]
  actualZero := fun h => P.actualZero h
  graded := P.graded_kernel
  spanning := P.spanning

theorem ker_le (r : P.CycleGr) (h : P.π r = 0) : P.ν r = 0 :=
  Presentation.factor_zero P.compatible r h

end
end CharTwo.Local.Split
