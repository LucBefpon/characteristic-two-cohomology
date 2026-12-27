import CharTwo.SymbolScalars

/-!
# Universal property of the associated graded

An additive map defined grade by grade descends if it kills one higher
order in every degree. The multiplication and unit laws need only be
checked on representatives.
-/

namespace CharTwo.Symbol
open Polynomial
set_option autoImplicit false
noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]
variable (W : ℕ → Ideal A) [Filtration W]

section Lift
variable {M : Type*} [AddCommGroup M]

/-- Compatible additive maps on filtered pieces with values in one group. -/
structure OnPieces (M : Type*) [AddCommGroup M] where
  val : ∀ n a, a ∈ W n → M
  add : ∀ n a b ha hb, val n (a + b) ((W n).add_mem ha hb) = val n a ha + val n b hb
  kill : ∀ n a ha, a ∈ W (n+1) → val n a ha = 0

namespace OnPieces
variable {W} (f : OnPieces W M)

omit [Filtration W] in
theorem val_zero (n : ℕ) (h : (0 : A) ∈ W n) : f.val n 0 h = 0 :=
  f.kill n 0 h (W _).zero_mem

omit [Filtration W] in
theorem val_congr (n : ℕ) {a b : A} {ha : a ∈ W n} {hb : b ∈ W n} (e : a = b) :
    f.val n a ha = f.val n b hb := by subst a; rfl

def atCoeff (p : rees W) (n : ℕ) : M := f.val n (p.val.coeff n) (coeff_mem W p n)

theorem atCoeff_add (p r : rees W) (n : ℕ) :
    f.atCoeff (p + r) n = f.atCoeff p n + f.atCoeff r n := by
  unfold atCoeff
  rw [← f.add]
  exact f.val_congr n (coeff_add _ _ _)

theorem sum_eq (p : rees W) {s : Finset ℕ} (hs : p.val.support ⊆ s) :
    ∑ n ∈ p.val.support, f.atCoeff p n = ∑ n ∈ s, f.atCoeff p n := by
  apply Finset.sum_subset hs
  intro n _ hn
  exact f.kill _ _ _ (by rw [notMem_support_iff.mp hn]; exact (W _).zero_mem)

def onRees : rees W →+ M :=
  AddMonoidHom.mk' (fun p : rees W => ∑ n ∈ p.val.support, f.atCoeff p n) (by
    intro p r
    have hs : (p + r).val.support ⊆ p.val.support ∪ r.val.support := support_add
    rw [f.sum_eq _ hs, f.sum_eq p (Finset.subset_union_left (s₂ := r.val.support)),
      f.sum_eq r (Finset.subset_union_right (s₁ := p.val.support)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => f.atCoeff_add _ _ n))

theorem onRees_mono (n : ℕ) (a : A) (ha : a ∈ W n) :
    f.onRees (mono W n a ha) = f.val n a ha := by
  change (∑ j ∈ (mono W n a ha).val.support, f.atCoeff (mono W n a ha) j) = _
  rw [f.sum_eq _ (support_monomial_subset n a), Finset.sum_singleton]
  exact f.val_congr n (coeff_monomial_same _ _)

theorem onRees_kill (p : rees W) (hp : p ∈ shift W) : f.onRees p = 0 :=
  Finset.sum_eq_zero (fun i _ => f.kill i _ _ (hp i))

def lift : Gr W →+ M := descend W f.onRees f.onRees_kill

@[simp] theorem lift_term (n : ℕ) (a : A) (ha : a ∈ W n) :
    f.lift (term W n a ha) = f.val n a ha := by
  unfold lift term
  rw [descend_grMk, onRees_mono]

end OnPieces
end Lift

section Ring
variable {W}

/-- Upgrade an additive map to a ring homomorphism by checking products of terms. -/
def ringOfTerms (f : Gr W →+ B) (one : f 1 = 1)
    (mul : ∀ n m a b ha hb, f (term W n a ha * term W m b hb) =
      f (term W n a ha) * f (term W m b hb)) : Gr W →+* B where
  __ := f
  map_one' := one
  map_mul' := by
    intro x y
    change f (x * y) = f x * f y
    induction x using gr_induction W with
    | zero => simp
    | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul]
    | hom n a ha =>
      induction y using gr_induction W with
      | zero => simp
      | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
      | hom m b hb => exact mul _ _ _ _ _ _

theorem ringHom_ext {f g : Gr W →+* B}
    (h : ∀ n a ha, f (term W n a ha) = g (term W n a ha)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using gr_induction W with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom n a ha => exact h _ _ _

end Ring
end
end CharTwo.Symbol
