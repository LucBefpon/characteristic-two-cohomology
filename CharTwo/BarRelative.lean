import CharTwo.BarBasis
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Substitution in the bar complex over a test algebra

For a finite basis b of the augmentation ideal V and an R-valued matrix
q, put the corresponding linear transformation in each input slot.
The result takes values in R. Applying any K-linear functional to the
values gives an ordinary K-valued bar cochain.
-/

namespace CharTwo.Bar.Relative
noncomputable section
open Cochain

variable {K V β R : Type} [Field K] [NonUnitalRing V] [Module K V]
    [Fintype β] [CommRing R] [Algebra K R] (b : Module.Basis β K V)
    (q : V →ₗ[K] β → R)

def value : List V → Cochain K V →ₗ[K] R
  | [] =>
    { toFun f := algebraMap K R (f [])
      map_add' f g := map_add _ (f []) (g [])
      map_smul' c f := by rw [Cochain.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def] }
  | x :: l =>
    { toFun f := ∑ j, q x j * value l (shift (b j) f)
      map_add' f g := by
        have h (y : V) : shift y (f+g) = shift y f + shift y g := rfl
        simp only [h, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' c f := by
        have h (y : V) : shift y (c • f) = c • shift y f := rfl
        simp only [h, map_smul, RingHom.id_apply, mul_smul_comm, Finset.smul_sum] }

theorem value_nil (f : Cochain K V) : value b q [] f = algebraMap K R (f []) := rfl
theorem value_cons (f : Cochain K V) (x : V) (l : List V) :
    value b q (x::l) f = ∑ j, q x j * value b q l (shift (b j) f) := rfl

theorem value_multi (f : Cochain K V) (l r : List V) :
    IsLinearMap K (fun x : V => value b q (l ++ x :: r) f) := by
  induction l generalizing f with
  | nil =>
    constructor
    · intro x y
      simp only [List.nil_append, value_cons, map_add, Pi.add_apply, add_mul,
        Finset.sum_add_distrib]
    · intro c x
      simp only [List.nil_append, value_cons, map_smul, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]
  | cons u l ih =>
    constructor
    · intro x y
      simp only [List.cons_append, value_cons, (ih _).map_add, mul_add, Finset.sum_add_distrib]
    · intro c x
      simp only [List.cons_append, value_cons, (ih _).map_smul, mul_smul_comm, Finset.smul_sum]

theorem value_zero (l : List V) (f : Cochain K V)
    (h : ∀ r : List V, r.length = l.length → f r = 0) : value b q l f = 0 := by
  induction l generalizing f with
  | nil => rw [value_nil, h [] rfl, map_zero]
  | cons x l ih =>
    rw [value_cons]
    exact Finset.sum_eq_zero fun j _ => by
      rw [ih (shift (b j) f) (fun r hr => h (b j::r) (by simp [hr])), mul_zero]

/-- Slice of the cochain transformed in every input. -/
def pull (u : R →ₗ[K] K) (f : Cochain K V) : Cochain K V :=
  ⟨fun l => u (value b q l f), by
    constructor
    · intro l r
      constructor
      · intro x y
        dsimp only
        rw [(value_multi b q f l r).map_add, map_add]
      · intro c x
        dsimp only
        rw [(value_multi b q f l r).map_smul, map_smul]
    · obtain ⟨n, hn⟩ := f.bounded
      exact ⟨n, fun l hl => by dsimp only; rw [value_zero b q l f (fun r hr => hn _ (hr.symm ▸ hl)), map_zero]⟩⟩

theorem pull_apply (u : R →ₗ[K] K) (f : Cochain K V) (l : List V) :
    pull b q u f l = u (value b q l f) := rfl

theorem pull_shift (u : R →ₗ[K] K) (f : Cochain K V) (x : V) :
    shift x (pull b q u f) =
      ∑ j, pull b q (u.comp (LinearMap.mulLeft K (q x j))) (shift (b j) f) := by
  ext l
  rw [shift_apply, pull_apply, value_cons, map_sum, sum_apply]
  rfl

theorem pull_degree (u : R →ₗ[K] K) {n : ℕ} {f : Cochain K V} (hf : f ∈ piece K V n) :
    pull b q u f ∈ piece K V n := by
  intro l hl
  rw [pull_apply, value_zero b q l f (fun r hr => hf _ (hr.symm ▸ hl)), map_zero]

end
end CharTwo.Bar.Relative
