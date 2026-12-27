import CharTwo.SymbolLift
import CharTwo.Cohomology

/-!
# The order-one differential induced by inversion

It suffices to check the transfer in orders zero and one. The product identity
then raises every power of the augmentation ideal by one. On the associated
graded this gives a genuine square-zero derivation, with no choice of lifts.
-/

namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section

variable {A : Type} [CommRing A] {s : A →+* A} {m : Ideal A}

/-- An involution inducing the identity on the residue ring and the cotangent
space, expressed as congruences in characteristic two. -/
structure Tangent (s : A →+* A) (m : Ideal A) : Prop where
  involutive : Function.Involutive s
  residue : ∀ a, transfer s a ∈ m
  first : ∀ a ∈ m, transfer s a ∈ m ^ 2

namespace Tangent
variable (h : Tangent s m)

include h in
theorem stable (a : A) (ha : a ∈ m) : s a ∈ m := by
  have he : transfer s a - a = s a := by rw [transfer_apply, add_sub_cancel_left]
  rw [← he]
  exact m.sub_mem (h.residue a) ha

include h in
theorem stable_pow {n : ℕ} {a : A} (ha : a ∈ m ^ n) : s a ∈ m ^ n :=
  map_pow_mem s h.stable ha

variable [CharP A 2]

include h in
theorem raises {n : ℕ} {a : A} (ha : a ∈ m ^ n) :
    transfer s a ∈ m ^ (n+1) := by
  induction n generalizing a with
  | zero => simpa only [Nat.zero_add, pow_one] using h.residue a
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [transfer_mul]
      have hy' : y ∈ m ^ 1 := by simpa only [pow_one]
      have hx' := ih hx
      have hty := h.first y hy
      apply (m ^ (n+1+1)).add_mem
      · apply (m ^ (n+1+1)).add_mem
        · exact mul_pow_mem (p := n) (q := 2) hx hty
        · rw [mul_comm]
          exact mul_pow_mem hx' hy'
      · exact Ideal.pow_le_pow_right (Nat.le_succ _) (mul_pow_mem hx' hty)
    · intro x y hx hy
      rw [map_add]
      exact (m ^ (n+1+1)).add_mem hx hy

/-- Induced transfer on each associated graded piece. -/
def derivPieces : OnPieces (adic m) (Gr (adic m)) where
  val n a ha := term (adic m) (n+1) (transfer s a) (h.raises ha)
  add n a b ha hb := by
    rw [term_add]
    exact term_congr _ (map_add _ _ _)
  kill n a _ ha := (term_eq_zero_iff _ _).mpr (h.raises ha)

/-- The additive map of degree one. -/
def delta : Gr (adic m) →+ Gr (adic m) := h.derivPieces.lift

theorem delta_term {n : ℕ} {a : A} (ha : a ∈ m ^ n) :
    h.delta (term (adic m) n a ha) =
      term (adic m) (n+1) (transfer s a) (h.raises ha) :=
  OnPieces.lift_term h.derivPieces n a ha

theorem delta_sq (x : Gr (adic m)) : h.delta (h.delta x) = 0 := by
  induction x using gr_induction (adic m) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hom n a ha =>
    rw [delta_term, delta_term, term_eq_zero_iff, transfer_sq h.involutive]
    exact (adic m _).zero_mem

theorem delta_term_mul {i j : ℕ} {a b : A} (ha : a ∈ m ^ i) (hb : b ∈ m ^ j) :
    h.delta (term (adic m) i a ha * term (adic m) j b hb) =
      term (adic m) i a ha * h.delta (term (adic m) j b hb) +
        term (adic m) j b hb * h.delta (term (adic m) i a ha) := by
  rw [term_mul, h.delta_term, h.delta_term, h.delta_term, term_mul, term_mul]
  have e₁ : i + (j+1) = i+j+1 := (Nat.add_assoc i j 1).symm
  have e₂ : j + (i+1) = i+j+1 := by omega
  have ha' : a * transfer s b ∈ m ^ (i+j+1) := e₁ ▸ mul_pow_mem ha (h.raises hb)
  have hb' : b * transfer s a ∈ m ^ (i+j+1) := e₂ ▸ mul_pow_mem hb (h.raises ha)
  have reindex : ∀ i j (e : i = j) (x : A) (hi : x ∈ m ^ i) (hj : x ∈ m ^ j),
      term (adic m) i x hi = term (adic m) j x hj := by
    intro _ _ e _ _ _
    subst e
    rfl
  rw [reindex _ _ e₁ _ _ ha', reindex _ _ e₂ _ _ hb', term_add, term_eq_iff,
    transfer_mul, add_sub_cancel_left]
  change transfer s a * transfer s b ∈ m ^ (i+j+1+1)
  rw [show i+j+1+1 = (i+1)+(j+1) by omega]
  exact mul_pow_mem (h.raises ha) (h.raises hb)

theorem delta_leibniz (x y : Gr (adic m)) :
    h.delta (x * y) = x * h.delta y + y * h.delta x := by
  induction x using gr_induction (adic m) with
  | zero => simp
  | add x z hx hz =>
    rw [add_mul, map_add, hx, hz, map_add, add_mul, mul_add, add_add_add_comm]
  | hom n a ha =>
    induction y using gr_induction (adic m) with
    | zero => simp
    | add y z hy hz =>
      rw [mul_add, map_add, hy, hz, map_add, mul_add, add_mul, add_add_add_comm]
    | hom j b hb => exact h.delta_term_mul ha hb

variable (K : Type) [Field K] [Algebra K A] [Fixes K s]

theorem delta_scalar (c : K) :
    h.delta (algebraMap K (Gr (adic m)) c) = 0 := by
  rw [gr_algebraMap, h.delta_term, term_eq_zero_iff, transfer_apply,
    Fixes.scalar, CharTwo.add_self_eq_zero (algebraMap K A c)]
  exact (adic m _).zero_mem

def deltaLinear : Gr (adic m) →ₗ[K] Gr (adic m) where
  __ := h.delta
  map_smul' c x := by
    change h.delta (c • x) = c • h.delta x
    rw [Algebra.smul_def, Algebra.smul_def, h.delta_leibniz, h.delta_scalar K,
      mul_zero, add_zero]

/-- The actual cochain complex on the associated graded of the identity ideal. -/
def differential : Differential K (Gr (adic m)) where
  d := Derivation.mk' (h.deltaLinear K) (fun x y => h.delta_leibniz x y)
  sq := h.delta_sq

theorem differential_term {n : ℕ} {a : A} (ha : a ∈ m ^ n) :
    (h.differential K).d (term (adic m) n a ha) =
      term (adic m) (n+1) (transfer s a) (h.raises ha) := h.delta_term ha

/-- Fixed representatives have cycle symbols. -/
def cycle {n : ℕ} (a : fixedRing s) (ha : a.val ∈ m ^ n) :
    (h.differential K).cycles :=
  ⟨term (adic m) n a.val ha, by
    rw [Differential.mem_cycles, h.differential_term, term_eq_zero_iff, transfer_apply,
      fixedRing_eq, CharTwo.add_self_eq_zero]
    exact (adic m _).zero_mem⟩

def symbol {n : ℕ} (a : fixedRing s) (ha : a.val ∈ m ^ n) :
    (h.differential K).H := (h.differential K).cls (h.cycle K a ha)

end Tangent
end
end CharTwo.Symbol
