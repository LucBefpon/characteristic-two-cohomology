import CharTwo.SymbolDifferential

/-!
# Homogeneous primitives and correction of fixed representatives

A boundary in the associated-graded complex has a primitive in the preceding
degree. This is proved by projecting a primitive, including the endpoint in
degree zero. The correction changes the representative by an actual transfer,
so that the Tate class is unchanged.
-/

namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section

namespace Tangent
variable {A : Type} [CommRing A] [CharP A 2] {s : A →+* A} {m : Ideal A}
variable (h : Tangent s m)

theorem proj_zero_delta (x : Gr (adic m)) : proj (adic m) 0 (h.delta x) = 0 := by
  induction x using gr_induction (adic m) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hom n a ha => rw [h.delta_term, proj_term, ite_eq_right (Nat.zero_ne_add_one _)]

theorem proj_succ_delta (n : ℕ) (x : Gr (adic m)) :
    proj (adic m) (n+1) (h.delta x) = h.delta (proj (adic m) n x) := by
  induction x using gr_induction (adic m) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hom j a ha =>
    rw [h.delta_term, proj_term, proj_term]
    by_cases he : n = j
    · rw [ite_eq_left (congrArg Nat.succ he), ite_eq_left he, h.delta_term]
    · rw [ite_eq_right (by omega : n+1 ≠ j+1), ite_eq_right he, map_zero]

theorem boundary_zero_iff {a : A} (ha : a ∈ m ^ 0) :
    (∃ x, h.delta x = term (adic m) 0 a ha) ↔ a ∈ m := by
  constructor
  · rintro ⟨x, hx⟩
    have he := h.proj_zero_delta x
    rw [hx, proj_term, ite_eq_left rfl, term_eq_zero_iff] at he
    simpa only [adic, Nat.zero_add, pow_one] using he
  · intro hx
    refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, term_eq_zero_iff]
    simpa only [adic, Nat.zero_add, pow_one]

theorem boundary_succ_iff {n : ℕ} {a : A} (ha : a ∈ m ^ (n+1)) :
    (∃ x, h.delta x = term (adic m) (n+1) a ha) ↔
    ∃ b ∈ m ^ n, a - transfer s b ∈ m ^ (n+1+1) := by
  constructor
  · rintro ⟨x, hx⟩
    have he := h.proj_succ_delta n x
    rw [hx, proj_term, ite_eq_left rfl] at he
    obtain ⟨p, rfl⟩ := grMk_surjective (adic m) x
    rw [proj_grMk, h.delta_term, term_eq_iff] at he
    exact ⟨_, coeff_mem (adic m) p n, he⟩
  · rintro ⟨b, hb, he⟩
    refine ⟨term (adic m) n b hb, ?_⟩
    rw [h.delta_term, eq_comm, term_eq_iff]
    exact he

variable (K : Type) [Field K] [Algebra K A] [Fixes K s]

/-- Boundary criterion with an order bound on the correcting transfer's primitive. -/
theorem symbol_zero_iff {n : ℕ} (a : fixedRing s) (ha : a.val ∈ m ^ n) :
    h.symbol K a ha = 0 ↔
    ∃ b ∈ m ^ (n-1), a.val - transfer s b ∈ m ^ (n+1) := by
  rw [symbol, Differential.cls_eq_zero_iff]
  change (∃ x, h.delta x = term (adic m) n a.val ha) ↔ _
  cases n with
  | zero =>
    rw [h.boundary_zero_iff]
    simp only [Nat.zero_sub, Nat.zero_add, pow_one]
    constructor
    · intro hmem
      exact ⟨0, (m ^ 0).zero_mem, m.sub_mem hmem (h.residue 0)⟩
    · rintro ⟨b, _, hb⟩
      exact (sub_add_cancel a.val (transfer s b)) ▸ m.add_mem hb (h.residue b)
  | succ n => exact h.boundary_succ_iff ha

/-- Raise the order once by subtracting a transfer while retaining fixedness
and the class in the actual quotient. -/
theorem correct {n : ℕ} (a : fixedRing s) (ha : a.val ∈ m ^ n)
    (hz : h.symbol K a ha = 0) :
    ∃ a' : fixedRing s, a'.val ∈ m ^ (n+1) ∧ cls s a' = cls s a := by
  obtain ⟨b, _, hb⟩ := (h.symbol_zero_iff K a ha).mp hz
  refine ⟨a - transferRep h.involutive b, hb, ?_⟩
  rw [map_sub, cls_transfer, sub_zero]

theorem symbol_add {n : ℕ} {a b : fixedRing s}
    (ha : a.val ∈ m ^ n) (hb : b.val ∈ m ^ n) :
    h.symbol K (a+b) ((m ^ n).add_mem ha hb) = h.symbol K a ha + h.symbol K b hb := by
  unfold symbol
  rw [← map_add]
  exact congrArg (h.differential K).cls (Subtype.ext (term_add (adic m) ha hb).symm)

theorem symbol_mul {i j : ℕ} {a b : fixedRing s}
    (ha : a.val ∈ m ^ i) (hb : b.val ∈ m ^ j) :
    h.symbol K (a*b) (mul_pow_mem ha hb) = h.symbol K a ha * h.symbol K b hb := by
  unfold symbol
  rw [← map_mul]
  exact congrArg (h.differential K).cls (Subtype.ext (term_mul (adic m) ha hb).symm)

theorem symbol_one :
    h.symbol K 1 (mem_zero (adic m) _) = 1 := by
  unfold symbol
  have he : h.cycle K 1 (mem_zero (adic m) _) = 1 := Subtype.ext (term_one (adic m) _)
  rw [he, map_one]

theorem symbol_scalar (c : K) :
    h.symbol K (fixedScalar K s c) (mem_zero (adic m) _) =
      algebraMap K (h.differential K).H c := by
  unfold symbol
  have he : h.cycle K (fixedScalar K s c) (mem_zero (adic m) _) =
      algebraMap K (h.differential K).cycles c := Subtype.ext rfl
  rw [he, AlgHom.commutes]

end Tangent
end
end CharTwo.Symbol
