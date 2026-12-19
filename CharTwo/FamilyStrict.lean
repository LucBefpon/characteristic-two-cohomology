import CharTwo.SymbolComparison

/-!
# Strictness of the transfer

For a tangent involution, surjectivity on cohomology classes suffices
to lift every homogeneous cocycle. The discrepancy of representatives
is a boundary in the preceding degree. Subtracting a fixed lift one
order at a time then gives primitives at the precise required order.
-/
namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 800000

namespace Comparison
variable {K A : Type} [Field K] [CommRing A] [CharP A 2] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} {h : Tangent s m} (e : Comparison K h)
include e


theorem lift_class {q : ℕ} {x : (h.differential K).H} (hx : x ∈ h.piece K q) :
    ∃ (a : fixedRing s) (ha : a.val ∈ m ^ q), h.symbol K a ha = x := by
  obtain ⟨y,rfl⟩ := e.equiv.surjective x
  obtain ⟨v,hv,rfl⟩ := (mem_grade K _).mp (e.graded.mp hx)
  obtain ⟨a,ha,rfl⟩ := mem_F.mp hv
  exact ⟨a,ha,(e.formula q a ha).symm⟩

/-- Lift the cocycle itself, including its exact part. -/
theorem lift_cycle {q : ℕ} {x : A} (hx : x ∈ m ^ q)
    (hd : transfer s x ∈ m ^ (q+1+1)) :
    ∃ a : fixedRing s, a.val ∈ m ^ q ∧ x - a.val ∈ m ^ (q+1) := by
  have ht : term (adic m) q x hx ∈ (h.differential K).cycles := by
    rw [Differential.mem_cycles,h.differential_term,term_eq_zero_iff]
    exact hd
  let z : (h.differential K).cycles := ⟨_,ht⟩
  have hz : (h.differential K).cls z ∈ h.piece K q :=
    (h.mem_piece K).mpr ⟨z,(mem_grade K _).mpr ⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨a,ha,he⟩ := e.lift_class hz
  have hb : (h.differential K).cls (z-h.cycle K a ha) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact he.symm
  have hh := (h.differential K).cls_eq_zero_iff.mp hb
  change ∃ y, h.delta y = term (adic m) q x hx - term (adic m) q a.val ha at hh
  rw [term_sub] at hh
  cases q with
  | zero =>
    refine ⟨a,ha,?_⟩
    simpa only [zero_add,pow_one] using (h.boundary_zero_iff _).mp hh
  | succ n =>
    obtain ⟨b,hb,hb'⟩ := (h.boundary_succ_iff _).mp hh
    exact ⟨a + transferRep h.involutive b, (m ^ _).add_mem ha (h.raises hb),
      by rw [sub_sub] at hb'; exact hb'⟩

theorem strict_aux (q : ℕ) (a : A) (ha : transfer s a ∈ m ^ (q+1)) :
    ∃ b ∈ m ^ q, transfer s b = transfer s a := by
  induction q with
  | zero => exact ⟨a,mem_zero (adic m) _,rfl⟩
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := ih (Ideal.pow_le_pow_right (by omega : n+1 ≤ n+1+1) ha)
    obtain ⟨c,_,hc⟩ := e.lift_cycle hb (he.symm ▸ ha)
    refine ⟨b-c.val,hc,?_⟩
    rw [map_sub,he,transfer_apply s c.val,fixedRing_eq,CharTwo.add_self_eq_zero,sub_zero]

/-- Both directions of the equality of images in each order. -/
theorem strict (q : ℕ) :
    Set.range (transfer s) ∩ (↑(m ^ (q+1)) : Set A) = transfer s '' (↑(m ^ q) : Set A) := by
  ext x
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact e.strict_aux q a ha
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,rfl⟩,h.raises ha⟩

end Comparison
end
end CharTwo.Symbol
